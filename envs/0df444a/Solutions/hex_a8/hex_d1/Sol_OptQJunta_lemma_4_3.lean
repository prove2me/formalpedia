-- Prove2me | solution 1 for OptQJunta.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T08:03:22.478279+00:00
-- url     : https://prove2.me/submissions/f08d3669-4967-48a1-ae71-53a46d2ec756

import Mathlib
import Definitions.hex_b4.hex_48.Def_OptQJunta_infl
import Definitions.hex_af.hex_d8.Def_OptQJunta_nuJ

set_option autoImplicit false

namespace OQJ43
open OptQJunta QAlgorithms Finset

noncomputable def sg (b : Bool) : ℝ := if b then -1 else 1

lemma sg_mul_sg (a b : Bool) : 1 + sg a * sg b = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [sg]

lemma chi_eq {n : ℕ} (S : Finset (Fin n)) (x : Qubits n) : chi S x = ∏ i ∈ S, sg (x i) := by
  unfold chi sg
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

open Classical in
/-- `x` and `y` agree on `T`. -/
def agree {n : ℕ} (T : Finset (Fin n)) (x y : Qubits n) : Prop := ∀ i ∈ T, x i = y i

open Classical in
lemma sum_chi {n : ℕ} (T : Finset (Fin n)) (x y : Qubits n) :
    ∑ S ∈ T.powerset, chi S x * chi S y = if agree T x y then (2 : ℝ) ^ T.card else 0 := by
  have : ∀ S ∈ T.powerset, chi S x * chi S y = ∏ i ∈ S, (sg (x i) * sg (y i)) := by
    intro S _; rw [chi_eq, chi_eq, Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl this, ← Finset.prod_one_add]
  simp_rw [sg_mul_sg]
  rw [Finset.prod_ite_zero, Finset.prod_const]
  unfold agree; congr 1

open Classical in
/-- Block sum of the sign function over the inputs agreeing with `x` on `T`. -/
noncomputable def blk {n : ℕ} (f : Qubits n → Bool) (T : Finset (Fin n)) (x : Qubits n) : ℝ :=
  ∑ y, if agree T x y then signFn f y else 0

open Classical in
lemma P_eq {n : ℕ} (f : Qubits n → Bool) (T : Finset (Fin n)) :
    ∑ S ∈ T.powerset, fourierSign f S ^ 2
      = ((2 : ℝ) ^ n)⁻¹ ^ 2 * 2 ^ T.card * ∑ x, signFn f x * blk f T x := by
  have h1 : ∀ S, fourierSign f S ^ 2 = ((2 : ℝ) ^ n)⁻¹ ^ 2 *
      ∑ x, ∑ y, signFn f x * signFn f y * (chi S x * chi S y) := by
    intro S
    unfold fourierSign
    rw [mul_pow, sq (∑ x : Qubits n, _), Finset.sum_mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring
  simp_rw [h1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := T.powerset)]
  simp_rw [← Finset.mul_sum, sum_chi]
  rw [mul_assoc]; congr 1
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
  unfold blk
  rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
  split_ifs <;> ring

lemma signFn_sq {n : ℕ} (f : Qubits n → Bool) (x : Qubits n) : signFn f x ^ 2 = 1 := by
  unfold signFn; split_ifs <;> norm_num

lemma abs_signFn {n : ℕ} (f : Qubits n → Bool) (x : Qubits n) : |signFn f x| = 1 := by
  unfold signFn; split_ifs <;> norm_num

lemma card_cube (n : ℕ) : (Fintype.card (Qubits n) : ℝ) = 2 ^ n := by
  simp [Fintype.card_bool]

lemma pow_card_mul (n : ℕ) (T : Finset (Fin n)) :
    (2 : ℝ) ^ T.card * 2 ^ Tᶜ.card = 2 ^ n := by
  rw [← pow_add, Finset.card_add_card_compl, Fintype.card_fin]

open Classical in
lemma infl_eq {n : ℕ} (f : Qubits n → Bool) (U : Finset (Fin n)) :
    infl f U = ∑ S, fourierSign f S ^ 2 - ∑ S ∈ Uᶜ.powerset, fourierSign f S ^ 2 := by
  unfold infl
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => ¬ Disjoint S U)]
  have : Finset.univ.filter (fun S : Finset (Fin n) => ¬ ¬ Disjoint S U) = Uᶜ.powerset := by
    ext S; simp [Finset.subset_compl_iff_disjoint_right]
  rw [this]; ring

open Classical in
lemma blk_univ {n : ℕ} (f : Qubits n → Bool) (x : Qubits n) :
    blk f Finset.univ x = signFn f x := by
  unfold blk
  have : ∀ y, (if agree Finset.univ x y then signFn f y else 0) = if x = y then signFn f y else 0 := by
    intro y
    have h : agree Finset.univ x y ↔ x = y :=
      ⟨fun h => funext fun i => h i (Finset.mem_univ i), fun h i _ => h ▸ rfl⟩
    by_cases hxy : x = y
    · rw [if_pos (h.2 hxy), if_pos hxy]
    · rw [if_neg (fun h' => hxy (h.1 h')), if_neg hxy]
  rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_ite_eq]
  simp

open Classical in
lemma total {n : ℕ} (f : Qubits n → Bool) : ∑ S, fourierSign f S ^ 2 = 1 := by
  rw [← Finset.powerset_univ, P_eq]
  simp_rw [blk_univ, ← sq, signFn_sq]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Finset.card_univ, card_cube, Fintype.card_fin]
  field_simp

open Classical in
lemma mcard {n : ℕ} (T : Finset (Fin n)) (x : Qubits n) :
    ((Finset.univ.filter (agree T x)).card : ℝ) = 2 ^ Tᶜ.card := by
  have h : Finset.univ.filter (agree T x) =
      Fintype.piFinset (fun j => if j ∈ T then ({x j} : Finset Bool) else Finset.univ) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, agree]
    constructor
    · intro h j
      split_ifs with hj
      · exact Finset.mem_singleton.2 (h j hj).symm
      · exact Finset.mem_univ _
    · intro h j hj
      have := h j
      rw [if_pos hj] at this
      exact (Finset.mem_singleton.1 this).symm
  rw [h, Fintype.card_piFinset]
  have : ∀ j : Fin n, (if j ∈ T then ({x j} : Finset Bool) else Finset.univ).card =
      if j ∈ T then 1 else 2 := by
    intro j; split_ifs <;> simp
  rw [Finset.prod_congr rfl (fun j _ => this j), Finset.prod_ite, Finset.prod_const_one,
    Finset.prod_const, one_mul]
  have : Finset.univ.filter (fun j : Fin n => j ∉ T) = Tᶜ := by ext; simp
  rw [this]; push_cast; rfl

lemma agree_symm {n : ℕ} {T : Finset (Fin n)} {x y : Qubits n} (h : agree T x y) : agree T y x :=
  fun i hi => (h i hi).symm

lemma agree_trans {n : ℕ} {T : Finset (Fin n)} {x y z : Qubits n} (h1 : agree T x y)
    (h2 : agree T y z) : agree T x z :=
  fun i hi => (h1 i hi).trans (h2 i hi)

open Classical in
lemma blk_const {n : ℕ} (f : Qubits n → Bool) (T : Finset (Fin n)) {x x' : Qubits n}
    (h : agree T x x') : blk f T x = blk f T x' := by
  unfold blk
  apply Finset.sum_congr rfl; intro y _
  by_cases h1 : agree T x y
  · rw [if_pos h1, if_pos (agree_trans (agree_symm h) h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (agree_trans h h2))]

open Classical in
lemma blk_sum {n : ℕ} (f : Qubits n → Bool) (T : Finset (Fin n)) (h : Qubits n → ℝ)
    (hh : ∀ x y, agree T x y → h x = h y) :
    ∑ x, blk f T x * h x = (∑ y, signFn f y * h y) * 2 ^ Tᶜ.card := by
  unfold blk
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  have : ∀ x, (if agree T x y then signFn f y else 0) * h x =
      if agree T y x then signFn f y * h y else 0 := by
    intro x
    by_cases hx : agree T x y
    · rw [if_pos hx, if_pos (agree_symm hx), hh x y hx]
    · rw [if_neg hx, if_neg (fun h' => hx (agree_symm h')), zero_mul]
  rw [Finset.sum_congr rfl (fun x _ => this x), ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mcard]
  ring

open Classical in
lemma abs_blk {n : ℕ} (f : Qubits n → Bool) (T : Finset (Fin n)) (x : Qubits n) :
    |blk f T x| ≤ 2 ^ Tᶜ.card := by
  unfold blk
  calc |∑ y, (if agree T x y then signFn f y else 0)|
      ≤ ∑ y, |if agree T x y then signFn f y else 0| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, (if agree T x y then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro y _
        split_ifs
        · exact abs_signFn f y
        · simp
    _ = 2 ^ Tᶜ.card := by rw [Finset.sum_boole, mcard]

section
variable {n : ℕ} (f : Qubits n → Bool) (J : Finset (Fin n))

lemma infl_mono {U U' : Finset (Fin n)} (h : U ⊆ U') : infl f U ≤ infl f U' := by
  unfold infl
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    intro hd; exact hS (hd.mono_right h)
  · intro _ _ _; positivity

/-- Pair counts. -/
noncomputable def Dc : ℝ := ((Finset.univ.filter fun p : Qubits n × Qubits n =>
      (∀ i ∈ J, p.1 i = p.2 i) ∧ f p.1 ≠ f p.2).card : ℝ)
noncomputable def Cc : ℝ := ((Finset.univ.filter fun p : Qubits n × Qubits n =>
      (∀ i ∈ J, p.1 i = p.2 i)).card : ℝ)

lemma nuJ_eq : nuJ f J = Dc f J / Cc J := rfl

lemma Dc_sum : Dc f J = ∑ x, ∑ y,
    (if (∀ i ∈ J, x i = y i) ∧ f x ≠ f y then (1 : ℝ) else 0) := by
  unfold Dc; rw [Finset.natCast_card_filter, Fintype.sum_prod_type]

lemma Cc_sum : Cc J = ∑ x : Qubits n, ∑ y : Qubits n,
    (if (∀ i ∈ J, x i = y i) then (1 : ℝ) else 0) := by
  unfold Cc; rw [Finset.natCast_card_filter, Fintype.sum_prod_type]

open Classical in
lemma Cc_eq : Cc J = 2 ^ n * 2 ^ Jᶜ.card := by
  rw [Cc_sum]
  have : ∀ x : Qubits n, ∑ y : Qubits n, (if (∀ i ∈ J, x i = y i) then (1 : ℝ) else 0)
      = 2 ^ Jᶜ.card := by
    intro x
    rw [← mcard J x, Finset.natCast_card_filter]
    apply Finset.sum_congr rfl; intro y _
    by_cases h : ∀ i ∈ J, x i = y i
    · rw [if_pos h, if_pos (show agree J x y from h)]
    · rw [if_neg h, if_neg (show ¬ agree J x y from h)]
  rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_cube]

open Classical in
lemma FblkSum : ∑ x, signFn f x * blk f J x = Cc J - 2 * Dc f J := by
  rw [Cc_sum, Dc_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro x _
  unfold blk
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro y _
  by_cases h : ∀ i ∈ J, x i = y i
  · have ha : agree J x y := h
    rw [if_pos ha, if_pos h]
    by_cases hf : f x = f y
    · rw [if_neg (fun h' => h'.2 hf)]; unfold signFn; rw [hf]; split_ifs <;> norm_num
    · rw [if_pos ⟨h, hf⟩]; unfold signFn
      cases hfx : f x <;> cases hfy : f y <;> simp_all <;> norm_num
  · have ha : ¬ agree J x y := h
    rw [if_neg ha, if_neg h, if_neg (fun h' => h h'.1)]; ring

theorem part_b : infl f Jᶜ = 2 * nuJ f J := by
  classical
  have hkm := pow_card_mul n J
  rw [infl_eq, compl_compl, total, P_eq, FblkSum, nuJ_eq, Cc_eq]
  have hm : (0 : ℝ) < 2 ^ Jᶜ.card := by positivity
  have hk : (0 : ℝ) < 2 ^ J.card := by positivity
  rw [← hkm]
  field_simp
  ring

theorem part_d (J' : Finset (Fin n)) (h : J' ⊆ J) : nuJ f J ≤ nuJ f J' := by
  have h1 := part_b f J
  have h2 := part_b f J'
  have := infl_mono f (Finset.compl_subset_compl.2 h)
  linarith

def R (x : Qubits n) : J → Bool := fun i => x i

lemma agree_iff (x y : Qubits n) : (∀ i ∈ J, x i = y i) ↔ R J x = R J y := by
  simp [R, funext_iff]

lemma mem_fiber (x : Qubits n) (u : J → Bool) : x ∈ fiber J u ↔ R J x = u := by
  simp [fiber, R, funext_iff]

noncomputable def aC (u : J → Bool) : ℝ := (((fiber J u).filter fun x => f x = false).card : ℝ)
noncomputable def bC (u : J → Bool) : ℝ := (((fiber J u).filter fun x => f x = true).card : ℝ)

lemma inner_count (x : Qubits n) (u : J → Bool) (hx : R J x = u) :
    ∑ y, (if (∀ i ∈ J, x i = y i) ∧ f x ≠ f y then (1 : ℝ) else 0) =
      if f x = true then aC f J u else bC f J u := by
  rw [← Finset.natCast_card_filter]
  split_ifs with hf
  · unfold aC; congr 2
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fiber, agree_iff, hx, hf]
    cases f y <;> simp [eq_comm]
  · unfold bC; congr 2
    have hf' : f x = false := by simpa using hf
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fiber, agree_iff, hx, hf']
    cases f y <;> simp [eq_comm]

lemma fiber_eq (u : J → Bool) : Finset.univ.filter (fun x => R J x = u) = fiber J u := by
  ext x; simp [mem_fiber]

lemma Dc_decomp : Dc f J = ∑ u : J → Bool, 2 * aC f J u * bC f J u := by
  rw [Dc_sum, ← Finset.sum_fiberwise Finset.univ (R J)]
  apply Finset.sum_congr rfl; intro u _
  rw [Finset.sum_congr rfl (fun x hx => inner_count f J x u (Finset.mem_filter.1 hx).2),
    fiber_eq, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : (((fiber J u).filter fun x => ¬ f x = true).card : ℝ) = aC f J u := by
    unfold aC; congr 3; ext x; simp
  have h2 : (((fiber J u).filter fun x => f x = true).card : ℝ) = bC f J u := rfl
  rw [h1, h2]; ring

lemma fiber_card (u : J → Bool) : ((fiber J u).card : ℝ) = 2 ^ Jᶜ.card := by
  classical
  let x0 : Qubits n := fun i => if h : i ∈ J then u ⟨i, h⟩ else false
  have : fiber J u = Finset.univ.filter (agree J x0) := by
    ext y
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, agree, x0]
    constructor
    · intro h i hi; rw [dif_pos hi]; exact (h ⟨i, hi⟩).symm
    · intro h i
      have := h i.1 i.2
      rw [dif_pos i.2] at this
      exact this.symm
  rw [this, mcard]

lemma fiber_ab (u : J → Bool) : aC f J u + bC f J u = 2 ^ Jᶜ.card := by
  rw [← fiber_card J u]; unfold aC bC
  rw [← Nat.cast_add]; congr 1
  rw [← Finset.card_filter_add_card_filter_not (s := fiber J u) (fun x => f x = false)]
  congr 2; ext x; simp

lemma key (A B m : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : A + B = m) (hpos : 0 < m) :
    2 * (min A B / m) * (1 - min A B / m) = 2 * A * B / m ^ 2 ∧
      min A B / m ≤ 2 * A * B / m ^ 2 ∧ 0 ≤ 2 * A * B / m ^ 2 := by
  subst hm
  refine ⟨?_, ?_, by positivity⟩
  · rcases le_total A B with h | h
    · rw [min_eq_left h]; field_simp; ring
    · rw [min_eq_right h]; field_simp; ring
  · rw [div_le_div_iff₀ hpos (by positivity)]
    rcases le_total A B with h | h
    · rw [min_eq_left h]; nlinarith [mul_nonneg (mul_nonneg hA hpos.le) (sub_nonneg.2 h)]
    · rw [min_eq_right h]; nlinarith [mul_nonneg (mul_nonneg hB hpos.le) (sub_nonneg.2 h)]

lemma mu_eq (u : J → Bool) :
    minorityDensity f J u = min (aC f J u) (bC f J u) / 2 ^ Jᶜ.card := by
  unfold minorityDensity; rw [fiber_card]; rfl

theorem part_a : nuJ f J = ((2 : ℝ) ^ J.card)⁻¹ *
    ∑ u : J → Bool, 2 * minorityDensity f J u * (1 - minorityDensity f J u) := by
  have hm : (0 : ℝ) < 2 ^ Jᶜ.card := by positivity
  have hterm : ∀ u : J → Bool, 2 * minorityDensity f J u * (1 - minorityDensity f J u) =
      2 * aC f J u * bC f J u / (2 ^ Jᶜ.card) ^ 2 := by
    intro u
    rw [mu_eq]
    exact (key _ _ _ (by unfold aC; positivity) (by unfold bC; positivity) (fiber_ab f J u) hm).1
  rw [Finset.sum_congr rfl (fun u _ => hterm u), ← Finset.sum_div, ← Dc_decomp, nuJ_eq, Cc_eq,
    ← pow_card_mul n J]
  field_simp

theorem part_c (u : J → Bool) : minorityDensity f J u ≤ (2 : ℝ) ^ J.card * nuJ f J := by
  have hm : (0 : ℝ) < 2 ^ Jᶜ.card := by positivity
  have hk : (2 : ℝ) ^ J.card ≠ 0 := by positivity
  have hK := fun u => key (aC f J u) (bC f J u) _ (by unfold aC; positivity)
    (by unfold bC; positivity) (fiber_ab f J u) hm
  rw [part_a, ← mul_assoc, mul_inv_cancel₀ hk, one_mul, mu_eq]
  calc min (aC f J u) (bC f J u) / 2 ^ Jᶜ.card ≤ 2 * aC f J u * bC f J u / (2 ^ Jᶜ.card) ^ 2 :=
        (hK u).2.1
    _ = 2 * minorityDensity f J u * (1 - minorityDensity f J u) := by rw [mu_eq]; exact ((hK u).1).symm
    _ ≤ ∑ u' : J → Bool, 2 * minorityDensity f J u' * (1 - minorityDensity f J u') := by
        apply Finset.single_le_sum (f := fun u' => 2 * minorityDensity f J u' * (1 - minorityDensity f J u'))
          _ (Finset.mem_univ u)
        intro u' _
        rw [mu_eq, (hK u').1]; exact (hK u').2.2

end

end OQJ43

open OptQJunta QAlgorithms in
theorem solution {n : ℕ} (f : Qubits n → Bool) (J : Finset (Fin n)) :
    nuJ f J = ((2 : ℝ) ^ J.card)⁻¹ *
        ∑ u : J → Bool, 2 * minorityDensity f J u * (1 - minorityDensity f J u) ∧
      infl f Jᶜ = 2 * nuJ f J ∧
      (∀ u : J → Bool, minorityDensity f J u ≤ (2 : ℝ) ^ J.card * nuJ f J) ∧
      ∀ J' : Finset (Fin n), J' ⊆ J → nuJ f J ≤ nuJ f J' :=
  ⟨OQJ43.part_a f J, OQJ43.part_b f J, OQJ43.part_c f J, OQJ43.part_d f J⟩

#print axioms solution
