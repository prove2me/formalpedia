-- Prove2me | solution 1 for OptQJunta.lemma_2_21
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T07:59:51.494503+00:00
-- url     : https://prove2.me/submissions/2fb98545-57e2-44ea-ba83-4dbda70beb55

import Mathlib
import Definitions.hex_b4.hex_48.Def_OptQJunta_infl
import Definitions.hex_82.hex_ae.Def_OptQJunta_IsFar

set_option autoImplicit false

namespace OQJ221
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

lemma ind_eq (a b : Bool) :
    (if a ≠ b then (1 : ℝ) else 0) = (1 - (if a then -1 else 1) * (if b then -1 else 1)) / 2 := by
  cases a <;> cases b <;> norm_num

open Classical in
lemma hdist_eq {n : ℕ} (f g : Qubits n → Bool) :
    hdist f g = (∑ x, (1 - signFn f x * signFn g x) / 2) / 2 ^ n := by
  unfold hdist
  rw [Finset.natCast_card_filter]
  congr 1
  apply Finset.sum_congr rfl; intro x _
  unfold signFn
  rw [← ind_eq]

open Classical in
theorem part1 {n : ℕ} (f : Qubits n → Bool) (T : Finset (Fin n)) :
    2 * distT f T ≤ infl f Tᶜ := by
  set m : ℝ := 2 ^ Tᶜ.card with hm
  set N : ℝ := 2 ^ n with hN
  have hmpos : 0 < m := by positivity
  have hNpos : 0 < N := by positivity
  have hkm : (2 : ℝ) ^ T.card * m = N := pow_card_mul n T
  let g : Qubits n → Bool := fun x => decide (blk f T x < 0)
  have hgc : ∀ x y, agree T x y → signFn g x = signFn g y := by
    intro x y h; unfold signFn; simp only [g, blk_const f T h]
  have hg : IsTJunta g T := fun x y h => by simp only [g, blk_const f T h]
  have hd : distT f T ≤ hdist f g := by
    unfold distT
    exact Finset.inf'_le (hdist f) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩)
  have hG : ∀ x, blk f T x * signFn g x = |blk f T x| := by
    intro x; unfold signFn; simp only [g, decide_eq_true_eq]
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.1 h)]; ring
  have hA := blk_sum f T (blk f T) (fun x y h => blk_const f T h)
  have hB := blk_sum f T (signFn g) hgc
  simp_rw [hG] at hB
  have hD : ∑ x, blk f T x * blk f T x ≤ m * ∑ x, |blk f T x| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro x _
    rw [← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_right (abs_blk f T x) (abs_nonneg _)
  set a := ∑ y, signFn f y * blk f T y with ha
  set c := ∑ y, signFn f y * signFn g y with hc
  have hac : a ≤ c * m := by
    rw [hA, hB] at hD
    have : a * m ≤ (c * m) * m := by linarith
    exact le_of_mul_le_mul_right this hmpos
  rw [infl_eq, compl_compl, total, P_eq]
  rw [hdist_eq] at hd
  have hsum : ∑ x, (1 - signFn f x * signFn g x) / 2 = (N - c) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card_cube, mul_one]
  rw [hsum] at hd
  have h1 : (N⁻¹) ^ 2 * 2 ^ T.card * a ≤ c / N := by
    have hk : (0 : ℝ) ≤ (N⁻¹) ^ 2 * 2 ^ T.card := by positivity
    calc (N⁻¹) ^ 2 * 2 ^ T.card * a ≤ (N⁻¹) ^ 2 * 2 ^ T.card * (c * m) :=
          mul_le_mul_of_nonneg_left hac hk
      _ = c / N := by
          rw [show (N⁻¹) ^ 2 * 2 ^ T.card * (c * m) = (N⁻¹) ^ 2 * c * (2 ^ T.card * m) by ring, hkm]
          field_simp
  have h2 : 2 * ((N - c) / 2 / N) = 1 - c / N := by field_simp
  linarith

lemma flip_invol {n : ℕ} (i : Fin n) : Function.Involutive (fun x : Qubits n => flipAt x i) := by
  intro x; funext j
  unfold flipAt
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

lemma flipAt_ne {n : ℕ} (x : Qubits n) {i j : Fin n} (h : j ≠ i) : flipAt x i j = x j := by
  unfold flipAt; exact Function.update_of_ne h _ _

open Classical in
lemma blk_single {n : ℕ} (f : Qubits n → Bool) (i : Fin n) (x : Qubits n) :
    blk f ({i}ᶜ) x = signFn f x + signFn f (flipAt x i) := by
  unfold blk
  rw [← Finset.sum_filter]
  have hne : x ≠ flipAt x i := by
    intro h
    have := congrFun h i
    unfold flipAt at this; simp at this
  have : Finset.univ.filter (agree {i}ᶜ x) = {x, flipAt x i} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro h
      have h' : ∀ j, j ≠ i → x j = y j := fun j hj => h j (by simpa using hj)
      by_cases hy : y i = x i
      · left; funext j; by_cases hj : j = i
        · subst hj; exact hy
        · exact (h' j hj).symm
      · right; funext j; by_cases hj : j = i
        · subst hj; unfold flipAt; simp only [Function.update_self]
          revert hy; cases y j <;> cases x j <;> simp
        · rw [flipAt_ne x hj]; exact (h' j hj).symm
    · rintro (rfl | rfl)
      · intro j _; rfl
      · intro j hj
        have : j ≠ i := by simpa using hj
        rw [flipAt_ne x this]
  rw [this, Finset.sum_pair hne]

lemma tri (a b c : Bool) :
    (1 - (if a then (-1 : ℝ) else 1) * (if b then -1 else 1)) / 2 ≤
      (1 - (if a then (-1 : ℝ) else 1) * (if c then -1 else 1)) / 2 +
      (1 - (if b then (-1 : ℝ) else 1) * (if c then -1 else 1)) / 2 := by
  cases a <;> cases b <;> cases c <;> norm_num

open Classical in
theorem part2 {n : ℕ} (f : Qubits n → Bool) (T : Finset (Fin n)) (i : Fin n) (hi : i ∉ T) :
    infl f {i} / 2 ≤ distT f T := by
  set N : ℝ := 2 ^ n with hN
  have hNpos : 0 < N := by positivity
  have hk : 2 * (2 : ℝ) ^ ({i}ᶜ : Finset (Fin n)).card = N := by
    have := pow_card_mul n {i}
    rwa [Finset.card_singleton, pow_one] at this
  unfold distT
  obtain ⟨g, hgmem, hgeq⟩ := Finset.exists_mem_eq_inf'
    (⟨fun _ => false, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ _ _ => rfl⟩⟩ :
      (Finset.univ.filter fun g : Qubits n → Bool => IsTJunta g T).Nonempty) (hdist f)
  rw [hgeq]
  have hg : IsTJunta g T := (Finset.mem_filter.1 hgmem).2
  have hgx : ∀ x, g (flipAt x i) = g x := by
    intro x; symm; apply hg
    intro j hj
    have : j ≠ i := fun h => hi (h ▸ hj)
    rw [flipAt_ne x this]
  rw [infl_eq, total, P_eq, hdist_eq]
  simp_rw [blk_single]
  have hs : ∑ x, signFn f x * (signFn f x + signFn f (flipAt x i)) =
      N + ∑ x, signFn f x * signFn f (flipAt x i) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← sq, signFn_sq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_cube, mul_one]
  rw [hs]
  set s := ∑ x, signFn f x * signFn f (flipAt x i)
  set E := ∑ x, (1 - signFn f x * signFn g x) / 2
  have hE' : ∑ x, (1 - signFn f (flipAt x i) * signFn g (flipAt x i)) / 2 = E :=
    Equiv.sum_comp (flip_invol i).toPerm (fun x => (1 - signFn f x * signFn g x) / 2)
  have hpt : ∑ x, (1 - signFn f x * signFn f (flipAt x i)) / 2 ≤ E + E := by
    calc ∑ x, (1 - signFn f x * signFn f (flipAt x i)) / 2
        ≤ ∑ x, ((1 - signFn f x * signFn g x) / 2 +
            (1 - signFn f (flipAt x i) * signFn g (flipAt x i)) / 2) := by
          apply Finset.sum_le_sum; intro x _
          have := tri (f x) (f (flipAt x i)) (g x)
          unfold signFn
          rw [hgx x]
          exact this
      _ = E + E := by rw [Finset.sum_add_distrib, hE']
  have hss : ∑ x, (1 - signFn f x * signFn f (flipAt x i)) / 2 = (N - s) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card_cube, mul_one]
  rw [hss] at hpt
  have hkey : (1 - (N⁻¹) ^ 2 * 2 ^ ({i}ᶜ : Finset (Fin n)).card * (N + s)) / 2 = (N - s) / (4 * N) := by
    rw [← hk]; field_simp; ring
  rw [hkey, div_le_div_iff₀ (by positivity) hNpos]
  nlinarith

end OQJ221

open OptQJunta QAlgorithms in
theorem solution {n : ℕ} (f : Qubits n → Bool) (T : Finset (Fin n)) :
    2 * distT f T ≤ infl f Tᶜ ∧ ∀ i : Fin n, i ∉ T → infl f {i} / 2 ≤ distT f T :=
  ⟨OQJ221.part1 f T, fun i hi => OQJ221.part2 f T i hi⟩

#print axioms solution
