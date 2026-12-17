-- Prove2me | solution 1 for LeeYangTensors.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:19:06.944027+00:00
-- url     : https://prove2.me/submissions/4a0a1f0d-60c6-4da8-9937-3e9004d8368e

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit
import Theorems.hex_3d.hex_1e.Thm_LeeYangTensors_lemma_4

open ComplexConjugate
open Polynomial
open scoped ComplexOrder
open LeeYangTensors

namespace LY9

def appEquiv (n : ℕ) : (Fin n → Fin 2) × (Fin n → Fin 2) ≃ (Fin (n + n) → Fin 2) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun i => v (Fin.castAdd n i), fun i => v (Fin.natAdd n i))
  left_inv p := by
    rcases p with ⟨a, b⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact Fin.append_left a b i
    · exact Fin.append_right a b i
  right_inv v := by
    funext c
    refine Fin.addCases (fun i => ?_) (fun i => ?_) c
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ i

lemma genPoly_opTensor {n : ℕ} (P : QubitMatrix n) (w : Fin (n + n) → ℂ) :
    genPoly (opTensor P) w =
      ∑ a : Fin n → Fin 2, ∑ b : Fin n → Fin 2, P a b *
        ((∏ i : Fin n, if a i = 1 then w (Fin.castAdd n i) else 1) *
          ∏ i : Fin n, if b i = 1 then w (Fin.natAdd n i) else 1) := by
  unfold genPoly
  rw [← (appEquiv n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [Fin.prod_univ_add]
  simp only [appEquiv, Equiv.coe_fn_mk, opTensor, Fin.append_left, Fin.append_right]

lemma genPoly_zero {m : ℕ} (ψ : Tensor m) : genPoly ψ (fun _ => 0) = ψ (fun _ => 0) := by
  unfold genPoly
  rw [Finset.sum_eq_single (fun _ => (0 : Fin 2))]
  · rw [Finset.prod_eq_one]
    · ring
    · intro a _
      simp
  · intro v _ hv
    have : ∃ a, v a ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨a, ha⟩ := this
    have ha1 : v a = 1 := by
      revert ha
      generalize v a = u
      fin_cases u <;> simp
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha1]), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

def mono {n : ℕ} (s : Fin n → ℂ) (x : Fin n → Fin 2) : ℂ := ∏ a, if x a = 1 then s a else 1

lemma genPoly_eq_mono {n : ℕ} (φ : Tensor n) (s : Fin n → ℂ) :
    genPoly φ s = ∑ x, φ x * mono s x := rfl

lemma genPoly_opTensor_append {n : ℕ} (M : QubitMatrix n) (s t : Fin n → ℂ) :
    genPoly (opTensor M) (Fin.append s t) = ∑ x, ∑ y, M x y * (mono s x * mono t y) := by
  rw [genPoly_opTensor]
  simp only [Fin.append_left, Fin.append_right]
  rfl

lemma append_split {n : ℕ} (Z : Fin (n + n) → ℂ) :
    Z = Fin.append (fun i => Z (Fin.castAdd n i)) (fun i => Z (Fin.natAdd n i)) := by
  funext c
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c
  · rw [Fin.append_left]
  · rw [Fin.append_right]

lemma norm_append_lt {n : ℕ} (s t : Fin n → ℂ) (r : ℝ) (hs : ∀ a, ‖s a‖ < r)
    (ht : ∀ a, ‖t a‖ < r) : ∀ c, ‖Fin.append s t c‖ < r := by
  intro c
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c
  · rw [Fin.append_left]
    exact hs i
  · rw [Fin.append_right]
    exact ht i


/-- The restriction `t ↦ f_ψ(t z)` as a polynomial. -/
noncomputable def gpol {n : ℕ} (ψ : Tensor n) (z : Fin n → ℂ) : ℂ[X] :=
  ∑ x : Fin n → Fin 2, C (ψ x) * ∏ a, (if x a = 1 then C (z a) * X else 1)

lemma eval_gpol {n : ℕ} (ψ : Tensor n) (z : Fin n → ℂ) (t : ℂ) :
    (gpol ψ z).eval t = genPoly ψ (fun a => t * z a) := by
  unfold gpol genPoly
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [eval_mul, eval_C, eval_prod]
  congr 1
  refine Finset.prod_congr rfl (fun a _ => ?_)
  split_ifs
  · rw [eval_mul, eval_C, eval_X, mul_comm]
  · rw [eval_one]

lemma natDegree_gpol {n : ℕ} (ψ : Tensor n) (z : Fin n → ℂ) : (gpol ψ z).natDegree ≤ n := by
  unfold gpol
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x _
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ a, (if x a = 1 then C (z a) * X else (1 : ℂ[X])).natDegree
      ≤ ∑ _a : Fin n, 1 := by
        apply Finset.sum_le_sum
        intro a _
        split_ifs
        · exact (natDegree_C_mul_le _ _).trans (by simp)
        · simp
    _ = n := by simp

lemma prod_bound (R : ℝ) (hR : 1 < R) : ∀ s : Multiset ℂ, (∀ r ∈ s, R ≤ ‖r‖) →
    ‖(s.map (fun r => (0 : ℂ) - r)).prod‖ * (1 - 1 / R) ^ (Multiset.card s) ≤
      ‖(s.map (fun r => (1 : ℂ) - r)).prod‖ := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons r s ih =>
    intro h
    have hr : R ≤ ‖r‖ := h r (Multiset.mem_cons_self r s)
    have hs : ∀ r' ∈ s, R ≤ ‖r'‖ := fun r' hr' => h r' (Multiset.mem_cons_of_mem hr')
    have ih' := ih hs
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ]
    have hR0 : 0 < R := by linarith
    have hq : 0 ≤ 1 - 1 / R := by
      rw [sub_nonneg, div_le_one hR0]
      exact hR.le
    have hfac : ‖(0 : ℂ) - r‖ * (1 - 1 / R) ≤ ‖(1 : ℂ) - r‖ := by
      rw [zero_sub, norm_neg]
      have h1 : ‖r‖ - 1 ≤ ‖(1 : ℂ) - r‖ := by
        have := norm_sub_norm_le r 1
        rw [norm_one, norm_sub_rev] at this
        linarith
      have h2 : ‖r‖ * (1 - 1 / R) ≤ ‖r‖ - 1 := by
        have : ‖r‖ / R ≥ 1 := by rw [ge_iff_le, le_div_iff₀ hR0, one_mul]; exact hr
        have h3 : ‖r‖ * (1 - 1 / R) = ‖r‖ - ‖r‖ / R := by ring
        linarith
      linarith
    have hA : 0 ≤ ‖(s.map (fun r => (0 : ℂ) - r)).prod‖ := norm_nonneg _
    calc ‖(0 : ℂ) - r‖ * ‖(s.map (fun r => (0 : ℂ) - r)).prod‖ *
          ((1 - 1 / R) ^ Multiset.card s * (1 - 1 / R))
        = (‖(0 : ℂ) - r‖ * (1 - 1 / R)) *
            (‖(s.map (fun r => (0 : ℂ) - r)).prod‖ * (1 - 1 / R) ^ Multiset.card s) := by ring
      _ ≤ ‖(1 : ℂ) - r‖ * ‖(s.map (fun r => (1 : ℂ) - r)).prod‖ :=
          mul_le_mul hfac ih' (mul_nonneg hA (pow_nonneg hq _)) (norm_nonneg _)

/-- A polynomial of degree `≤ n` without zeros in `|t| < R` satisfies
`|p(1)| ≥ |p(0)| (1 - 1/R)^n`. -/
lemma root_bound (p : ℂ[X]) (n : ℕ) (hdeg : p.natDegree ≤ n) (R : ℝ) (hR : 1 < R)
    (hroots : ∀ t : ℂ, ‖t‖ < R → p.eval t ≠ 0) :
    ‖p.eval 0‖ * (1 - 1 / R) ^ n ≤ ‖p.eval 1‖ := by
  have hp0 : p ≠ 0 := by
    intro h
    apply hroots 0 (by simp; linarith)
    rw [h, eval_zero]
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := p))
  have hev : ∀ t : ℂ, p.eval t = p.leadingCoeff * (p.roots.map (fun r => t - r)).prod := by
    intro t
    conv_lhs => rw [← hsplit]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl (fun r _ => ?_)
    simp
  have hrootR : ∀ r ∈ p.roots, R ≤ ‖r‖ := by
    intro r hr
    by_contra hlt
    push Not at hlt
    exact hroots r hlt ((mem_roots hp0).mp hr)
  have hR0 : 0 < R := by linarith
  have hq0 : 0 ≤ 1 - 1 / R := by
    rw [sub_nonneg, div_le_one hR0]
    exact hR.le
  have hq1 : 1 - 1 / R ≤ 1 := by
    have : 0 < 1 / R := by positivity
    linarith
  have hb := prod_bound R hR p.roots hrootR
  rw [hev 0, hev 1, norm_mul, norm_mul]
  have hcard : Multiset.card p.roots ≤ n := (card_roots' p).trans hdeg
  have hpow : (1 - 1 / R) ^ n ≤ (1 - 1 / R) ^ Multiset.card p.roots :=
    pow_le_pow_of_le_one hq0 hq1 hcard
  calc ‖p.leadingCoeff‖ * ‖(p.roots.map (fun r => (0 : ℂ) - r)).prod‖ * (1 - 1 / R) ^ n
      ≤ ‖p.leadingCoeff‖ * ‖(p.roots.map (fun r => (0 : ℂ) - r)).prod‖ *
          (1 - 1 / R) ^ Multiset.card p.roots :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖p.leadingCoeff‖ * (‖(p.roots.map (fun r => (0 : ℂ) - r)).prod‖ *
          (1 - 1 / R) ^ Multiset.card p.roots) := by ring
    _ ≤ ‖p.leadingCoeff‖ * ‖(p.roots.map (fun r => (1 : ℂ) - r)).prod‖ :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)

lemma rpow_half (b : ℝ) (hb : 0 ≤ b) (n : ℕ) : b ^ ((n : ℝ) / 2) = Real.sqrt (b ^ n) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hb]
  congr 1
  ring

lemma rpow_neg_half (b : ℝ) (hb : 0 ≤ b) (n : ℕ) :
    b ^ (-(n : ℝ) / 2) = (Real.sqrt (b ^ n))⁻¹ := by
  rw [neg_div, Real.rpow_neg hb, rpow_half b hb n]

/-- The largest amplitude of a normalized `LY(1)` state is the all-zero one (Griffiths). -/
lemma amp_le {n : ℕ} (r : ℝ) (hr : 1 ≤ r) (ψ : Tensor n) (hnorm : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (hψ : IsLY r ψ) (x : Fin n → Fin 2) : ‖ψ x‖ ≤ ‖ψ 0‖ := by
  classical
  by_cases hx : x = 0
  · rw [hx]
  set ρm : QubitMatrix n := Matrix.vecMulVec ψ (star ψ) with hρm
  have hρ : IsDensity ρm := by
    refine ⟨Matrix.posSemidef_vecMulVec_self_star ψ, ?_⟩
    simp only [hρm, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply]
    have : ∀ a, ψ a * star (ψ a) = ((‖ψ a‖ ^ 2 : ℝ) : ℂ) := by
      intro a
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [this]
    rw [← Complex.ofReal_sum, hnorm, Complex.ofReal_one]
  have hρLY : IsLY 1 (opTensor ρm) := by
    refine ⟨one_pos, fun _ => one_pos, ?_⟩
    intro Z hZ
    rw [append_split Z, genPoly_opTensor_append]
    set s : Fin n → ℂ := fun j => Z (Fin.castAdd n j)
    set t : Fin n → ℂ := fun j => Z (Fin.natAdd n j)
    have hfac : ∑ a, ∑ b, ρm a b * (mono s a * mono t b) =
        genPoly ψ s * conj (genPoly ψ (fun j => conj (t j))) := by
      rw [genPoly_eq_mono, genPoly_eq_mono, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [hρm, Matrix.vecMulVec_apply, Pi.star_apply, mono, map_mul, map_prod]
      have : (∏ c, if b c = 1 then t c else 1) =
          ∏ c, (starRingEnd ℂ) (if b c = 1 then (starRingEnd ℂ) (t c) else 1) := by
        refine Finset.prod_congr rfl (fun c _ => ?_)
        split_ifs <;> simp
      rw [this, Complex.star_def]
      ring
    rw [hfac]
    apply mul_ne_zero
    · apply hψ.2.2
      intro j
      exact lt_of_lt_of_le (hZ _) hr
    · intro h0
      apply hψ.2.2 (fun j => conj (t j))
      · intro j
        rw [Complex.norm_conj]
        exact lt_of_lt_of_le (hZ _) hr
      · have := congrArg conj h0
        rwa [Complex.conj_conj, map_zero] at this
  set P : QubitMatrix n := Matrix.of fun a b =>
    (if a = 0 ∧ b = 0 then (1 : ℂ) else 0) - (if a = x ∧ b = x then 1 else 0) with hP
  have hPh : P.IsHermitian := by
    ext a b
    simp only [hP, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub]
    split_ifs <;> simp_all
  have hP00 : 0 < (P 0 0).re := by
    simp [hP, Ne.symm hx]
  have hPLY : IsLY 1 (opTensor P) := by
    refine ⟨one_pos, fun _ => one_pos, ?_⟩
    intro Z hZ
    rw [append_split Z, genPoly_opTensor_append]
    set s : Fin n → ℂ := fun j => Z (Fin.castAdd n j)
    set t : Fin n → ℂ := fun j => Z (Fin.natAdd n j)
    have hs : ∀ j, ‖s j‖ < 1 := fun j => hZ _
    have ht : ∀ j, ‖t j‖ < 1 := fun j => hZ _
    have hval : ∑ a, ∑ b, P a b * (mono s a * mono t b) = 1 - mono s x * mono t x := by
      simp only [hP, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
        zero_mul]
      have h1 : ∑ a : Fin n → Fin 2, ∑ b : Fin n → Fin 2,
          (if a = 0 ∧ b = 0 then mono s a * mono t b else 0) = mono s 0 * mono t 0 := by
        rw [Finset.sum_eq_single 0]
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb
            simp [hb]
          · intro h
            exact absurd (Finset.mem_univ _) h
        · intro a _ ha
          apply Finset.sum_eq_zero
          intro b _
          simp [ha]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have h2 : ∑ a : Fin n → Fin 2, ∑ b : Fin n → Fin 2,
          (if a = x ∧ b = x then mono s a * mono t b else 0) = mono s x * mono t x := by
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single x]
          · simp
          · intro b _ hb
            simp [hb]
          · intro h
            exact absurd (Finset.mem_univ _) h
        · intro a _ ha
          apply Finset.sum_eq_zero
          intro b _
          simp [ha]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [h1, h2]
      have hm0 : ∀ w : Fin n → ℂ, mono w 0 = 1 := by
        intro w
        unfold mono
        apply Finset.prod_eq_one
        intro c _
        simp
      rw [hm0, hm0, one_mul]
    rw [hval]
    -- `|s^x t^x| < 1` because `x ≠ 0`
    obtain ⟨c0, hc0⟩ : ∃ c0, x c0 = 1 := by
      by_contra hcon
      push Not at hcon
      apply hx
      funext c
      have := hcon c
      revert this
      generalize x c = u
      fin_cases u <;> simp
    have hmono : ∀ w : Fin n → ℂ, (∀ j, ‖w j‖ < 1) → ‖mono w x‖ < 1 := by
      intro w hw
      unfold mono
      rw [norm_prod, Fintype.prod_eq_mul_prod_compl c0]
      rw [if_pos hc0]
      have hrest : ∏ i ∈ ({c0}ᶜ : Finset (Fin n)), ‖(if x i = 1 then w i else 1)‖ ≤ 1 := by
        apply Finset.prod_le_one
        · intro i _
          exact norm_nonneg _
        · intro i _
          split_ifs
          · exact (hw i).le
          · simp
      calc ‖w c0‖ * ∏ i ∈ ({c0}ᶜ : Finset (Fin n)), ‖(if x i = 1 then w i else 1)‖
          ≤ ‖w c0‖ * 1 := mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hw c0
    intro h0
    have h1 : mono s x * mono t x = 1 := by linear_combination -h0
    have h2 := congrArg norm h1
    rw [norm_mul, norm_one] at h2
    have h3 := hmono s hs
    have h4 := hmono t ht
    have : ‖mono s x‖ * ‖mono t x‖ < 1 := by
      calc ‖mono s x‖ * ‖mono t x‖ ≤ ‖mono s x‖ * 1 :=
            mul_le_mul_of_nonneg_left h4.le (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact h3
    linarith
  have h := LeeYangTensors.lemma_4 P hPh hPLY hP00 ρm hρ hρLY
  -- `Tr(ρ P) = |ψ_0|² - |ψ_x|²`
  have htr : (ρm * P).trace = ((‖ψ 0‖ ^ 2 - ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    have hsq : ∀ a, ψ a * star (ψ a) = ((‖ψ a‖ ^ 2 : ℝ) : ℂ) := by
      intro a
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hρm, hP, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    have h1 : ∑ a : Fin n → Fin 2, ∑ b : Fin n → Fin 2,
        (if b = 0 ∧ a = 0 then ψ a * star (ψ b) else 0) = ψ 0 * star (ψ 0) := by
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb
          simp [hb]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        apply Finset.sum_eq_zero
        intro b _
        simp [ha]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have h2 : ∑ a : Fin n → Fin 2, ∑ b : Fin n → Fin 2,
        (if b = x ∧ a = x then ψ a * star (ψ b) else 0) = ψ x * star (ψ x) := by
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hb
          simp [hb]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        apply Finset.sum_eq_zero
        intro b _
        simp [ha]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [h1, h2, hsq, hsq]
    push_cast
    ring
  rw [htr, Complex.ofReal_re] at h
  have h' : ‖ψ x‖ ^ 2 ≤ ‖ψ 0‖ ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h'

end LY9

open LY9 in
theorem solution {n : ℕ} (r ρ : ℝ) (hr : 1 < r) (hρ : ρ = (1 + r) / 2)
    (ψ ϕ : Tensor n) (hϕ : ϕ ≠ 0) (hnorm : ∑ x, ‖ψ x‖ ^ 2 = 1) (hψ : IsLY r ψ)
    (hclose : Real.sqrt (∑ x, ‖ψ x - ϕ x‖ ^ 2)
      ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) * (1 + ρ ^ 2) ^ (-(n : ℝ) / 2)
          * Real.exp (-((n : ℝ) * (r + 1)) / (r - 1))) :
    IsLY ρ ϕ := by
  have hr0 : 0 < r := by linarith
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  refine ⟨hρ0, fun _ => hρ0, ?_⟩
  intro z hz
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- no variables: the generating polynomial is the single entry of `ϕ`
    subst hn
    intro h0
    apply hϕ
    funext x
    have hx : x = (0 : Fin 0 → Fin 2) := Subsingleton.elim _ _
    unfold genPoly at h0
    rw [Finset.sum_eq_single (0 : Fin 0 → Fin 2)
      (fun y _ hy => absurd (Subsingleton.elim y 0) hy)
      (fun h => absurd (Finset.mem_univ _) h)] at h0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h0
    rw [hx]
    exact h0
  -- constants
  set X : ℝ := (r + 1) / (r - 1) with hX
  have hr1 : 0 < r - 1 := by linarith
  have hXpos : 0 < X := by positivity
  set R : ℝ := r / ρ with hR
  have hRgt : 1 < R := by
    rw [hR, lt_div_iff₀ hρ0, one_mul, hρ]
    linarith
  have h1R : 1 - 1 / R = 1 / (1 + X) := by
    rw [hR, hX, hρ]
    field_simp
    ring
  -- lower bound for `f_ψ` on the polydisk of radius `ρ`
  have hg : ‖ψ 0‖ * (1 / (1 + X)) ^ n ≤ ‖genPoly ψ z‖ := by
    have hb := root_bound (gpol ψ z) n (natDegree_gpol ψ z) R hRgt (by
      intro t ht
      rw [eval_gpol]
      apply hψ.2.2
      intro a
      rw [norm_mul]
      have h1 : ‖t‖ * ‖z a‖ < R * ρ :=
        mul_lt_mul'' ht (hz a) (norm_nonneg _) (norm_nonneg _)
      have h2 : R * ρ = r := by rw [hR]; field_simp
      linarith)
    rw [eval_gpol, eval_gpol, h1R] at hb
    have e0 : (fun a => (0 : ℂ) * z a) = fun _ => 0 := by funext a; simp
    have e1 : (fun a => (1 : ℂ) * z a) = z := by funext a; simp
    rw [e0, e1, genPoly_zero] at hb
    exact hb
  -- the all-zero amplitude is at least `2^{-n/2}`
  have hamp : 1 ≤ ‖ψ 0‖ * Real.sqrt (2 ^ n) := by
    have hle : ∀ x, ‖ψ x‖ ^ 2 ≤ ‖ψ 0‖ ^ 2 := fun x =>
      pow_le_pow_left₀ (norm_nonneg _) (amp_le r hr.le ψ hnorm hψ x) 2
    have hsum : (1 : ℝ) ≤ 2 ^ n * ‖ψ 0‖ ^ 2 := by
      rw [← hnorm]
      calc ∑ x, ‖ψ x‖ ^ 2 ≤ ∑ _x : Fin n → Fin 2, ‖ψ 0‖ ^ 2 := Finset.sum_le_sum (fun x _ => hle x)
        _ = 2 ^ n * ‖ψ 0‖ ^ 2 := by simp
    have h2 : (‖ψ 0‖ * Real.sqrt (2 ^ n)) ^ 2 = 2 ^ n * ‖ψ 0‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have h3 : (1 : ℝ) ^ 2 ≤ (‖ψ 0‖ * Real.sqrt (2 ^ n)) ^ 2 := by rw [h2, one_pow]; exact hsum
    exact (sq_le_sq₀ zero_le_one (by positivity)).mp h3
  -- perturbation bound
  set ε : ℝ := Real.sqrt (∑ x, ‖ψ x - ϕ x‖ ^ 2) with hε
  have hpert : ‖genPoly ϕ z - genPoly ψ z‖ ≤ ε * Real.sqrt ((1 + ρ ^ 2) ^ n) := by
    set w : (Fin n → Fin 2) → ℝ := fun x => ∏ a, (if x a = 1 then ρ else 1) with hw
    have hmono : ∀ x, ‖mono z x‖ ≤ w x := by
      intro x
      unfold mono
      rw [norm_prod]
      apply Finset.prod_le_prod (fun a _ => norm_nonneg _)
      intro a _
      split_ifs
      · exact (hz a).le
      · simp
    have hw2 : ∑ x, w x ^ 2 = (1 + ρ ^ 2) ^ n := by
      have : ∀ x, w x ^ 2 = ∏ a, (if x a = 1 then ρ ^ 2 else 1) := by
        intro x
        rw [hw, ← Finset.prod_pow]
        refine Finset.prod_congr rfl (fun a _ => ?_)
        split_ifs <;> simp
      simp only [this]
      rw [← Fintype.piFinset_univ,
        Finset.sum_prod_piFinset Finset.univ (fun (_ : Fin n) (b : Fin 2) => if b = 1 then ρ ^ 2 else 1)]
      simp [Fin.sum_univ_two, add_comm]
    calc ‖genPoly ϕ z - genPoly ψ z‖
        = ‖∑ x, (ϕ x - ψ x) * mono z x‖ := by
          rw [genPoly_eq_mono, genPoly_eq_mono, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl (fun x _ => ?_)
          ring
      _ ≤ ∑ x, ‖ψ x - ϕ x‖ * w x := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
          rw [norm_mul, norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (hmono x) (norm_nonneg _)
      _ ≤ Real.sqrt (∑ x, ‖ψ x - ϕ x‖ ^ 2) * Real.sqrt (∑ x, w x ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ = ε * Real.sqrt ((1 + ρ ^ 2) ^ n) := by rw [hw2]
  -- rewrite the hypothesis on `ε`
  have h2pos : 0 < Real.sqrt (2 ^ n) := Real.sqrt_pos.mpr (by positivity)
  have hρpos : 0 < Real.sqrt ((1 + ρ ^ 2) ^ n) := Real.sqrt_pos.mpr (by positivity)
  have hexp : Real.exp (-((n : ℝ) * (r + 1)) / (r - 1)) = Real.exp (-X) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [hX]
    ring
  rw [rpow_neg_half 2 (by norm_num) n, rpow_neg_half (1 + ρ ^ 2) (by positivity) n, hexp] at hclose
  have hclose' : ε * Real.sqrt ((1 + ρ ^ 2) ^ n) * Real.sqrt (2 ^ n) ≤ Real.exp (-X) ^ n := by
    have := mul_le_mul_of_nonneg_right hclose (mul_nonneg hρpos.le h2pos.le)
    calc ε * Real.sqrt ((1 + ρ ^ 2) ^ n) * Real.sqrt (2 ^ n)
        = ε * (Real.sqrt ((1 + ρ ^ 2) ^ n) * Real.sqrt (2 ^ n)) := by ring
      _ ≤ (Real.sqrt (2 ^ n))⁻¹ * (Real.sqrt ((1 + ρ ^ 2) ^ n))⁻¹ * Real.exp (-X) ^ n *
          (Real.sqrt ((1 + ρ ^ 2) ^ n) * Real.sqrt (2 ^ n)) := this
      _ = Real.exp (-X) ^ n := by field_simp
  -- strict comparison `1/(1+X) > e^{-X}`
  have hcmp : Real.exp (-X) < 1 / (1 + X) := by
    have h1 := Real.add_one_lt_exp (ne_of_gt hXpos)
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos X) (by positivity)]
    linarith
  have hcmpn : Real.exp (-X) ^ n < (1 / (1 + X)) ^ n :=
    pow_lt_pow_left₀ hcmp (Real.exp_pos _).le (by omega)
  -- conclusion
  intro h0
  have hφψ : ‖genPoly ψ z‖ ≤ ε * Real.sqrt ((1 + ρ ^ 2) ^ n) := by
    have := hpert
    rw [h0, zero_sub, norm_neg] at this
    exact this
  have key1 : ‖ψ 0‖ * (1 / (1 + X)) ^ n * Real.sqrt (2 ^ n) ≤ Real.exp (-X) ^ n := by
    have := mul_le_mul_of_nonneg_right (hg.trans hφψ) h2pos.le
    linarith
  have key2 : (1 / (1 + X)) ^ n ≤ ‖ψ 0‖ * (1 / (1 + X)) ^ n * Real.sqrt (2 ^ n) := by
    have hpos : 0 ≤ (1 / (1 + X)) ^ n := by positivity
    nlinarith
  linarith
