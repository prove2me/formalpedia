-- Prove2me | solution 1 for GaussConstCopies.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:48:09.616428+00:00
-- url     : https://prove2.me/submissions/7880a96c-e998-4c39-962c-8c1f7c4e6722

import Definitions.hex_9f.hex_da.Def_GaussConstCopies_TwoCopyTest
import Theorems.hex_63.hex_31.Thm_GaussConstCopies_lemma_3_1
import Theorems.hex_e1.hex_a7.Thm_GaussConstCopies_lemma_3_3

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

open GaussConstCopies
open scoped ComplexConjugate

namespace T34


section Basic
variable {ι : Type*}

lemma inner_selfAdj {γ : Type*} (P : Ell2 γ →L[ℂ] Ell2 γ) (hsa : IsSelfAdjoint P)
    (u w : Ell2 γ) : inner ℂ u (P w) = inner ℂ (P u) w := by
  have := ContinuousLinearMap.adjoint_inner_right P u w
  rw [hsa.adjoint_eq] at this
  exact this

lemma P_idem {γ : Type*} (P : Ell2 γ →L[ℂ] Ell2 γ) (hP : IsStarProjection P) (Φ : Ell2 γ) :
    P (P Φ) = P Φ := by
  have h := hP.isIdempotentElem
  have := congrArg (fun T : Ell2 γ →L[ℂ] Ell2 γ => T Φ) h
  simpa using this

lemma inner_P_self {γ : Type*} (P : Ell2 γ →L[ℂ] Ell2 γ) (hP : IsStarProjection P) (Φ : Ell2 γ) :
    inner ℂ Φ (P Φ) = ((‖P Φ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← P_idem P hP Φ, inner_selfAdj P hP.isSelfAdjoint, P_idem P hP Φ]
  rw [inner_self_eq_norm_sq_to_K]
  push_cast; rfl

lemma norm_P_le {γ : Type*} (P : Ell2 γ →L[ℂ] Ell2 γ) (hP : IsStarProjection P) (Φ : Ell2 γ) :
    ‖P Φ‖ ≤ ‖Φ‖ := by
  have h := inner_P_self P hP Φ
  have h2 : ‖P Φ‖ ^ 2 ≤ ‖Φ‖ * ‖P Φ‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) Φ (P Φ)
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    exact this
  rcases eq_or_lt_of_le (norm_nonneg (P Φ)) with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

lemma acc_eq {γ : Type*} (P : Ell2 γ →L[ℂ] Ell2 γ) (hP : IsStarProjection P) (Φ : Ell2 γ) :
    acc P Φ = ‖P Φ‖ ^ 2 := by
  unfold acc
  rw [inner_P_self P hP Φ, Complex.ofReal_re]

lemma tensorVec_sub_left {α β : Type*} (u v : Ell2 α) (w : Ell2 β) :
    tensorVec (u - v) w = tensorVec u w - tensorVec v w := by
  ext p; simp [tensorVec, sub_mul]; rfl

lemma tensorVec_sub_right {α β : Type*} (u : Ell2 α) (v w : Ell2 β) :
    tensorVec u (v - w) = tensorVec u v - tensorVec u w := by
  ext p; simp [tensorVec, mul_sub]; rfl

lemma ketRight_sub {α β : Type*} (x y : Ell2 β) :
    (ketRight x : Ell2 α →L[ℂ] Ell2 (α × β)) - ketRight y = ketRight (x - y) := by
  ext1 u
  simp only [ContinuousLinearMap.sub_apply]
  show tensorVec u x - tensorVec u y = tensorVec u (x - y)
  rw [tensorVec_sub_right]

lemma norm_ketRight_le {α β : Type*} (x : Ell2 β) :
    ‖(ketRight x : Ell2 α →L[ℂ] Ell2 (α × β))‖ ≤ ‖x‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

lemma norm_adj_ketRight_le {α β : Type*} (x : Ell2 β) (Φ : Ell2 (α × β)) :
    ‖ContinuousLinearMap.adjoint (ketRight x : Ell2 α →L[ℂ] Ell2 (α × β)) Φ‖ ≤ ‖x‖ * ‖Φ‖ := by
  calc _ ≤ ‖ContinuousLinearMap.adjoint (ketRight x : Ell2 α →L[ℂ] Ell2 (α × β))‖ * ‖Φ‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖(ketRight x : Ell2 α →L[ℂ] Ell2 (α × β))‖ * ‖Φ‖ := by
        rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ ‖x‖ * ‖Φ‖ := mul_le_mul_of_nonneg_right (norm_ketRight_le x) (norm_nonneg _)

lemma norm_tensor_sub (x y : Ell2 ι) :
    ‖tensorVec x x - tensorVec y y‖ ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := by
  have e : tensorVec x x - tensorVec y y = tensorVec (x - y) x + tensorVec y (x - y) := by
    rw [tensorVec_sub_left, tensorVec_sub_right]; abel
  rw [e]
  calc _ ≤ ‖tensorVec (x - y) x‖ + ‖tensorVec y (x - y)‖ := norm_add_le _ _
    _ = ‖x - y‖ * ‖x‖ + ‖y‖ * ‖x - y‖ := by rw [norm_tensorVec, norm_tensorVec]
    _ = _ := by ring

end Basic

section Grad
variable {ι : Type*} (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι))

lemma gradField_eq (ψ : Ell2 ι) : gradField P ψ =
    (4 : ℂ) • ContinuousLinearMap.adjoint (ketRight ψ) (P (tensorVec ψ ψ)) -
      ((4 * pAcc P ψ : ℝ) : ℂ) • ψ := rfl

lemma pAcc_eq (hP : IsStarProjection P) (ψ : Ell2 ι) :
    pAcc P ψ = ‖P (tensorVec ψ ψ)‖ ^ 2 := acc_eq P hP _

lemma pAcc_nonneg (hP : IsStarProjection P) (ψ : Ell2 ι) : 0 ≤ pAcc P ψ := by
  rw [pAcc_eq P hP]; positivity

lemma norm_PT_le (hP : IsStarProjection P) (ψ : Ell2 ι) :
    ‖P (tensorVec ψ ψ)‖ ≤ ‖ψ‖ ^ 2 := by
  calc ‖P (tensorVec ψ ψ)‖ ≤ ‖tensorVec ψ ψ‖ := norm_P_le P hP _
    _ = ‖ψ‖ ^ 2 := by rw [norm_tensorVec, sq]

lemma re_inner_grad (hP : IsStarProjection P) (ψ : Ell2 ι) :
    RCLike.re (inner ℂ ψ (gradField P ψ)) = 4 * pAcc P ψ * (1 - ‖ψ‖ ^ 2) := by
  rw [gradField_eq, inner_sub_right, inner_smul_right, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right]
  have h1 : (ketRight ψ : Ell2 ι →L[ℂ] Ell2 (ι × ι)) ψ = tensorVec ψ ψ := rfl
  rw [h1]
  have h2 : (inner ℂ (tensorVec ψ ψ) (P (tensorVec ψ ψ))).re = pAcc P ψ := rfl
  have h3 : (inner ℂ ψ ψ).re = ‖ψ‖ ^ 2 := by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) ψ
    rwa [RCLike.re_to_complex] at this
  rw [map_sub, RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul, h3,
    show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, h2]
  ring

lemma pAcc_le_one (hP : IsStarProjection P) (ψ : Ell2 ι) (hψ : ‖ψ‖ ≤ 1) : pAcc P ψ ≤ 1 := by
  rw [pAcc_eq P hP]
  have h := norm_PT_le P hP ψ
  have h0 : ‖ψ‖ ^ 2 ≤ 1 := by
    have := norm_nonneg ψ
    nlinarith
  have h1 := norm_nonneg (P (tensorVec ψ ψ))
  nlinarith

lemma norm_A_le (hP : IsStarProjection P) (ψ : Ell2 ι) (hψ : ‖ψ‖ ≤ 1) :
    ‖ContinuousLinearMap.adjoint (ketRight ψ) (P (tensorVec ψ ψ))‖ ≤ 1 := by
  have h := norm_adj_ketRight_le ψ (P (tensorVec ψ ψ))
  have h2 := norm_PT_le P hP ψ
  have h0 := norm_nonneg ψ
  have h3 : ‖ψ‖ ^ 2 ≤ 1 := by nlinarith
  calc _ ≤ ‖ψ‖ * ‖P (tensorVec ψ ψ)‖ := h
    _ ≤ 1 * 1 := by
        apply mul_le_mul hψ (h2.trans h3) (norm_nonneg _) (by norm_num)
    _ = 1 := by norm_num

lemma norm_grad_le (hP : IsStarProjection P) (ψ : Ell2 ι) (hψ : ‖ψ‖ ≤ 1) :
    ‖gradField P ψ‖ ≤ 8 := by
  rw [gradField_eq]
  have hA := norm_A_le P hP ψ hψ
  have hp0 := pAcc_nonneg P hP ψ
  have hp1 := pAcc_le_one P hP ψ hψ
  calc _ ≤ ‖(4 : ℂ) • ContinuousLinearMap.adjoint (ketRight ψ) (P (tensorVec ψ ψ))‖ +
        ‖((4 * pAcc P ψ : ℝ) : ℂ) • ψ‖ := norm_sub_le _ _
    _ = 4 * ‖ContinuousLinearMap.adjoint (ketRight ψ) (P (tensorVec ψ ψ))‖ +
        (4 * pAcc P ψ) * ‖ψ‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        norm_num
    _ ≤ 4 * 1 + (4 * 1) * 1 := by
        gcongr
    _ = 8 := by norm_num

lemma pAcc_lip (hP : IsStarProjection P) (x y : Ell2 ι) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |pAcc P x - pAcc P y| ≤ 4 * ‖x - y‖ := by
  rw [pAcc_eq P hP, pAcc_eq P hP]
  have hT := norm_tensor_sub x y
  have h1 : ‖P (tensorVec x x) - P (tensorVec y y)‖ ≤ 2 * ‖x - y‖ := by
    rw [← map_sub]
    calc _ ≤ ‖tensorVec x x - tensorVec y y‖ := norm_P_le P hP _
      _ ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := hT
      _ ≤ ‖x - y‖ * 2 := by gcongr; linarith
      _ = 2 * ‖x - y‖ := by ring
  have h2 := abs_norm_sub_norm_le (P (tensorVec x x)) (P (tensorVec y y))
  have hx2 := norm_PT_le P hP x
  have hy2 := norm_PT_le P hP y
  have hx3 : ‖x‖ ^ 2 ≤ 1 := by have := norm_nonneg x; nlinarith
  have hy3 : ‖y‖ ^ 2 ≤ 1 := by have := norm_nonneg y; nlinarith
  rw [show ‖P (tensorVec x x)‖ ^ 2 - ‖P (tensorVec y y)‖ ^ 2 =
    (‖P (tensorVec x x)‖ - ‖P (tensorVec y y)‖) * (‖P (tensorVec x x)‖ + ‖P (tensorVec y y)‖)
    by ring, abs_mul]
  have hs : |‖P (tensorVec x x)‖ + ‖P (tensorVec y y)‖| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]; linarith
  calc _ ≤ (2 * ‖x - y‖) * 2 := by
        apply mul_le_mul (h2.trans h1) hs (abs_nonneg _) (by positivity)
    _ = 4 * ‖x - y‖ := by ring

lemma grad_lip (hP : IsStarProjection P) (x y : Ell2 ι) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖gradField P x - gradField P y‖ ≤ 32 * ‖x - y‖ := by
  rw [gradField_eq, gradField_eq]
  set Ax := ContinuousLinearMap.adjoint (ketRight x) (P (tensorVec x x)) with hAx
  set Ay := ContinuousLinearMap.adjoint (ketRight y) (P (tensorVec y y)) with hAy
  have hA : ‖Ax - Ay‖ ≤ 3 * ‖x - y‖ := by
    have e : Ax - Ay = ContinuousLinearMap.adjoint (ketRight (x - y)) (P (tensorVec x x)) +
        ContinuousLinearMap.adjoint (ketRight y) (P (tensorVec x x) - P (tensorVec y y)) := by
      rw [hAx, hAy, ← ketRight_sub, map_sub, map_sub, ContinuousLinearMap.sub_apply]
      abel
    rw [e]
    have h1 := norm_adj_ketRight_le (x - y) (P (tensorVec x x))
    have h2 := norm_adj_ketRight_le y (P (tensorVec x x) - P (tensorVec y y))
    have h3 : ‖P (tensorVec x x)‖ ≤ 1 := by
      have := norm_PT_le P hP x; have := norm_nonneg x; nlinarith
    have h4 : ‖P (tensorVec x x) - P (tensorVec y y)‖ ≤ 2 * ‖x - y‖ := by
      rw [← map_sub]
      calc _ ≤ ‖tensorVec x x - tensorVec y y‖ := norm_P_le P hP _
        _ ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := norm_tensor_sub x y
        _ ≤ ‖x - y‖ * 2 := by gcongr; linarith
        _ = 2 * ‖x - y‖ := by ring
    calc _ ≤ ‖ContinuousLinearMap.adjoint (ketRight (x - y)) (P (tensorVec x x))‖ +
          ‖ContinuousLinearMap.adjoint (ketRight y) (P (tensorVec x x) - P (tensorVec y y))‖ :=
          norm_add_le _ _
      _ ≤ ‖x - y‖ * 1 + 1 * (2 * ‖x - y‖) := by
          gcongr
          · exact h1.trans (by gcongr)
          · exact h2.trans (mul_le_mul hy h4 (norm_nonneg _) (by norm_num))
      _ = 3 * ‖x - y‖ := by ring
  have hp := pAcc_lip P hP x y hx hy
  have hp0 := pAcc_nonneg P hP y
  have hp1 := pAcc_le_one P hP y hy
  have e2 : (4 : ℂ) • Ax - ((4 * pAcc P x : ℝ) : ℂ) • x - ((4 : ℂ) • Ay - ((4 * pAcc P y : ℝ) : ℂ) • y) =
      (4 : ℂ) • (Ax - Ay) - (((4 * (pAcc P x - pAcc P y) : ℝ) : ℂ) • x +
        ((4 * pAcc P y : ℝ) : ℂ) • (x - y)) := by
    push_cast
    simp only [mul_sub, sub_smul, smul_sub]
    abel
  rw [e2]
  calc _ ≤ ‖(4 : ℂ) • (Ax - Ay)‖ + (‖((4 * (pAcc P x - pAcc P y) : ℝ) : ℂ) • x‖ +
        ‖((4 * pAcc P y : ℝ) : ℂ) • (x - y)‖) :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ = 4 * ‖Ax - Ay‖ + (4 * |pAcc P x - pAcc P y| * ‖x‖ + 4 * pAcc P y * ‖x - y‖) := by
        rw [norm_smul, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4),
          abs_of_nonneg hp0]
        norm_num
    _ ≤ 4 * (3 * ‖x - y‖) + (4 * (4 * ‖x - y‖) * 1 + 4 * 1 * ‖x - y‖) := by
        gcongr
    _ = 32 * ‖x - y‖ := by ring

end Grad

section Ret
variable {ι : Type*}

/-- The radial retraction onto the closed unit ball. -/
noncomputable def ret (x : Ell2 ι) : Ell2 ι := (((max 1 ‖x‖)⁻¹ : ℝ) : ℂ) • x

lemma norm_ret_le (x : Ell2 ι) : ‖ret x‖ ≤ 1 := by
  unfold ret
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (lt_max_of_lt_left one_pos))]
  rw [inv_mul_le_iff₀ (lt_max_of_lt_left one_pos)]
  simp

lemma ret_of_le (x : Ell2 ι) (h : ‖x‖ ≤ 1) : ret x = x := by
  unfold ret; rw [max_eq_left h]; simp

lemma ret_lip (x y : Ell2 ι) : ‖ret x - ret y‖ ≤ 2 * ‖x - y‖ := by
  unfold ret
  set a := max 1 ‖x‖ with ha
  set b := max 1 ‖y‖ with hb
  have ha1 : 1 ≤ a := le_max_left _ _
  have hb1 : 1 ≤ b := le_max_left _ _
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hab : |a - b| ≤ ‖x - y‖ := by
    have h1 : |a - b| ≤ |‖x‖ - ‖y‖| := by
      rw [ha, hb, max_comm 1 ‖x‖, max_comm 1 ‖y‖]; exact abs_max_sub_max_le_abs _ _ _
    exact h1.trans (abs_norm_sub_norm_le x y)
  have e : ((a⁻¹ : ℝ) : ℂ) • x - ((b⁻¹ : ℝ) : ℂ) • y =
      ((a⁻¹ : ℝ) : ℂ) • (x - y) + ((a⁻¹ - b⁻¹ : ℝ) : ℂ) • y := by
    push_cast
    rw [smul_sub, sub_smul]; abel
  rw [e]
  have hyb : ‖y‖ ≤ b := le_max_right _ _
  calc _ ≤ ‖((a⁻¹ : ℝ) : ℂ) • (x - y)‖ + ‖((a⁻¹ - b⁻¹ : ℝ) : ℂ) • y‖ := norm_add_le _ _
    _ = a⁻¹ * ‖x - y‖ + |a⁻¹ - b⁻¹| * ‖y‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha0)]
    _ ≤ 1 * ‖x - y‖ + ‖x - y‖ := by
        gcongr
        · exact inv_le_one_of_one_le₀ ha1
        · rw [show a⁻¹ - b⁻¹ = (b - a) / (a * b) by field_simp, abs_div,
            abs_of_pos (mul_pos ha0 hb0)]
          rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos ha0 hb0)]
          rw [abs_sub_comm] at hab
          calc |b - a| * ‖y‖ ≤ ‖x - y‖ * b := mul_le_mul hab hyb (norm_nonneg _) (norm_nonneg _)
            _ ≤ ‖x - y‖ * (a * b) := by
                apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
                nlinarith
    _ = 2 * ‖x - y‖ := by ring

end Ret

section Cons
variable {ι : Type*}

/-- Norm conservation along a curve whose velocity field is radially non-expanding. -/
lemma norm_conserve (c : ℝ → Ell2 ι) (v : Ell2 ι → Ell2 ι)
    (hc : ∀ t, 0 ≤ t → HasDerivWithinAt c (v (c t)) (Set.Ici 0) t) (h0 : ‖c 0‖ = 1)
    (hv : ∀ x, (‖x‖ ^ 2 - 1) * RCLike.re (inner ℂ x (v x)) ≤ 0) :
    ∀ t, 0 ≤ t → ‖c t‖ = 1 := by
  set H : ℝ → ℝ := fun t => (‖c t‖ ^ 2 - 1) ^ 2 with hH
  have hderiv : ∀ t, 0 ≤ t → HasDerivWithinAt H
      (2 * (‖c t‖ ^ 2 - 1) * (2 * RCLike.re (inner ℂ (c t) (v (c t))))) (Set.Ici 0) t := by
    intro t ht
    have h1 := (hc t ht).inner ℂ (hc t ht)
    have h2 : HasDerivWithinAt (fun s => ‖c s‖ ^ 2)
        (2 * RCLike.re (inner ℂ (c t) (v (c t)))) (Set.Ici 0) t := by
      have := (RCLike.reCLM (K := ℂ)).hasFDerivAt.comp_hasDerivWithinAt t h1
      convert this using 1
      all_goals first
        | rfl
        | (funext s; rw [Function.comp_apply, RCLike.reCLM_apply, inner_self_eq_norm_sq])
        | (rw [RCLike.reCLM_apply, map_add, inner_re_symm (𝕜 := ℂ) (v (c t)) (c t)]; ring)
    have h3 := (h2.sub_const 1).pow 2
    convert h3 using 1
    all_goals first
      | rfl
      | (norm_num; done)
      | (simp; ring)
      | ring
  have hder_nonpos : ∀ t, 0 ≤ t →
      2 * (‖c t‖ ^ 2 - 1) * (2 * RCLike.re (inner ℂ (c t) (v (c t)))) ≤ 0 := by
    intro t ht
    have := hv (c t)
    nlinarith
  have hanti : AntitoneOn H (Set.Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    · intro t ht
      exact (hderiv t ht).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht ⊢
      exact (hderiv t (le_of_lt ht)).mono Set.Ioi_subset_Ici_self
    · intro t ht
      rw [interior_Ici] at ht
      exact hder_nonpos t (le_of_lt ht)
  intro t ht
  have h1 : H t ≤ H 0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have h2 : H 0 = 0 := by
    simp only [hH, h0]; norm_num
  have h3 : H t = 0 := le_antisymm (h2 ▸ h1) (by positivity)
  simp only [hH] at h3
  have h4 : ‖c t‖ ^ 2 = 1 := by nlinarith [sq_nonneg (‖c t‖ ^ 2 - 1)]
  have h5 := norm_nonneg (c t)
  nlinarith

end Cons

section ODE
variable {ι : Type*} (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι))

/-- The globally Lipschitz modification of the gradient field. -/
noncomputable def gmod (x : Ell2 ι) : Ell2 ι := gradField P (ret x)

lemma gmod_lip (hP : IsStarProjection P) : LipschitzWith 64 (gmod P) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  unfold gmod
  calc _ ≤ 32 * ‖ret x - ret y‖ := grad_lip P hP _ _ (norm_ret_le x) (norm_ret_le y)
    _ ≤ 32 * (2 * ‖x - y‖) := by gcongr; exact ret_lip x y
    _ = ((64 : NNReal) : ℝ) * ‖x - y‖ := by push_cast; ring

lemma gmod_bound (hP : IsStarProjection P) (x : Ell2 ι) : ‖gmod P x‖ ≤ 8 :=
  norm_grad_le P hP _ (norm_ret_le x)

lemma grad_radial (hP : IsStarProjection P) (x : Ell2 ι) :
    (‖x‖ ^ 2 - 1) * RCLike.re (inner ℂ x (gradField P x)) ≤ 0 := by
  rw [re_inner_grad P hP]
  have h1 := pAcc_nonneg P hP x
  have h2 := mul_nonneg h1 (sq_nonneg (‖x‖ ^ 2 - 1))
  nlinarith

lemma gmod_radial (hP : IsStarProjection P) (x : Ell2 ι) :
    (‖x‖ ^ 2 - 1) * RCLike.re (inner ℂ x (gmod P x)) ≤ 0 := by
  unfold gmod
  by_cases h : ‖x‖ ≤ 1
  · rw [ret_of_le x h]; exact grad_radial P hP x
  · push_neg at h
    have hx0 : 0 < ‖x‖ := by linarith
    have hu_eq : ret x = ((‖x‖⁻¹ : ℝ) : ℂ) • x := by unfold ret; rw [max_eq_right h.le]
    have hxu : x = ((‖x‖ : ℝ) : ℂ) • ret x := by
      rw [hu_eq, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hx0.ne', Complex.ofReal_one,
        one_smul]
    have hu1 : ‖ret x‖ = 1 := by
      rw [hu_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx0),
        inv_mul_cancel₀ hx0.ne']
    have hre : ∀ g : Ell2 ι, RCLike.re (inner ℂ x g) = ‖x‖ * RCLike.re (inner ℂ (ret x) g) := by
      intro g
      have : inner ℂ x g = inner ℂ (((‖x‖ : ℝ) : ℂ) • ret x) g := by rw [← hxu]
      rw [this, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, RCLike.re_to_complex,
        Complex.re_ofReal_mul]
    rw [hre, re_inner_grad P hP, hu1]
    norm_num

lemma exists_sol (hP : IsStarProjection P) (ψ₀ : Ell2 ι) (T : ℝ) (hT : 0 ≤ T) :
    ∃ α : ℝ → Ell2 ι, α 0 = ψ₀ ∧
      ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt α (gmod P (α t)) (Set.Icc 0 T) t := by
  have hPL : IsPicardLindelof (fun _ => gmod P) (tmin := 0) (tmax := T) ⟨0, ⟨le_rfl, hT⟩⟩ ψ₀
      ⟨8 * T, by positivity⟩ 0 8 64 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht; exact (gmod_lip P hP).lipschitzOnWith
    · intro x hx; exact continuousOn_const
    · intro t ht x hx; exact gmod_bound P hP x
    · simp only [NNReal.coe_mk, NNReal.coe_zero, sub_zero, NNReal.coe_ofNat]
      rw [max_eq_left (by linarith)]
      exact le_of_eq rfl
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, hα⟩

lemma Icc_mem_nhdsGE_of_lt (a T t : ℝ) (ha : a ≤ t) (ht : t < T) :
    Set.Icc a T ∈ nhdsWithin t (Set.Ici t) :=
  Filter.mem_of_superset (Icc_mem_nhdsGE ht) (Set.Icc_subset_Icc_left ha)

lemma Icc_mem_nhdsWithin_Ici0 (T t : ℝ) (ht0 : 0 ≤ t) (ht : t < T) :
    Set.Icc 0 T ∈ nhdsWithin t (Set.Ici 0) := by
  have h := inter_mem_nhdsWithin (Set.Ici (0 : ℝ)) (Iio_mem_nhds ht)
  refine Filter.mem_of_superset h ?_
  intro s hs
  exact ⟨hs.1, le_of_lt hs.2⟩

lemma sol_unique (hP : IsStarProjection P) (f g : ℝ → Ell2 ι) (T : ℝ)
    (hf : ContinuousOn f (Set.Icc 0 T))
    (hf' : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt f (gmod P (f t)) (Set.Ici t) t)
    (hg : ContinuousOn g (Set.Icc 0 T))
    (hg' : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt g (gmod P (g t)) (Set.Ici t) t)
    (h0 : f 0 = g 0) : Set.EqOn f g (Set.Icc 0 T) :=
  ODE_solution_unique_of_mem_Icc_right (v := fun _ => gmod P) (s := fun _ => Set.univ) (K := 64)
    (fun t _ => (gmod_lip P hP).lipschitzOnWith) hf hf' (fun _ _ => trivial) hg hg'
    (fun _ _ => trivial) h0

lemma exists_global (hP : IsStarProjection P) (ψ₀ : Ell2 ι) :
    ∃ γ : ℝ → Ell2 ι, γ 0 = ψ₀ ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt γ (gmod P (γ t)) (Set.Ici 0) t := by
  choose α hα0 hα using fun n : ℕ => exists_sol P hP ψ₀ (n : ℝ) (Nat.cast_nonneg n)
  have hcont : ∀ n : ℕ, ContinuousOn (α n) (Set.Icc 0 (n : ℝ)) :=
    fun n t ht => (hα n t ht).continuousWithinAt
  have hderiv : ∀ n : ℕ, ∀ T : ℝ, T ≤ n → ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt (α n) (gmod P (α n t)) (Set.Ici t) t := by
    intro n T hT t ht
    have ht' : t ∈ Set.Icc 0 (n : ℝ) := ⟨ht.1, by linarith [ht.2]⟩
    exact (hα n t ht').mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_lt 0 n t ht.1 (by linarith [ht.2]))
  have hcons : ∀ n m : ℕ, n ≤ m → Set.EqOn (α n) (α m) (Set.Icc 0 (n : ℝ)) := by
    intro n m hnm
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    apply sol_unique P hP (α n) (α m) n (hcont n) (hderiv n n le_rfl)
      ((hcont m).mono (Set.Icc_subset_Icc_right hnm')) (hderiv m n hnm')
    rw [hα0, hα0]
  refine ⟨fun t => α (⌈t⌉₊ + 1) t, ?_, ?_⟩
  · simp only [Nat.ceil_zero, zero_add]
    exact hα0 1
  · intro t ht
    set N := ⌈t⌉₊ + 1 with hN
    have htN : t < N := by
      rw [hN]; push_cast
      linarith [Nat.le_ceil t]
    have heq : ∀ s ∈ Set.Icc 0 (N : ℝ), α (⌈s⌉₊ + 1) s = α N s := by
      intro s hs
      rcases le_total (⌈s⌉₊ + 1) N with h | h
      · refine hcons _ _ h ⟨hs.1, ?_⟩
        push_cast
        linarith [Nat.le_ceil s]
      · exact (hcons _ _ h hs).symm
    have hd := hα N t ⟨ht, htN.le⟩
    have hmem := Icc_mem_nhdsWithin_Ici0 N t ht htN
    have hd2 := hd.mono_of_mem_nhdsWithin hmem
    refine hd2.congr_of_eventuallyEq ?_ rfl
    exact Filter.mem_of_superset hmem (fun s hs => heq s hs)

end ODE

section Smooth
variable {ι : Type*} (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι))

lemma real_smul_eq {κ : Type*} (c : ℝ) (x : Ell2 κ) : c • x = (c : ℂ) • x := by
  ext i
  rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, Complex.real_smul,
    smul_eq_mul]

lemma tensorVec_add_left' {α β : Type*} (u v : Ell2 α) (w : Ell2 β) :
    tensorVec (u + v) w = tensorVec u w + tensorVec v w := by
  ext p; simp [tensorVec, add_mul]; rfl

lemma tensorVec_add_right' {α β : Type*} (u : Ell2 α) (v w : Ell2 β) :
    tensorVec u (v + w) = tensorVec u v + tensorVec u w := by
  ext p; simp [tensorVec, mul_add]; rfl

lemma tensorVec_csmul_left {α β : Type*} (c : ℂ) (u : Ell2 α) (w : Ell2 β) :
    tensorVec (c • u) w = c • tensorVec u w := by
  ext p; simp [tensorVec, mul_assoc]

lemma tensorVec_csmul_right {α β : Type*} (c : ℂ) (u : Ell2 α) (w : Ell2 β) :
    tensorVec u (c • w) = c • tensorVec u w := by
  ext p; simp [tensorVec]; ring

lemma isBB_tensor : IsBoundedBilinearMap ℝ (fun q : Ell2 ι × Ell2 ι => tensorVec q.1 q.2) where
  add_left x₁ x₂ y := tensorVec_add_left' x₁ x₂ y
  smul_left c x y := by
    simp only
    rw [real_smul_eq, real_smul_eq, tensorVec_csmul_left]
  add_right x y₁ y₂ := tensorVec_add_right' x y₁ y₂
  smul_right c x y := by
    simp only
    rw [real_smul_eq, real_smul_eq, tensorVec_csmul_right]
  bound := ⟨1, one_pos, fun x y => by simp only; rw [norm_tensorVec, one_mul]⟩

lemma ketRight_add {α β : Type*} (x y : Ell2 β) :
    (ketRight (x + y) : Ell2 α →L[ℂ] Ell2 (α × β)) = ketRight x + ketRight y := by
  ext1 u
  simp only [ContinuousLinearMap.add_apply]
  show tensorVec u (x + y) = tensorVec u x + tensorVec u y
  rw [tensorVec_add_right']

lemma ketRight_csmul {α β : Type*} (c : ℂ) (x : Ell2 β) :
    (ketRight (c • x) : Ell2 α →L[ℂ] Ell2 (α × β)) = c • ketRight x := by
  ext1 u
  simp only [ContinuousLinearMap.smul_apply]
  show tensorVec u (c • x) = c • tensorVec u x
  rw [tensorVec_csmul_right]

lemma isBB_adj : IsBoundedBilinearMap ℝ
    (fun q : Ell2 ι × Ell2 (ι × ι) => ContinuousLinearMap.adjoint (ketRight q.1) q.2) where
  add_left x₁ x₂ y := by
    simp only
    rw [ketRight_add, map_add, ContinuousLinearMap.add_apply]
  smul_left c x y := by
    simp only
    rw [real_smul_eq, real_smul_eq, ketRight_csmul, map_smulₛₗ, Complex.conj_ofReal,
      ContinuousLinearMap.smul_apply]
  add_right x y₁ y₂ := by
    simp only
    rw [map_add]
  smul_right c x y := by
    simp only
    rw [real_smul_eq, real_smul_eq, map_smul]
  bound := ⟨1, one_pos, fun x y => by
    simp only
    rw [one_mul]
    exact norm_adj_ketRight_le x y⟩

lemma isBB_reinner {κ : Type*} : IsBoundedBilinearMap ℝ
    (fun q : Ell2 κ × Ell2 κ => RCLike.re (inner ℂ q.1 q.2)) where
  add_left x₁ x₂ y := by simp only; rw [inner_add_left, map_add]
  smul_left c x y := by
    simp only
    rw [real_smul_eq, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
      RCLike.re_to_complex, Complex.re_ofReal_mul, smul_eq_mul]
  add_right x y₁ y₂ := by simp only; rw [inner_add_right, map_add]
  smul_right c x y := by
    simp only
    rw [real_smul_eq, inner_smul_right, RCLike.re_to_complex,
      RCLike.re_to_complex, Complex.re_ofReal_mul, smul_eq_mul]
  bound := ⟨1, one_pos, fun x y => by
    simp only
    rw [one_mul]
    exact (RCLike.norm_re_le_norm (K := ℂ) _).trans (norm_inner_le_norm x y)⟩

lemma contDiff_T : ContDiff ℝ ⊤ (fun ψ : Ell2 ι => tensorVec ψ ψ) :=
  (isBB_tensor (ι := ι)).contDiff.comp (contDiff_id.prodMk contDiff_id)

lemma contDiff_PT : ContDiff ℝ ⊤ (fun ψ : Ell2 ι => P (tensorVec ψ ψ)) :=
  (P.restrictScalars ℝ).contDiff.comp (contDiff_T (ι := ι))

lemma contDiff_pAcc : ContDiff ℝ ⊤ (fun ψ : Ell2 ι => pAcc P ψ) := by
  have h := (isBB_reinner (κ := ι × ι)).contDiff (n := ⊤).comp
    ((contDiff_T (ι := ι)).prodMk (contDiff_PT P))
  exact h

lemma contDiff_A : ContDiff ℝ ⊤
    (fun ψ : Ell2 ι => ContinuousLinearMap.adjoint (ketRight ψ) (P (tensorVec ψ ψ))) := by
  have h := ((isBB_adj (ι := ι)).contDiff (n := ⊤)).comp (contDiff_id.prodMk (contDiff_PT P))
  have e : ((fun q : Ell2 ι × Ell2 (ι × ι) => ContinuousLinearMap.adjoint (ketRight q.1) q.2) ∘
      fun ψ => (id ψ, P (tensorVec ψ ψ))) =
      (fun ψ : Ell2 ι => ContinuousLinearMap.adjoint (ketRight ψ) (P (tensorVec ψ ψ))) := by
    funext ψ; rfl
  rw [e] at h
  exact h

lemma contDiff_grad : ContDiff ℝ ⊤ (gradField P) := by
  have h1 := (contDiff_A P).const_smul (4 : ℂ)
  have h2 : ContDiff ℝ ⊤ (fun ψ : Ell2 ι => ((4 * pAcc P ψ : ℝ) : ℂ) • ψ) := by
    have : (fun ψ : Ell2 ι => ((4 * pAcc P ψ : ℝ) : ℂ) • ψ) =
        (fun ψ : Ell2 ι => (4 * pAcc P ψ) • ψ) := by
      funext ψ; rw [real_smul_eq]
    rw [this]
    exact ((contDiff_const.mul (contDiff_pAcc P))).smul contDiff_id
  have := h1.sub h2
  exact this

lemma smooth_of_ode (f : Ell2 ι → Ell2 ι) (hf : ContDiff ℝ ⊤ f) (γ : ℝ → Ell2 ι)
    (hγ : ∀ t, 0 ≤ t → HasDerivWithinAt γ (f (γ t)) (Set.Ici 0) t) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ (Set.Ici 0) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr (fun t ht => (hγ t ht).continuousWithinAt)
  | succ n ih =>
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), derivWithin γ (Set.Ici 0) t = f (γ t) :=
      fun t ht => (hγ t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
    have h1 : ContDiffOn ℝ n (fun t => f (γ t)) (Set.Ici 0) := (hf.of_le le_top).comp_contDiffOn ih
    have h2 : ContDiffOn ℝ n (derivWithin γ (Set.Ici 0)) (Set.Ici 0) := h1.congr hderiv
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl]
    rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)]
    exact ⟨fun t ht => (hγ t ht).differentiableWithinAt, fun h => by simp at h, h2⟩

end Smooth


section Chain
variable {ι : Type*} (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι))

lemma inner_eq' {α : Type*} (f g : Ell2 α) : inner ℂ f g = ∑' a, conj (f a) * g a := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun a => ?_
  exact RCLike.inner_apply' _ _

lemma inner_reindexVec {α β : Type*} (e : α ≃ β) (f g : Ell2 β) :
    inner ℂ (reindexVec e f) (reindexVec e g) = inner ℂ f g := by
  rw [inner_eq', inner_eq']
  exact e.tsum_eq (fun b => conj (f b) * g b)

lemma swapVec_tensor (a b : Ell2 ι) : swapVec (tensorVec a b) = tensorVec b a := by
  ext p
  show a p.2 * b p.1 = b p.1 * a p.2
  ring

lemma inner_swap_sym (hP : IsSwapSymProj P) (a b : Ell2 ι) :
    inner ℂ (tensorVec a b) (P (tensorVec a a)) = inner ℂ (tensorVec b a) (P (tensorVec a a)) := by
  have h1 : tensorVec a b = swapVec (tensorVec b a) := (swapVec_tensor b a).symm
  have h2 : P (tensorVec a a) = swapVec (P (tensorVec a a)) := by
    conv_lhs => rw [← swapVec_tensor a a]
    exact hP.2 _
  rw [h1]
  conv_lhs => rw [h2]
  exact inner_reindexVec _ _ _

lemma hasDeriv_pAcc (hP : IsSwapSymProj P) (γ : ℝ → Ell2 ι) (s : Set ℝ) (t : ℝ) (g : Ell2 ι)
    (hγ : HasDerivWithinAt γ g s t) :
    HasDerivWithinAt (fun x => pAcc P (γ x))
      (4 * RCLike.re (inner ℂ g (ContinuousLinearMap.adjoint (ketRight (γ t))
        (P (tensorVec (γ t) (γ t)))))) s t := by
  have hB := (isBB_tensor (ι := ι)).hasFDerivAt (γ t, γ t)
  have hF := hB.comp_hasDerivWithinAt t (hγ.prodMk hγ)
  rw [IsBoundedBilinearMap.deriv_apply] at hF
  set F : ℝ → Ell2 (ι × ι) := fun x => tensorVec (γ x) (γ x) with hFdef
  have hF' : HasDerivWithinAt F (tensorVec (γ t) g + tensorVec g (γ t)) s t := hF
  have hPF : HasDerivWithinAt (fun x => P (F x)) (P (tensorVec (γ t) g + tensorVec g (γ t))) s t :=
    (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hF'
  have hR := (isBB_reinner (κ := ι × ι)).hasFDerivAt (F t, P (F t))
  have hG := hR.comp_hasDerivWithinAt t (hF'.prodMk hPF)
  rw [IsBoundedBilinearMap.deriv_apply] at hG
  have e1 : (fun x => pAcc P (γ x)) =
      ((fun q : Ell2 (ι × ι) × Ell2 (ι × ι) => RCLike.re (inner ℂ q.1 q.2)) ∘
        fun x => (F x, P (F x))) := by
    funext x; rfl
  rw [e1]
  convert hG using 1
  all_goals try rfl
  set Φ := tensorVec (γ t) (γ t) with hΦ
  set D := tensorVec (γ t) g + tensorVec g (γ t) with hD
  have hsa := hP.1.isSelfAdjoint
  have e2 : RCLike.re (inner ℂ Φ (P D)) = RCLike.re (inner ℂ D (P Φ)) := by
    rw [inner_selfAdj P hsa, inner_re_symm]
  have e3 : inner ℂ D (P Φ) = 2 * inner ℂ (tensorVec g (γ t)) (P Φ) := by
    rw [hD, inner_add_left, hΦ, inner_swap_sym P hP (γ t) g]; ring
  have e4 : inner ℂ (tensorVec g (γ t)) (P Φ) =
      inner ℂ g (ContinuousLinearMap.adjoint (ketRight (γ t)) (P Φ)) := by
    rw [ContinuousLinearMap.adjoint_inner_right]; rfl
  show 4 * RCLike.re (inner ℂ g (ContinuousLinearMap.adjoint (ketRight (γ t)) (P Φ))) =
    RCLike.re (inner ℂ Φ (P D)) + RCLike.re (inner ℂ D (P Φ))
  rw [e2, e3, e4, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  ring

lemma re_inner_A (x : Ell2 ι) :
    RCLike.re (inner ℂ x (ContinuousLinearMap.adjoint (ketRight x) (P (tensorVec x x)))) =
      pAcc P x := by
  rw [ContinuousLinearMap.adjoint_inner_right]; rfl

lemma four_re_inner_A (hP : IsStarProjection P) (x : Ell2 ι) (hx : ‖x‖ = 1) :
    4 * RCLike.re (inner ℂ (gradField P x)
      (ContinuousLinearMap.adjoint (ketRight x) (P (tensorVec x x)))) = ‖gradField P x‖ ^ 2 := by
  set A := ContinuousLinearMap.adjoint (ketRight x) (P (tensorVec x x)) with hAdef
  set g := gradField P x with hg
  have hA : (4 : ℂ) • A = g + ((4 * pAcc P x : ℝ) : ℂ) • x := by rw [hg, gradField_eq]; abel
  have h1 : 4 * RCLike.re (inner ℂ g A) = RCLike.re (inner ℂ g ((4 : ℂ) • A)) := by
    rw [inner_smul_right, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, RCLike.re_to_complex,
      RCLike.re_to_complex, Complex.re_ofReal_mul]
  rw [h1, hA, inner_add_right, inner_smul_right, map_add, inner_self_eq_norm_sq (𝕜 := ℂ)]
  have h2 : RCLike.re (inner ℂ g x) = 0 := by
    rw [inner_re_symm, hg, re_inner_grad P hP, hx]; ring
  have h3 : RCLike.re (((4 * pAcc P x : ℝ) : ℂ) * inner ℂ g x) = 0 := by
    rw [RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex, h2, mul_zero]
  rw [h3, add_zero]

lemma norm_grad_sq_le (hP : IsStarProjection P) (x : Ell2 ι) (hx : ‖x‖ = 1) :
    ‖gradField P x‖ ^ 2 ≤ 16 * (pAcc P x - pAcc P x ^ 2) := by
  set A := ContinuousLinearMap.adjoint (ketRight x) (P (tensorVec x x)) with hAdef
  rw [gradField_eq, norm_sub_sq (𝕜 := ℂ)]
  have hA : ‖A‖ ^ 2 ≤ pAcc P x := by
    have h1 := norm_adj_ketRight_le x (P (tensorVec x x))
    rw [hx, one_mul] at h1
    rw [pAcc_eq P hP]
    have := norm_nonneg A
    nlinarith
  have hre : RCLike.re (inner ℂ ((4 : ℂ) • A) (((4 * pAcc P x : ℝ) : ℂ) • x)) =
      16 * pAcc P x * pAcc P x := by
    rw [inner_smul_left, inner_smul_right]
    have h3 := re_inner_A P x
    rw [← hAdef] at h3
    have e : (starRingEnd ℂ) (4 : ℂ) * (((4 * pAcc P x : ℝ) : ℂ) * inner ℂ A x) =
        (((16 * pAcc P x) : ℝ) : ℂ) * inner ℂ A x := by
      rw [map_ofNat]; push_cast; ring
    rw [e, RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex, inner_re_symm,
      h3]
  rw [hre, norm_smul, norm_smul, hx, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by have := pAcc_nonneg P hP x; positivity)]
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4]
  nlinarith

end Chain

section PhiFun

/-- The Lyapunov profile `Φ(q) = ½ arcsin √(C (1 - q))`, `C = 1/(1 - c)`. -/
noncomputable def Phi (c q : ℝ) : ℝ := 1 / 2 * Real.arcsin (Real.sqrt (1 / (1 - c) * (1 - q)))

lemma hasDerivAt_Phi (c : ℝ) (hc1 : c < 1) (q : ℝ) (hq0 : c < q) (hq1 : q < 1) :
    HasDerivAt (Phi c) (-1 / (4 * Real.sqrt ((1 - q) * (q - c)))) q := by
  set C := 1 / (1 - c) with hC
  have hC0 : 0 < C := by rw [hC]; apply div_pos one_pos; linarith
  have hf : HasDerivAt (fun q => C * (1 - q)) (-C) q := by
    have := ((hasDerivAt_id q).const_sub 1).const_mul C
    simpa using this
  have hfq : 0 < C * (1 - q) := mul_pos hC0 (by linarith)
  have hs := hf.sqrt hfq.ne'
  set y := Real.sqrt (C * (1 - q)) with hy
  have hy0 : 0 < y := Real.sqrt_pos.mpr hfq
  have hy2 : y ^ 2 = C * (1 - q) := Real.sq_sqrt hfq.le
  have h1c : 1 - c ≠ 0 := by intro h; linarith
  have h1y : 1 - y ^ 2 = C * (q - c) := by
    rw [hy2, hC]; field_simp; ring
  have hy1 : y < 1 := by
    have : y ^ 2 < 1 := by
      rw [hy2, hC, div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]; linarith
    nlinarith
  have ha := (Real.hasDerivAt_arcsin (x := y) (by linarith) hy1.ne).comp q hs
  have hfin := ha.const_mul (1 / 2 : ℝ)
  have hfin' : HasDerivAt (Phi c) (1 / 2 * (1 / Real.sqrt (1 - y ^ 2) * (-C / (2 * y)))) q := hfin
  refine hfin'.congr_deriv ?_
  rw [h1y]
  have e1 : Real.sqrt (C * (q - c)) * y = C * Real.sqrt ((1 - q) * (q - c)) := by
    rw [hy, ← Real.sqrt_mul (by positivity), show C * (q - c) * (C * (1 - q)) =
      C ^ 2 * ((1 - q) * (q - c)) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hC0.le]
  have hsq : 0 < Real.sqrt ((1 - q) * (q - c)) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hsq2 : 0 < Real.sqrt (C * (q - c)) := Real.sqrt_pos.mpr (mul_pos hC0 (by linarith))
  have hy0' : y ≠ 0 := hy0.ne'
  have hsq2' : Real.sqrt (C * (q - c)) ≠ 0 := hsq2.ne'
  have hsq' : Real.sqrt ((1 - q) * (q - c)) ≠ 0 := hsq.ne'
  have hC' : C ≠ 0 := hC0.ne'
  have key : 1 / 2 * (1 / Real.sqrt (C * (q - c)) * (-C / (2 * y))) =
      -C / (4 * (Real.sqrt (C * (q - c)) * y)) := by
    field_simp; ring
  rw [key, e1]
  field_simp

lemma Phi_nonneg (c q : ℝ) : 0 ≤ Phi c q := by
  unfold Phi
  have := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg (1 / (1 - c) * (1 - q)))
  positivity

lemma Phi_le (c q : ℝ) : Phi c q ≤ Real.pi / 4 := by
  unfold Phi
  have := Real.arcsin_le_pi_div_two (Real.sqrt (1 / (1 - c) * (1 - q)))
  linarith

lemma Phi_one (c : ℝ) : Phi c 1 = 0 := by
  unfold Phi; simp

lemma continuous_Phi (c : ℝ) : Continuous (Phi c) := by
  unfold Phi
  exact continuous_const.mul (Real.continuous_arcsin.comp
    (Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub continuous_id))))

end PhiFun

section Flow1
variable {ι : Type*} (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι))

lemma hasDeriv_re_inner (ψ : Ell2 ι) (γ : ℝ → Ell2 ι) (v : Ell2 ι) (s : Set ℝ) (t : ℝ)
    (h : HasDerivWithinAt γ v s t) :
    HasDerivWithinAt (fun x => RCLike.re (inner ℂ ψ (γ x))) (RCLike.re (inner ℂ ψ v)) s t := by
  have h1 := (hasDerivWithinAt_const t s ψ).inner ℂ h
  have := (RCLike.reCLM (K := ℂ)).hasFDerivAt.comp_hasDerivWithinAt t h1
  convert this using 1
  all_goals first
    | rfl
    | (funext x; rw [Function.comp_apply, RCLike.reCLM_apply])
    | (rw [RCLike.reCLM_apply, inner_zero_left, add_zero])

lemma tensorVec_neg (x : Ell2 ι) : tensorVec (-x) (-x) = tensorVec x x := by
  ext p; simp [tensorVec]

lemma pAcc_neg (x : Ell2 ι) : pAcc P (-x) = pAcc P x := by
  unfold pAcc; rw [tensorVec_neg]

lemma flow_hasDeriv_p (hP : IsSwapSymProj P) (γ : ℝ → Ell2 ι)
    (hγd : ∀ t, 0 ≤ t → HasDerivWithinAt γ (gradField P (γ t)) (Set.Ici 0) t)
    (hγn : ∀ t, 0 ≤ t → ‖γ t‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => pAcc P (γ s)) (‖gradField P (γ t)‖ ^ 2) (Set.Ici 0) t := by
  have h := hasDeriv_pAcc P hP γ (Set.Ici 0) t _ (hγd t ht)
  rwa [four_re_inner_A P hP.1 (γ t) (hγn t ht)] at h

lemma flow_main (hP : IsSwapSymProj P) (γ : ℝ → Ell2 ι)
    (hγd : ∀ t, 0 ≤ t → HasDerivWithinAt γ (gradField P (γ t)) (Set.Ici 0) t)
    (hγn : ∀ t, 0 ≤ t → ‖γ t‖ = 1)
    (L : ThreeCopyLift P) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 2 / 3)
    (hspec : spectrum ℂ (Sop L) ⊆ gapSet α)
    (hp0 : 3 / 2 * α < pAcc P (γ 0)) (hp1 : pAcc P (γ 0) < 1) :
    ∃ ϕ ∈ goodSet P, Real.cos (Phi (3 / 2 * α) (pAcc P (γ 0))) ≤ RCLike.re (inner ℂ (γ 0) ϕ) := by
  set c := 3 / 2 * α with hc
  have hc1 : c < 1 := by rw [hc]; linarith
  set p : ℝ → ℝ := fun s => pAcc P (γ s) with hpdef
  set g : ℝ → Ell2 ι := fun s => gradField P (γ s) with hgdef
  have hpd : ∀ t, 0 ≤ t → HasDerivWithinAt p (‖g t‖ ^ 2) (Set.Ici 0) t :=
    fun t ht => flow_hasDeriv_p P hP γ hγd hγn t ht
  have hpcont : ContinuousOn p (Set.Ici 0) := fun t ht => (hpd t ht).continuousWithinAt
  have hlow : ∀ t, 0 ≤ t → 16 * (p t - c) * (1 - p t) ≤ ‖g t‖ ^ 2 :=
    fun t ht => lemma_3_3 P hP L α hα0 (by linarith) hspec (γ t) (hγn t ht)
  have hup : ∀ t, 0 ≤ t → ‖g t‖ ^ 2 ≤ 16 * (p t - p t ^ 2) :=
    fun t ht => norm_grad_sq_le P hP.1 (γ t) (hγn t ht)
  have hp_le1 : ∀ t, 0 ≤ t → p t ≤ 1 := fun t ht => pAcc_le_one P hP.1 (γ t) (hγn t ht).le
  have hp_nn : ∀ t, 0 ≤ p t := fun t => pAcc_nonneg P hP.1 (γ t)
  have hint : ∀ {f f' : ℝ → ℝ}, (∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Set.Ici 0) t) →
      ∀ t ∈ interior (Set.Ici (0 : ℝ)), HasDerivWithinAt f (f' t) (interior (Set.Ici 0)) t := by
    intro f f' hf t ht
    rw [interior_Ici] at ht ⊢
    exact (hf t (le_of_lt ht)).mono Set.Ioi_subset_Ici_self
  have hmono : MonotoneOn p (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hpcont (hint hpd) (fun t _ => sq_nonneg _)
  have hge : ∀ t, 0 ≤ t → p 0 ≤ p t :=
    fun t ht => hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  -- `p < 1` along the flow
  have hlt1 : ∀ t, 0 ≤ t → p t < 1 := by
    set u : ℝ → ℝ := fun s => (1 - p s) * Real.exp (16 * s) with hu
    have hud : ∀ t, 0 ≤ t → HasDerivWithinAt u
        ((-(‖g t‖ ^ 2)) * Real.exp (16 * t) + (1 - p t) * (Real.exp (16 * t) * 16))
        (Set.Ici 0) t := by
      intro t ht
      have h1 := (hpd t ht).const_sub 1
      have h2 : HasDerivWithinAt (fun s => Real.exp (16 * s)) (Real.exp (16 * t) * 16)
          (Set.Ici 0) t := by
        have := ((hasDerivAt_id t).const_mul 16).exp
        simp only [id, mul_one] at this
        exact this.hasDerivWithinAt
      exact h1.mul h2
    have humono : MonotoneOn u (Set.Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun t ht => (hud t ht).continuousWithinAt) (hint hud)
      intro t ht
      rw [interior_Ici] at ht
      have h1 := hup t (le_of_lt ht)
      have h2 := hp_le1 t (le_of_lt ht)
      have h3 := hp_nn t
      have he := Real.exp_pos (16 * t)
      have : 0 ≤ -(‖g t‖ ^ 2) + 16 * (1 - p t) := by nlinarith
      nlinarith
    intro t ht
    have h := humono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [hu, mul_zero, Real.exp_zero, mul_one] at h
    have he := Real.exp_pos (16 * t)
    by_contra hcon
    push_neg at hcon
    have : (1 - p t) * Real.exp (16 * t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) he.le
    linarith
  have hgtc : ∀ t, 0 ≤ t → c < p t := fun t ht => lt_of_lt_of_le hp0 (hge t ht)
  have hstrict : StrictMonoOn p (Set.Ici 0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hpcont (hint hpd)
    intro t ht
    rw [interior_Ici] at ht
    have h1 := hlow t (le_of_lt ht)
    have h2 := hgtc t (le_of_lt ht)
    have h3 := hlt1 t (le_of_lt ht)
    have : 0 < 16 * (p t - c) * (1 - p t) := by
      apply mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
    linarith
  -- exponential convergence `p_t → 1`
  set k := 16 * (p 0 - c) with hk
  have hk0 : 0 < k := by rw [hk]; linarith
  have hrate : ∀ t, 0 ≤ t → 1 - p t ≤ (1 - p 0) * Real.exp (-(k * t)) := by
    set v : ℝ → ℝ := fun s => (1 - p s) * Real.exp (k * s) with hv
    have hvd : ∀ t, 0 ≤ t → HasDerivWithinAt v
        ((-(‖g t‖ ^ 2)) * Real.exp (k * t) + (1 - p t) * (Real.exp (k * t) * k))
        (Set.Ici 0) t := by
      intro t ht
      have h1 := (hpd t ht).const_sub 1
      have h2 : HasDerivWithinAt (fun s => Real.exp (k * s)) (Real.exp (k * t) * k)
          (Set.Ici 0) t := by
        have := ((hasDerivAt_id t).const_mul k).exp
        simp only [id, mul_one] at this
        exact this.hasDerivWithinAt
      exact h1.mul h2
    have hvanti : AntitoneOn v (Set.Ici 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun t ht => (hvd t ht).continuousWithinAt) (hint hvd)
      intro t ht
      rw [interior_Ici] at ht
      have h1 := hlow t (le_of_lt ht)
      have h2 := hge t (le_of_lt ht)
      have h3 := hlt1 t (le_of_lt ht)
      have he := Real.exp_pos (k * t)
      have h4 : k * (1 - p t) ≤ 16 * (p t - c) * (1 - p t) := by
        rw [hk]
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith
      have : -(‖g t‖ ^ 2) + k * (1 - p t) ≤ 0 := by linarith
      nlinarith
    intro t ht
    have h := hvanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [hv, mul_zero, Real.exp_zero, mul_one] at h
    have he : Real.exp (k * t) * Real.exp (-(k * t)) = 1 := by
      rw [← Real.exp_add]; simp
    have he2 := Real.exp_pos (-(k * t))
    calc 1 - p t = ((1 - p t) * Real.exp (k * t)) * Real.exp (-(k * t)) := by
          rw [mul_assoc, he, mul_one]
      _ ≤ (1 - p 0) * Real.exp (-(k * t)) := mul_le_mul_of_nonneg_right h he2.le
  have hlim : Filter.Tendsto p Filter.atTop (nhds 1) := by
    have hexp : Filter.Tendsto (fun t => (1 - p 0) * Real.exp (-(k * t))) Filter.atTop
        (nhds 0) := by
      have h1 : Filter.Tendsto (fun t => k * t) Filter.atTop Filter.atTop :=
        Filter.tendsto_id.const_mul_atTop hk0
      have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
      have h3 := h2.const_mul (1 - p 0)
      simpa using h3
    have hlow' : Filter.Tendsto (fun t => 1 - (1 - p 0) * Real.exp (-(k * t))) Filter.atTop
        (nhds 1) := by
      have := hexp.const_sub 1
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow' tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 0] with t ht
      linarith [hrate t ht]
    · filter_upwards [Filter.eventually_ge_atTop 0] with t ht
      exact hp_le1 t ht
  -- the Lyapunov profile along the flow
  set Φp : ℝ → ℝ := fun s => Phi c (p s) with hΦp
  set D : ℝ → ℝ := fun t => -((-1 / (4 * Real.sqrt ((1 - p t) * (p t - c)))) * ‖g t‖ ^ 2)
    with hD
  have hΦd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => Φp 0 - Φp s) (D t) (Set.Ici 0) t := by
    intro t ht
    have h := (hasDerivAt_Phi c hc1 (p t) (hgtc t ht) (hlt1 t ht)).comp_hasDerivWithinAt t
      (hpd t ht)
    exact h.const_sub (Φp 0)
  have hLy : ∀ t, 0 ≤ t → ‖g t‖ ≤ D t := by
    intro t ht
    have hX : 0 < (1 - p t) * (p t - c) := mul_pos (by linarith [hlt1 t ht]) (by linarith [hgtc t ht])
    set X := (1 - p t) * (p t - c) with hXdef
    have hsX : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
    have hsq : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX.le
    have h16 : 16 * X ≤ ‖g t‖ ^ 2 := by
      have := hlow t ht
      rw [hXdef]; linarith
    have hg4 : 4 * Real.sqrt X ≤ ‖g t‖ := by
      have h1 : (4 * Real.sqrt X) ^ 2 ≤ ‖g t‖ ^ 2 := by rw [mul_pow, hsq]; linarith
      by_contra hcon
      push_neg at hcon
      have h2 := norm_nonneg (g t)
      have : ‖g t‖ ^ 2 < (4 * Real.sqrt X) ^ 2 := by nlinarith
      linarith
    have hD' : D t = ‖g t‖ ^ 2 / (4 * Real.sqrt X) := by
      rw [hD]; ring
    rw [hD', le_div_iff₀ (by positivity)]
    have := norm_nonneg (g t)
    nlinarith
  have hΦcont : ContinuousOn (fun s => Φp 0 - Φp s) (Set.Ici 0) :=
    fun t ht => (hΦd t ht).continuousWithinAt
  -- chord bound
  have hγcont : ContinuousOn γ (Set.Ici 0) := fun t ht => (hγd t ht).continuousWithinAt
  have hchord : ∀ t0 t1, 0 ≤ t0 → t0 ≤ t1 → ‖γ t1 - γ t0‖ ≤ Φp t0 - Φp t1 := by
    intro t0 t1 h0 h01
    have hsub : Set.Icc t0 t1 ⊆ Set.Ici 0 := fun x hx => le_trans h0 hx.1
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := t0) (b := t1)
      (f := fun s => γ s - γ t0) (f' := g) (B := fun s => Φp t0 - Φp s) (B' := D)
      ((hγcont.mono hsub).sub continuousOn_const)
      (fun x hx => ((hγd x (le_trans h0 hx.1)).sub_const (γ t0)).mono
        (Set.Ici_subset_Ici.mpr (le_trans h0 hx.1)))
      (by simp)
      (fun x hx => by
        have h2 : ContinuousOn (fun s => Φp t0 - Φp s) (Set.Ici 0) :=
          continuousOn_const.sub ((continuous_Phi c).comp_continuousOn hpcont)
        exact (h2 x (hsub hx)).mono hsub)
      (fun x hx => by
        have h1 := hΦd x (le_trans h0 hx.1)
        have e : (fun s => Φp t0 - Φp s) = (fun s => (Φp 0 - Φp s) + (Φp t0 - Φp 0)) := by
          funext s; ring
        rw [e]
        exact (h1.add_const _).mono (Set.Ici_subset_Ici.mpr (le_trans h0 hx.1)))
      (fun x hx => hLy x (le_trans h0 hx.1))
    exact this ⟨h01, le_rfl⟩
  -- the limit point
  have hΦlim : Filter.Tendsto Φp Filter.atTop (nhds 0) := by
    rw [← Phi_one c]
    exact ((continuous_Phi c).tendsto 1).comp hlim
  have hcauchy : CauchySeq (fun n : ℕ => γ n) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
      (hΦlim.eventually (gt_mem_nhds hε))
    refine ⟨⌈max T 0⌉₊, fun n hn => ?_⟩
    have hN0 : (0 : ℝ) ≤ (⌈max T 0⌉₊ : ℝ) := Nat.cast_nonneg _
    have hNT : T ≤ (⌈max T 0⌉₊ : ℝ) := (le_max_left T 0).trans (Nat.le_ceil _)
    have hnN : (⌈max T 0⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [dist_eq_norm]
    calc ‖γ n - γ ⌈max T 0⌉₊‖ ≤ Φp ⌈max T 0⌉₊ - Φp n := hchord _ _ hN0 hnN
      _ ≤ Φp ⌈max T 0⌉₊ := by linarith [Phi_nonneg c (p n)]
      _ < ε := hT _ hNT
  obtain ⟨ψinf, hψinf⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hninf : ‖ψinf‖ = 1 := by
    have h1 := (continuous_norm.tendsto ψinf).comp hψinf
    have h2 : Filter.Tendsto (fun n : ℕ => ‖γ n‖) Filter.atTop (nhds 1) := by
      have : (fun n : ℕ => ‖γ n‖) = fun _ => (1 : ℝ) := by
        funext n; exact hγn n (Nat.cast_nonneg n)
      rw [this]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hpinf : pAcc P ψinf = 1 := by
    have h1 := ((contDiff_pAcc P).continuous.tendsto ψinf).comp hψinf
    have h2 := hlim.comp tendsto_natCast_atTop_atTop
    exact tendsto_nhds_unique h1 h2
  refine ⟨ψinf, ⟨hninf, hpinf⟩, ?_⟩
  -- the angle bound along the flow
  have hangle : ∀ t, 0 ≤ t → Real.cos (Φp 0) ≤ RCLike.re (inner ℂ (γ 0) (γ t)) := by
    set ψ := γ 0 with hψdef
    have hψn : ‖ψ‖ = 1 := hγn 0 le_rfl
    set cf : ℝ → ℝ := fun s => RCLike.re (inner ℂ ψ (γ s)) with hcf
    have hcf_abs : ∀ s, 0 ≤ s → |cf s| ≤ 1 := by
      intro s hs
      calc |cf s| ≤ ‖inner ℂ ψ (γ s)‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖ψ‖ * ‖γ s‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [hψn, hγn s hs, one_mul]
    have hpeq : ∀ s, 0 < s → pAcc P (γ s) ≠ pAcc P ψ := by
      intro s hs h
      have := hstrict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs
      simp only [hpdef] at this
      rw [h] at this
      exact lt_irrefl _ this
    have hcf_ne1 : ∀ s, 0 < s → cf s ≠ 1 := by
      intro s hs h
      have hsq : ‖ψ - γ s‖ ^ 2 = 0 := by
        rw [norm_sub_sq (𝕜 := ℂ), hψn, hγn s hs.le]
        have : RCLike.re (inner ℂ ψ (γ s)) = 1 := h
        rw [this]; ring
      have h0 : ψ - γ s = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq)
      have h1 : γ s = ψ := (sub_eq_zero.mp h0).symm
      exact hpeq s hs (by rw [h1])
    have hcf_neg1 : ∀ s, 0 < s → cf s ≠ -1 := by
      intro s hs h
      have hsq : ‖ψ + γ s‖ ^ 2 = 0 := by
        rw [norm_add_sq (𝕜 := ℂ), hψn, hγn s hs.le]
        have : RCLike.re (inner ℂ ψ (γ s)) = -1 := h
        rw [this]; ring
      have h0 : ψ + γ s = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hsq)
      have h1 : γ s = -ψ := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
      exact hpeq s hs (by rw [h1, pAcc_neg])
    have hcfd : ∀ s, 0 ≤ s → HasDerivWithinAt cf (RCLike.re (inner ℂ ψ (g s))) (Set.Ici 0) s :=
      fun s hs => hasDeriv_re_inner ψ γ _ _ _ (hγd s hs)
    set θ : ℝ → ℝ := fun s => Real.arccos (cf s) with hθ
    set θ' : ℝ → ℝ := fun s => (-1 / Real.sqrt (1 - cf s ^ 2)) * RCLike.re (inner ℂ ψ (g s))
      with hθ'
    have hθd : ∀ s, 0 < s → HasDerivWithinAt θ (θ' s) (Set.Ioi 0) s := by
      intro s hs
      have := (Real.hasDerivAt_arccos (hcf_neg1 s hs) (hcf_ne1 s hs)).comp_hasDerivWithinAt s
        ((hcfd s hs.le).mono Set.Ioi_subset_Ici_self)
      refine this.congr_deriv ?_
      show _ = (-1 / Real.sqrt (1 - cf s ^ 2)) * RCLike.re (inner ℂ ψ (g s))
      ring
    have hθbound : ∀ s, 0 < s → θ' s ≤ ‖g s‖ := by
      intro s hs
      have habs := hcf_abs s hs.le
      have hc2 : cf s ^ 2 < 1 := by
        have h1 := hcf_ne1 s hs
        have h2 := hcf_neg1 s hs
        have h3 : |cf s| < 1 := by
          rcases lt_or_eq_of_le habs with h | h
          · exact h
          · exfalso
            rcases abs_eq (zero_le_one) |>.mp h with h' | h'
            · exact h1 h'
            · exact h2 h'
        have := abs_lt.mp h3
        nlinarith
      set r := Real.sqrt (1 - cf s ^ 2) with hr
      have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
      have hrg : RCLike.re (inner ℂ (γ s) (g s)) = 0 := by
        rw [hgdef]; simp only
        rw [re_inner_grad P hP.1, hγn s hs.le]; ring
      have hsplit : RCLike.re (inner ℂ ψ (g s)) =
          RCLike.re (inner ℂ (ψ - ((cf s : ℝ) : ℂ) • γ s) (g s)) := by
        rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, map_sub]
        have hrg' : (inner ℂ (γ s) (g s)).re = 0 := by rw [← RCLike.re_to_complex]; exact hrg
        simp only [RCLike.re_to_complex, Complex.re_ofReal_mul, hrg']
        ring
      have hnorm : ‖ψ - ((cf s : ℝ) : ℂ) • γ s‖ = r := by
        have h1 : ‖ψ - ((cf s : ℝ) : ℂ) • γ s‖ ^ 2 = 1 - cf s ^ 2 := by
          rw [norm_sub_sq (𝕜 := ℂ), hψn, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            hγn s hs.le, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul,
            ← RCLike.re_to_complex]
          have : RCLike.re (inner ℂ ψ (γ s)) = cf s := rfl
          rw [this, mul_one, sq_abs]
          ring
        rw [hr, ← h1, Real.sqrt_sq (norm_nonneg _)]
      have hCS : -RCLike.re (inner ℂ ψ (g s)) ≤ r * ‖g s‖ := by
        rw [hsplit, ← hnorm]
        have h1 := RCLike.abs_re_le_norm (inner ℂ (ψ - ((cf s : ℝ) : ℂ) • γ s) (g s))
        have h2 := norm_inner_le_norm (𝕜 := ℂ) (ψ - ((cf s : ℝ) : ℂ) • γ s) (g s)
        have h3 := neg_abs_le (RCLike.re (inner ℂ (ψ - ((cf s : ℝ) : ℂ) • γ s) (g s)))
        linarith
      show (-1 / r) * RCLike.re (inner ℂ ψ (g s)) ≤ ‖g s‖
      rw [show (-1 / r) * RCLike.re (inner ℂ ψ (g s)) = (-RCLike.re (inner ℂ ψ (g s))) / r by ring,
        div_le_iff₀ hr0]
      linarith
    have hcf_cont : ContinuousOn cf (Set.Ici 0) := fun s hs => (hcfd s hs).continuousWithinAt
    have hmonoh : MonotoneOn (fun s => (Φp 0 - Φp s) - θ s) (Set.Ici 0) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun s => D s - θ' s)
      · exact hΦcont.sub (Real.continuous_arccos.comp_continuousOn hcf_cont)
      · intro s hs
        rw [interior_Ici] at hs ⊢
        exact ((hΦd s hs.le).mono Set.Ioi_subset_Ici_self).sub (hθd s hs)
      · intro s hs
        rw [interior_Ici] at hs
        have h1 := hLy s hs.le
        have h2 := hθbound s hs
        linarith
    intro t ht
    have h1 := hmonoh (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    have hθ0 : θ 0 = 0 := by
      show Real.arccos (RCLike.re (inner ℂ ψ (γ 0))) = 0
      rw [← hψdef, inner_self_eq_norm_sq, hψn, one_pow, Real.arccos_one]
    simp only [sub_self, hθ0, sub_zero] at h1
    have hθt : θ t ≤ Φp 0 := by linarith [Phi_nonneg c (p t)]
    have hcos : Real.cos (Φp 0) ≤ Real.cos (θ t) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
        (by linarith [Phi_le c (p 0), Real.pi_gt_three]) hθt
    have habs := abs_le.mp (hcf_abs t ht)
    rw [hθ] at hcos
    simp only at hcos
    rw [Real.cos_arccos habs.1 habs.2] at hcos
    exact hcos
  have hcont_re : Continuous (fun x : Ell2 ι => RCLike.re (inner ℂ (γ 0) x)) :=
    RCLike.continuous_re.comp (continuous_const.inner continuous_id)
  exact ge_of_tendsto ((hcont_re.tendsto ψinf).comp hψinf)
    (Filter.Eventually.of_forall (fun n => hangle n (Nat.cast_nonneg n)))

end Flow1

lemma cos_sq_Phi_ge (c q : ℝ) (hc1 : c < 1) (hq : c ≤ q) (hq1 : q ≤ 1) :
    1 - 1 / (1 - c) * (1 - q) ≤ Real.cos (Phi c q) ^ 2 := by
  set y := 1 / (1 - c) * (1 - q) with hy
  have hy0 : 0 ≤ y := mul_nonneg (div_nonneg zero_le_one (by linarith)) (by linarith)
  have hy1 : y ≤ 1 := by
    rw [hy, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
  set x := Real.sqrt y with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = y := Real.sq_sqrt hy0
  have hx1 : x ≤ 1 := Real.sqrt_le_one.mpr hy1
  have e : Phi c q = Real.arcsin x / 2 := by unfold Phi; ring
  rw [e, Real.cos_sq, show 2 * (Real.arcsin x / 2) = Real.arcsin x by ring, Real.cos_arcsin, hx2]
  set z := Real.sqrt (1 - y) with hz
  have hz2 : z ^ 2 = 1 - y := Real.sq_sqrt (by linarith)
  have hz1 : z ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have : 1 - y ≤ z := by nlinarith
  linarith

end T34

/-- **Theorem 3.4 (Robust property testing from spectral gap)** (arXiv:2610.06794v2,
Theorem 3.4, p. 7). Let `P` be an orthogonal projection on `H ⊗ H` (`H = ℓ²(ι)`, any Hilbert space)
that commutes with the swap, with `G = {ψ : p(ψ) = 1} ≠ ∅` (standing assumption, p. 5), and
`S = (P₁₂ + P₁₃ + P₂₃)/3`. Suppose `spec(S) ⊆ [0, α] ∪ {1}` for some `α ∈ [0, 2/3)` and set
`C_α = 1/(1 − 3α/2)`. Then for every pure state `ψ`:
(a) if `p(ψ) > 3α/2`, then `arccos F_G(ψ) ≤ ½ arcsin √(C_α (1 − p(ψ)))`;
(b) for all `τ ≥ 0`, `p(ψ) ≥ 1 − τ ⇒ F_G(ψ)² ≥ 1 − C_α τ`;
(c) there is `ϕ ∈ G` for which (a) and (b) hold with `|⟨ϕ|ψ⟩|` in place of `F_G(ψ)`. -/
theorem solution {ι : Type*} (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)) (hP : IsSwapSymProj P)
    (hG : (goodSet P).Nonempty) (L : ThreeCopyLift P) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 2 / 3)
    (hspec : spectrum ℂ (Sop L) ⊆ gapSet α) (ψ : Ell2 ι) (hψ : ‖ψ‖ = 1) :
    (3 / 2 * α < pAcc P ψ →
      Real.arccos (FG P ψ) ≤
        1 / 2 * Real.arcsin (Real.sqrt (1 / (1 - 3 / 2 * α) * (1 - pAcc P ψ)))) ∧
    (∀ τ : ℝ, 0 ≤ τ → 1 - τ ≤ pAcc P ψ → 1 - 1 / (1 - 3 / 2 * α) * τ ≤ FG P ψ ^ 2) ∧
    ∃ ϕ ∈ goodSet P,
      (3 / 2 * α < pAcc P ψ →
        Real.arccos ‖inner ℂ ϕ ψ‖ ≤
          1 / 2 * Real.arcsin (Real.sqrt (1 / (1 - 3 / 2 * α) * (1 - pAcc P ψ)))) ∧
      (∀ τ : ℝ, 0 ≤ τ → 1 - τ ≤ pAcc P ψ →
        1 - 1 / (1 - 3 / 2 * α) * τ ≤ ‖inner ℂ ϕ ψ‖ ^ 2) := by
  classical
  have hc1 : 3 / 2 * α < 1 := by linarith
  have hC0 : 0 < 1 / (1 - 3 / 2 * α) := div_pos one_pos (by linarith)
  have core : ∃ ϕ ∈ goodSet P,
      (3 / 2 * α < pAcc P ψ → Real.arccos ‖inner ℂ ϕ ψ‖ ≤ T34.Phi (3 / 2 * α) (pAcc P ψ)) ∧
      (∀ τ : ℝ, 0 ≤ τ → 1 - τ ≤ pAcc P ψ →
        1 - 1 / (1 - 3 / 2 * α) * τ ≤ ‖inner ℂ ϕ ψ‖ ^ 2) := by
    by_cases hp : 3 / 2 * α < pAcc P ψ
    · by_cases hp1 : pAcc P ψ < 1
      · obtain ⟨γ, hγ0, -, hγd, hγn, -⟩ := lemma_3_1 P hP ψ hψ
        have hp0' : 3 / 2 * α < pAcc P (γ 0) := by rw [hγ0]; exact hp
        have hp1' : pAcc P (γ 0) < 1 := by rw [hγ0]; exact hp1
        obtain ⟨ϕ, hϕ, hcos⟩ := T34.flow_main P hP γ hγd hγn L α hα0 hα1 hspec hp0' hp1'
        rw [hγ0] at hcos
        have hF : Real.cos (T34.Phi (3 / 2 * α) (pAcc P ψ)) ≤ ‖inner ℂ ϕ ψ‖ := by
          refine hcos.trans ?_
          rw [norm_inner_symm]
          exact RCLike.re_le_norm _
        have hΦ0 := T34.Phi_nonneg (3 / 2 * α) (pAcc P ψ)
        have hΦ1 := T34.Phi_le (3 / 2 * α) (pAcc P ψ)
        have hpi := Real.pi_gt_three
        refine ⟨ϕ, hϕ, fun _ => ?_, fun τ hτ hτp => ?_⟩
        · calc Real.arccos ‖inner ℂ ϕ ψ‖
              ≤ Real.arccos (Real.cos (T34.Phi (3 / 2 * α) (pAcc P ψ))) :=
                Real.arccos_le_arccos hF
            _ = T34.Phi (3 / 2 * α) (pAcc P ψ) := Real.arccos_cos hΦ0 (by linarith)
        · have hcos0 : 0 ≤ Real.cos (T34.Phi (3 / 2 * α) (pAcc P ψ)) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
          have hsq : Real.cos (T34.Phi (3 / 2 * α) (pAcc P ψ)) ^ 2 ≤ ‖inner ℂ ϕ ψ‖ ^ 2 :=
            pow_le_pow_left₀ hcos0 hF 2
          have hcos2 := T34.cos_sq_Phi_ge (3 / 2 * α) (pAcc P ψ) hc1 hp.le hp1.le
          have : 1 / (1 - 3 / 2 * α) * (1 - pAcc P ψ) ≤ 1 / (1 - 3 / 2 * α) * τ :=
            mul_le_mul_of_nonneg_left (by linarith) hC0.le
          linarith
      · have hp1' : pAcc P ψ = 1 :=
          le_antisymm (T34.pAcc_le_one P hP.1 ψ hψ.le) (not_lt.mp hp1)
        have hself : ‖inner ℂ ψ ψ‖ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hψ]; simp
        refine ⟨ψ, ⟨hψ, hp1'⟩, fun _ => ?_, fun τ hτ _ => ?_⟩
        · rw [hself, Real.arccos_one]; exact T34.Phi_nonneg _ _
        · rw [hself]
          have := mul_nonneg hC0.le hτ
          linarith
    · obtain ⟨ϕ, hϕ⟩ := hG
      refine ⟨ϕ, hϕ, fun h => absurd h hp, fun τ hτ hτp => ?_⟩
      push_neg at hp
      have h1 : 1 ≤ 1 / (1 - 3 / 2 * α) * τ := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]; linarith
      nlinarith [sq_nonneg ‖inner ℂ ϕ ψ‖]
  obtain ⟨ϕ, hϕ, h1, h2⟩ := core
  have hbdd : BddAbove ((fun φ => ‖inner ℂ φ ψ‖) '' goodSet P) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    calc ‖inner ℂ φ ψ‖ ≤ ‖φ‖ * ‖ψ‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hφ.1, hψ, one_mul]
  have hFG : ‖inner ℂ ϕ ψ‖ ≤ FG P ψ := le_csSup hbdd (Set.mem_image_of_mem _ hϕ)
  refine ⟨fun hp => ?_, fun τ hτ hτp => ?_, ϕ, hϕ, h1, h2⟩
  · exact (Real.arccos_le_arccos hFG).trans (h1 hp)
  · have := h2 τ hτ hτp
    have h3 : ‖inner ℂ ϕ ψ‖ ^ 2 ≤ FG P ψ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hFG 2
    linarith
