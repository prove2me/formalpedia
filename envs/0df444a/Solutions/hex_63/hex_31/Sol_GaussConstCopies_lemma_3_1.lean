-- Prove2me | solution 1 for GaussConstCopies.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:27:53.644401+00:00
-- url     : https://prove2.me/submissions/72ad857f-d7c0-4953-ab17-ca92c1436290

import Definitions.hex_9f.hex_da.Def_GaussConstCopies_TwoCopyTest

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

open GaussConstCopies

namespace L31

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

end L31

/-- **Lemma 3.1** (arXiv:2610.06794v2, Lemma 3.1, p. 5). Let `P` be an orthogonal projection on
`H ⊗ H` (`H = ℓ²(ι)`, any Hilbert space) commuting with the swap. For every initial pure state
`ψ₀`, the gradient flow `ψ̇_t = grad p(ψ_t)` of Eq. (3.3), with `grad p` given by Eq. (3.4)
(`gradField`), has a unique global solution `(ψ_t)_{t ≥ 0}`, and it is smooth.

The flow on `P(H)` is written for unit-vector representatives (horizontal lift): `γ(0) = ψ₀`,
`γ` is `C^∞` on `[0, ∞)`, `γ'(t) = grad p(γ(t))` for all `t ≥ 0` (one-sided at `t = 0`), `γ(t)` stays a
unit vector, and every curve with the same initial vector solving the same equation on
`[0, ∞)` coincides with `γ` there. -/
theorem solution {ι : Type*} (P : Ell2 (ι × ι) →L[ℂ] Ell2 (ι × ι)) (hP : IsSwapSymProj P)
    (ψ₀ : Ell2 ι) (hψ₀ : ‖ψ₀‖ = 1) :
    ∃ γ : ℝ → Ell2 ι, γ 0 = ψ₀ ∧ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) γ (Set.Ici 0) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt γ (gradField P (γ t)) (Set.Ici 0) t) ∧
      (∀ t : ℝ, 0 ≤ t → ‖γ t‖ = 1) ∧
      ∀ γ' : ℝ → Ell2 ι, γ' 0 = ψ₀ →
        (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt γ' (gradField P (γ' t)) (Set.Ici 0) t) →
        ∀ t : ℝ, 0 ≤ t → γ' t = γ t := by
  have hP' : IsStarProjection P := hP.1
  obtain ⟨γ, hγ0, hγ⟩ := L31.exists_global P hP' ψ₀
  have hnorm : ∀ t, 0 ≤ t → ‖γ t‖ = 1 :=
    L31.norm_conserve γ (L31.gmod P) hγ (by rw [hγ0]; exact hψ₀) (L31.gmod_radial P hP')
  have hgm : ∀ x : Ell2 ι, ‖x‖ = 1 → L31.gmod P x = gradField P x := fun x hx => by
    unfold L31.gmod; rw [L31.ret_of_le x hx.le]
  have hγ' : ∀ t, 0 ≤ t → HasDerivWithinAt γ (gradField P (γ t)) (Set.Ici 0) t := fun t ht => by
    rw [← hgm _ (hnorm t ht)]; exact hγ t ht
  refine ⟨γ, hγ0, L31.smooth_of_ode (gradField P) (L31.contDiff_grad P) γ hγ', hγ', hnorm, ?_⟩
  intro γ' h0' hd' t ht
  have hn' := L31.norm_conserve γ' (gradField P) hd' (by rw [h0']; exact hψ₀) (L31.grad_radial P hP')
  have hcontγ : ContinuousOn γ (Set.Icc 0 (t + 1)) := fun s hs =>
    ((hγ s hs.1).continuousWithinAt).mono Set.Icc_subset_Ici_self
  have hcontγ' : ContinuousOn γ' (Set.Icc 0 (t + 1)) := fun s hs =>
    ((hd' s hs.1).continuousWithinAt).mono Set.Icc_subset_Ici_self
  have hdγ : ∀ s ∈ Set.Ico 0 (t + 1), HasDerivWithinAt γ (L31.gmod P (γ s)) (Set.Ici s) s :=
    fun s hs => (hγ s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)
  have hdγ' : ∀ s ∈ Set.Ico 0 (t + 1), HasDerivWithinAt γ' (L31.gmod P (γ' s)) (Set.Ici s) s :=
    fun s hs => by
      rw [hgm _ (hn' s hs.1)]
      exact (hd' s hs.1).mono (Set.Ici_subset_Ici.mpr hs.1)
  have := L31.sol_unique P hP' γ' γ (t + 1) hcontγ' hdγ' hcontγ hdγ (h0'.trans hγ0.symm)
  exact this ⟨ht, by linarith⟩
