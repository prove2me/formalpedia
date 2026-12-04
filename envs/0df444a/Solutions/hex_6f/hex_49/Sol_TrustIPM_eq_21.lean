-- Prove2me | solution 1 for TrustIPM.eq_21
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T17:23:17.769884+00:00
-- url     : https://prove2.me/submissions/de1fac17-9ee1-4719-bf27-346aed2326e0

import Mathlib
import Definitions.hex_07.hex_ad.Def_TrustIPM_barrier
import Theorems.hex_df.hex_21.Thm_TrustIPM_lemma_9
open scoped InnerProductSpace RealInnerProductSpace

open TrustIPM

private lemma isOpen_feasibleSet {n m : ℕ} (a : Fin m → E n → ℝ)
    (hcont : ∀ i, Continuous (a i)) : IsOpen (feasibleSet a) := by
  have heq : feasibleSet a = ⋂ i : Fin m, (a i) ⁻¹' Set.Ioi 0 := by
    ext x; simp [feasibleSet]
  rw [heq]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioi.preimage (hcont i))

private lemma inner_gradient_eq_fderiv {n : ℕ} (w : E n → ℝ) (x v : E n) :
    ⟪gradient w x, v⟫_ℝ = fderiv ℝ w x v := by
  change (InnerProductSpace.toDual ℝ (E n) ((InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ w x))) v = _
  rw [LinearIsometryEquiv.apply_symm_apply]

private lemma differentiable_gradient {n : ℕ} (w : E n → ℝ) (hw : Differentiable ℝ (fderiv ℝ w)) :
    Differentiable ℝ (gradient w) := by
  change Differentiable ℝ (fun x => (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ w x))
  exact (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearMap.differentiable.comp hw

private lemma hasFDerivAt_eval_fderiv {n : ℕ} (w : E n → ℝ) (hw : Differentiable ℝ (fderiv ℝ w))
    (x v : E n) :
    HasFDerivAt (fun z => fderiv ℝ w z v) ((fderiv ℝ (fderiv ℝ w) x).flip v) x := by
  simpa using (hw x).hasFDerivAt.clm_apply (hasFDerivAt_const v x)

private lemma inner_hess_eq_snd_fderiv {n : ℕ} (w : E n → ℝ) (hw : Differentiable ℝ (fderiv ℝ w))
    (x u v : E n) :
    ⟪hess w x u, v⟫_ℝ = fderiv ℝ (fderiv ℝ w) x u v := by
  have h1 : HasFDerivAt (fun z => ⟪v, gradient w z⟫_ℝ)
      ((innerSL ℝ v).comp (hess w x)) x :=
    (innerSL ℝ v).hasFDerivAt.comp x (differentiable_gradient w hw x).hasFDerivAt
  have h2 : HasFDerivAt (fun z => fderiv ℝ w z v)
      ((fderiv ℝ (fderiv ℝ w) x).flip v) x :=
    hasFDerivAt_eval_fderiv w hw x v
  have hfun : (fun z => ⟪v, gradient w z⟫_ℝ) = (fun z => fderiv ℝ w z v) := by
    funext z; rw [real_inner_comm]; exact inner_gradient_eq_fderiv w z v
  rw [hfun] at h1
  have heq := congrArg (fun L : E n →L[ℝ] ℝ => L u) (h1.unique h2)
  rw [real_inner_comm]
  simpa [hess, innerSL_apply_apply] using heq

private lemma hess_symm {n : ℕ} (w : E n → ℝ) (hw1 : Differentiable ℝ w)
    (hw2 : Differentiable ℝ (fderiv ℝ w)) (x u v : E n) :
    ⟪hess w x u, v⟫_ℝ = ⟪u, hess w x v⟫_ℝ := by
  rw [inner_hess_eq_snd_fderiv w hw2 x u v,
    second_derivative_symmetric (fun z => (hw1 z).hasFDerivAt) (hw2 x).hasFDerivAt u v,
    ← inner_hess_eq_snd_fderiv w hw2 x v u, real_inner_comm]

private lemma hessLag_eq {n m : ℕ} (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (fderiv ℝ f))
    (ha1 : ∀ i, Differentiable ℝ (a i)) (ha2 : ∀ i, Differentiable ℝ (fderiv ℝ (a i)))
    (x : E n) (y : Fin m → ℝ) :
    hessLag f a x y = hess f x - ∑ i, y i • hess (a i) x := by
  have hgrad : gradient (fun z => lagrangian f a z y) =
      fun z => gradient f z - ∑ i, y i • gradient (a i) z := by
    funext z
    have hsum : HasFDerivAt (fun w => ∑ i, y i * a i w)
        (∑ i, y i • fderiv ℝ (a i) z) z :=
      HasFDerivAt.fun_sum (fun i _ => ((ha1 i z).hasFDerivAt).const_mul (y i))
    have hL : HasFDerivAt (fun w => lagrangian f a w y)
        (fderiv ℝ f z - ∑ i, y i • fderiv ℝ (a i) z) z := by
      unfold lagrangian
      exact (hf1 z).hasFDerivAt.sub hsum
    change (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ (fun w => lagrangian f a w y) z) = _
    rw [hL.fderiv, map_sub, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]; rfl
  unfold hessLag hess
  rw [hgrad]
  have hsum : HasFDerivAt (fun z => ∑ i, y i • gradient (a i) z)
      (∑ i, y i • hess (a i) x) x :=
    HasFDerivAt.fun_sum (fun i _ =>
      (differentiable_gradient (a i) (ha2 i) x).hasFDerivAt.const_smul (y i))
  exact ((differentiable_gradient f hf2 x).hasFDerivAt.sub hsum).fderiv

private lemma hess_barrier_decomp {n m : ℕ} (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (μ : ℝ) (hf : ThriceDifferentiable f) (ha : ∀ i, ThriceDifferentiable (a i))
    (hμ : 0 < μ) (x : E n) (hx : x ∈ feasibleSet a) :
    let A : E n →L[ℝ] E m :=
      ((EuclideanSpace.equiv (Fin m) ℝ).symm : (Fin m → ℝ) →L[ℝ] E m).comp
        (ContinuousLinearMap.pi fun i => (Real.sqrt μ / a i x) • fderiv ℝ (a i) x)
    hess (barrier f a μ) x =
      hessLag f a x (centralDual a μ x) + (ContinuousLinearMap.adjoint A).comp A := by
  intro A
  have hopen : IsOpen (feasibleSet a) := isOpen_feasibleSet a (fun i => (ha i).1.continuous)
  have hgrad_ev : gradient (barrier f a μ) =ᶠ[nhds x]
      fun z => gradient f z - μ • ∑ i, (a i z)⁻¹ • gradient (a i) z := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    have hsum : HasFDerivAt (fun w => ∑ i, Real.log (a i w))
        (∑ i, (a i z)⁻¹ • fderiv ℝ (a i) z) z :=
      HasFDerivAt.fun_sum (fun i _ => ((ha i).1 z).hasFDerivAt.log (ne_of_gt (hz i)))
    have hb : HasFDerivAt (barrier f a μ)
        (fderiv ℝ f z - μ • ∑ i, (a i z)⁻¹ • fderiv ℝ (a i) z) z := by
      unfold barrier
      exact (hf.1 z).hasFDerivAt.sub (hsum.const_mul μ)
    change (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ (barrier f a μ) z) = _
    rw [hb.fderiv, map_sub, map_smul, map_sum]
    congr 1; congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]; rfl
  have hterm : ∀ i, HasFDerivAt (fun z => (a i z)⁻¹ • gradient (a i) z)
      ((a i x)⁻¹ • hess (a i) x + (-(a i x ^ 2)⁻¹ • fderiv ℝ (a i) x).smulRight (gradient (a i) x)) x := by
    intro i
    have hinv : HasFDerivAt (fun z => (a i z)⁻¹) (-(a i x ^ 2)⁻¹ • fderiv ℝ (a i) x) x := by
      have h1 := (hasDerivAt_inv (ne_of_gt (hx i))).comp_hasFDerivAt x ((ha i).1 x).hasFDerivAt
      simpa [Function.comp_def, neg_smul] using h1
    have hg : HasFDerivAt (gradient (a i)) (hess (a i) x) x :=
      (differentiable_gradient (a i) (ha i).2.1 x).hasFDerivAt
    exact hinv.smul hg
  have hbar_hd : HasFDerivAt (fun z => gradient f z - μ • ∑ i, (a i z)⁻¹ • gradient (a i) z)
      (hess f x - μ • ∑ i, ((a i x)⁻¹ • hess (a i) x +
        (-(a i x ^ 2)⁻¹ • fderiv ℝ (a i) x).smulRight (gradient (a i) x))) x := by
    exact (differentiable_gradient f hf.2.1 x).hasFDerivAt.sub
      ((HasFDerivAt.fun_sum (fun i _ => hterm i)).const_smul μ)
  have hhess_eq : hess (barrier f a μ) x =
      hess f x - μ • ∑ i, ((a i x)⁻¹ • hess (a i) x +
        (-(a i x ^ 2)⁻¹ • fderiv ℝ (a i) x).smulRight (gradient (a i) x)) := by
    change fderiv ℝ (gradient (barrier f a μ)) x = _
    rw [hgrad_ev.fderiv_eq, hbar_hd.fderiv]
  have hH_eq := hessLag_eq f a hf.1 hf.2.1 (fun i => (ha i).1) (fun i => (ha i).2.1) x
    (centralDual a μ x)
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [hhess_eq, add_apply, hH_eq]
  simp only [sub_apply, smul_apply, sum_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, inner_sub_left, inner_smul_left, sum_inner, inner_add_left,
    RCLike.conj_to_real, inner_gradient_eq_fderiv, centralDual]
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hA_eval : ∀ w i, (A w).ofLp i = (Real.sqrt μ / a i x) * fderiv ℝ (a i) x w := by
    intro w i
    simp [A]
  have hsum_A : ⟪A u, A v⟫_ℝ =
      ∑ i : Fin m, μ * ((a i x ^ 2)⁻¹ * fderiv ℝ (a i) x u * fderiv ℝ (a i) x v) := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [hA_eval u i, hA_eval v i, RCLike.inner_apply, conj_trivial]
    have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ)
    have ha_ne : a i x ≠ 0 := ne_of_gt (hx i)
    field_simp [ha_ne]
    rw [hsq]; ring
  rw [hsum_A]
  rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
  have h1 : ∑ i : Fin m, μ * ((a i x)⁻¹ * ⟪hess (a i) x u, v⟫_ℝ) =
      ∑ i : Fin m, μ / a i x * ⟪hess (a i) x u, v⟫_ℝ := by
    apply Finset.sum_congr rfl; intro i _; ring
  have h2 : ∑ i : Fin m, μ * (-(a i x ^ 2)⁻¹ * fderiv ℝ (a i) x u * fderiv ℝ (a i) x v) =
      -(∑ i : Fin m, μ * ((a i x ^ 2)⁻¹ * fderiv ℝ (a i) x u * fderiv ℝ (a i) x v)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [h1, h2]
  ring

theorem solution {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (L₁ μ r : ℝ) (x d : E n) (hf : ThriceDifferentiable f)
    (ha : ∀ i, ThriceDifferentiable (a i)) (hμ : 0 < μ) (hL₁ : 0 < L₁)
    (hx : x ∈ feasibleSet a) (hr : 0 ≤ r) (hd : d ∈ Metric.closedBall 0 r)
    (hmin : IsMinOn (model f a μ x) (Metric.closedBall 0 r) d)
    (hHf : ‖hess f x‖ ≤ L₁) (hHa : ∀ i, ‖hess (a i) x‖ ≤ L₁) :
    norm2 (scaledSlackDir a x d) ≤
      Real.sqrt ((L₁ * (1 + norm1 (centralDual a μ x)) * ‖d‖ ^ 2 - 2 * model f a μ x d) / μ) := by
  let y := centralDual a μ x
  let H := hessLag f a x y
  let A : E n →L[ℝ] E m :=
    ((EuclideanSpace.equiv (Fin m) ℝ).symm : (Fin m → ℝ) →L[ℝ] E m).comp
      (ContinuousLinearMap.pi fun i => (Real.sqrt μ / a i x) • fderiv ℝ (a i) x)
  have hH_eq : H = hess f x - ∑ i, y i • hess (a i) x :=
    hessLag_eq f a hf.1 hf.2.1 (fun i => (ha i).1) (fun i => (ha i).2.1) x y
  have hH_symm : ∀ u v, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ := by
    intro u v
    rw [hH_eq]
    simp only [sub_apply, sum_apply, smul_apply, inner_sub_left, inner_sub_right,
      sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [hess_symm f hf.1 hf.2.1 x u v]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hess_symm (a i) (ha i).1 (ha i).2.1 x u v]
  have hdecomp : hess (barrier f a μ) x = H + (ContinuousLinearMap.adjoint A).comp A :=
    hess_barrier_decomp f a μ hf ha hμ x hx
  have hmodel_eq : model f a μ x =
      trsModel (H + (ContinuousLinearMap.adjoint A).comp A) (gradient (barrier f a μ) x) := by
    funext u
    unfold model
    rw [hdecomp]
  have hmin' : IsMinOn
      (trsModel (H + (ContinuousLinearMap.adjoint A).comp A) (gradient (barrier f a μ) x))
      (Metric.closedBall 0 r) d := by
    rwa [← hmodel_eq]
  have h9 := TrustIPM.lemma_9 hn hm A (gradient (barrier f a μ) x) H hH_symm r hr d hd hmin'
  rw [← hmodel_eq] at h9
  have hAd_norm : ‖A d‖ = Real.sqrt μ * norm2 (scaledSlackDir a x d) := by
    rw [EuclideanSpace.norm_eq]
    unfold norm2 scaledSlackDir jac
    rw [← Real.sqrt_mul (le_of_lt hμ)]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hAi : (A d).ofLp i = (Real.sqrt μ / a i x) * fderiv ℝ (a i) x d := by simp [A]
    rw [hAi, Real.norm_eq_abs, sq_abs]
    have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ)
    have ha_ne : a i x ≠ 0 := ne_of_gt (hx i)
    field_simp [ha_ne]
    nlinarith [hsq]
  have hH_bound : -⟪H d, d⟫_ℝ ≤ L₁ * (1 + norm1 y) * ‖d‖ ^ 2 := by
    rw [hH_eq]
    simp only [sub_apply, sum_apply, smul_apply, inner_sub_left, sum_inner, inner_smul_left,
      RCLike.conj_to_real]
    have hf_b : -⟪hess f x d, d⟫_ℝ ≤ L₁ * ‖d‖ ^ 2 := by
      have h1 : |⟪hess f x d, d⟫_ℝ| ≤ ‖hess f x d‖ * ‖d‖ := abs_real_inner_le_norm _ _
      have h2 : ‖hess f x d‖ ≤ ‖hess f x‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
      have h3 : ‖hess f x‖ * ‖d‖ * ‖d‖ ≤ L₁ * ‖d‖ ^ 2 := by
        nlinarith [norm_nonneg d]
      linarith [(abs_le.mp h1).1, mul_le_mul_of_nonneg_right h2 (norm_nonneg d)]
    have ha_b : ∑ i, y i * ⟪hess (a i) x d, d⟫_ℝ ≤ L₁ * norm1 y * ‖d‖ ^ 2 := by
      unfold norm1
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      have h1 : |⟪hess (a i) x d, d⟫_ℝ| ≤ ‖hess (a i) x d‖ * ‖d‖ := abs_real_inner_le_norm _ _
      have h2 : ‖hess (a i) x d‖ ≤ ‖hess (a i) x‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
      have h3 : |⟪hess (a i) x d, d⟫_ℝ| ≤ L₁ * ‖d‖ ^ 2 := by
        have h2' := mul_le_mul_of_nonneg_right h2 (norm_nonneg d)
        nlinarith [hHa i, norm_nonneg d]
      have h4 : y i * ⟪hess (a i) x d, d⟫_ℝ ≤ |y i| * |⟪hess (a i) x d, d⟫_ℝ| := by
        rw [← abs_mul]; exact le_abs_self _
      have h5 : |y i| * |⟪hess (a i) x d, d⟫_ℝ| ≤ |y i| * (L₁ * ‖d‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      linarith
    linarith
  have hsqrt_le : Real.sqrt (-⟪H d, d⟫_ℝ - 2 * model f a μ x d) ≤
      Real.sqrt (L₁ * (1 + norm1 y) * ‖d‖ ^ 2 - 2 * model f a μ x d) :=
    Real.sqrt_le_sqrt (by linarith)
  have hcomb : Real.sqrt μ * norm2 (scaledSlackDir a x d) ≤
      Real.sqrt (L₁ * (1 + norm1 y) * ‖d‖ ^ 2 - 2 * model f a μ x d) := by
    linarith [hAd_norm, h9, hsqrt_le]
  have hsqrtμ_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hnum_nn : 0 ≤ L₁ * (1 + norm1 y) * ‖d‖ ^ 2 - 2 * model f a μ x d := by
    have hm0 : model f a μ x d ≤ 0 := by
      have h0mem : (0 : E n) ∈ Metric.closedBall 0 r := by simp [hr]
      have hle := hmin h0mem
      simpa [model, trsModel] using hle
    have hny_nn : 0 ≤ norm1 y := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have h1 : 0 ≤ L₁ * (1 + norm1 y) * ‖d‖ ^ 2 := by positivity
    linarith
  rw [Real.sqrt_div hnum_nn]
  exact (le_div_iff₀' hsqrtμ_pos).mpr hcomb
