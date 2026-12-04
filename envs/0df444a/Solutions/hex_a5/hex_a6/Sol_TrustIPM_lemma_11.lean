-- Prove2me | solution 1 for TrustIPM.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T17:23:24.492932+00:00
-- url     : https://prove2.me/submissions/0c4baf6b-254d-4bdd-98da-70f69d594ed6

import Mathlib
import Definitions.hex_74.hex_b7.Def_TrustIPM_IsTakeStep
import Theorems.hex_2d.hex_75.Thm_TrustIPM_lemma_2
import Theorems.hex_06.hex_03.Thm_TrustIPM_lemma_6
import Theorems.hex_95.hex_2e.Thm_TrustIPM_lemma_7
import Theorems.hex_6f.hex_49.Thm_TrustIPM_eq_21
import Theorems.hex_07.hex_59.Thm_TrustIPM_lemma_10
open scoped InnerProductSpace RealInnerProductSpace

open TrustIPM

private lemma isOpen_feasibleSet {n m : ℕ} (a : Fin m → E n → ℝ)
    (hcont : ∀ i, Continuous (a i)) : IsOpen (feasibleSet a) := by
  have heq : feasibleSet a = ⋂ i : Fin m, (a i) ⁻¹' Set.Ioi 0 := by
    ext x; simp [feasibleSet]
  rw [heq]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioi.preimage (hcont i))

private lemma abs_le_norm2 {m : ℕ} (u : Fin m → ℝ) (i : Fin m) : |u i| ≤ norm2 u := by
  unfold norm2
  have h1 : |u i| = Real.sqrt ((u i) ^ 2) := (Real.sqrt_sq_eq_abs (u i)).symm
  rw [h1]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i))

private lemma normInf_le_norm2 {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ) : normInf u ≤ norm2 u := by
  unfold normInf
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact ciSup_le (fun i => abs_le_norm2 u i)

private lemma norm2_le_norm1 {m : ℕ} (y : Fin m → ℝ) : norm2 y ≤ norm1 y := by
  unfold norm2 norm1
  have hnn : 0 ≤ ∑ i : Fin m, |y i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  rw [Real.sqrt_le_iff]
  refine ⟨hnn, ?_⟩
  rw [sq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h1 : |y i| * |y i| ≤ |y i| * ∑ j : Fin m, |y j| :=
    mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)) (abs_nonneg _)
  simpa [sq, abs_mul_abs_self] using h1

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

private lemma symm_bilinear_bound {n : ℕ} (B : E n →L[ℝ] E n →L[ℝ] ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hsym : ∀ u v, B u v = B v u) (hdiag : ∀ v, ‖v‖ ≤ 1 → |B v v| ≤ L) (u v : E n) :
    |B u v| ≤ L * ‖u‖ * ‖v‖ := by
  have hdiag_all : ∀ x : E n, |B x x| ≤ L * ‖x‖ ^ 2 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hnorm : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
        simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hpos)]
      have h1 := hdiag (‖x‖⁻¹ • x) hnorm
      simp only [map_smul, smul_apply, smul_eq_mul] at h1
      have h2 : |‖x‖⁻¹ * (‖x‖⁻¹ * B x x)| = (‖x‖ ^ 2)⁻¹ * |B x x| := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]; ring
      rw [h2] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖x‖)
      have hcancel : ‖x‖ ^ 2 * ((‖x‖ ^ 2)⁻¹ * |B x x|) = |B x x| := by
        field_simp [ne_of_gt hpos]
      linarith
  by_cases hu : u = 0
  · subst hu; simp
  by_cases hv : v = 0
  · subst hv; simp
  have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set u₀ := ‖u‖⁻¹ • u
  set v₀ := ‖v‖⁻¹ • v
  have hu0 : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ (ne_of_gt hup)]
  have hv0 : ‖v₀‖ = 1 := by simp [v₀, norm_smul, inv_mul_cancel₀ (ne_of_gt hvp)]
  have hpol : 4 * B u₀ v₀ = B (u₀ + v₀) (u₀ + v₀) - B (u₀ - v₀) (u₀ - v₀) := by
    simp only [map_add, map_sub, add_apply, sub_apply, hsym v₀ u₀]
    ring
  have hpara : ‖u₀ + v₀‖ ^ 2 + ‖u₀ - v₀‖ ^ 2 = 4 := by
    have h1 := parallelogram_law_with_norm ℝ u₀ v₀
    rw [hu0, hv0] at h1
    nlinarith
  have hunit : |B u₀ v₀| ≤ L := by
    have h1 : 4 * |B u₀ v₀| ≤ |B (u₀ + v₀) (u₀ + v₀)| + |B (u₀ - v₀) (u₀ - v₀)| := by
      have : |4 * B u₀ v₀| = 4 * |B u₀ v₀| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [← this, hpol]
      exact abs_sub _ _
    have h2 := hdiag_all (u₀ + v₀)
    have h3 := hdiag_all (u₀ - v₀)
    nlinarith
  have hscale : B u v = ‖u‖ * ‖v‖ * B u₀ v₀ := by
    have hu' : u = ‖u‖ • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ (ne_of_gt hup)]
    have hv' : v = ‖v‖ • v₀ := by simp [v₀, smul_smul, mul_inv_cancel₀ (ne_of_gt hvp)]
    conv_lhs => rw [hu', hv']
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hscale, abs_mul, abs_mul, abs_of_pos hup, abs_of_pos hvp]
  have hmul := mul_le_mul_of_nonneg_left hunit (mul_nonneg (le_of_lt hup) (le_of_lt hvp))
  linarith

private lemma hess_norm_le_of_lip1 {n m : ℕ} (a : Fin m → E n → ℝ)
    (ha_cont : ∀ i, Continuous (a i)) (w : E n → ℝ) (L₁ : ℝ) (hL₁ : 0 < L₁)
    (hw : ThriceDifferentiable w) (hlip1 : HasLipDerivOnDir 1 L₁ w (feasibleSet a))
    (x : E n) (hx : x ∈ feasibleSet a) :
    ‖hess w x‖ ≤ L₁ := by
  have hdiag : ∀ v : E n, ‖v‖ ≤ 1 → |fderiv ℝ (fderiv ℝ w) x v v| ≤ L₁ := by
    intro v hv
    let g : ℝ → ℝ := fun θ => w (x + θ • v)
    let S : Set ℝ := {θ : ℝ | x + θ • v ∈ feasibleSet a}
    have hS_open : IsOpen S :=
      (isOpen_feasibleSet a ha_cont).preimage (continuous_const.add (continuous_id.smul continuous_const))
    have h0S : (0 : ℝ) ∈ S := by simpa [S] using hx
    have hline : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v θ := fun θ => by
      simpa using (hasDerivAt_const θ x).fun_add ((hasDerivAt_id θ).smul_const v)
    have h1 : ∀ θ, deriv g θ = fderiv ℝ w (x + θ • v) v := fun θ =>
      ((hw.1 (x + θ • v)).hasFDerivAt.comp_hasDerivAt θ (hline θ)).deriv
    have h2 : ∀ θ, iteratedDeriv 2 g θ = fderiv ℝ (fderiv ℝ w) (x + θ • v) v v := by
      intro θ
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have heq : deriv g = fun t => fderiv ℝ w (x + t • v) v := funext h1
      rw [heq]
      simpa [Function.comp_def] using
        ((hasFDerivAt_eval_fderiv w hw.2.1 (x + θ • v) v).comp_hasDerivAt θ (hline θ)).deriv
    have hdiff : ∀ k ≤ 1, ∀ θ ∈ S, DifferentiableAt ℝ (iteratedDeriv k g) θ := by
      intro k hk θ _
      interval_cases k
      · rw [iteratedDeriv_zero]
        exact ((hw.1 (x + θ • v)).hasFDerivAt.comp_hasDerivAt θ (hline θ)).differentiableAt
      · rw [iteratedDeriv_one]
        have heq : deriv g = fun t => fderiv ℝ w (x + t • v) v := funext h1
        rw [heq]
        exact ((hasFDerivAt_eval_fderiv w hw.2.1 (x + θ • v) v).comp_hasDerivAt θ
          (hline θ)).differentiableAt
    have hiff := TrustIPM.lemma_2 g 1 L₁ S hL₁ hS_open hdiff
    have hval := hiff.mp (hlip1 x hx v hv) 0 h0S
    simpa [g, h2] using hval
  have hbilin : ∀ u v, |fderiv ℝ (fderiv ℝ w) x u v| ≤ L₁ * ‖u‖ * ‖v‖ :=
    symm_bilinear_bound (fderiv ℝ (fderiv ℝ w) x) L₁ (le_of_lt hL₁)
      (fun u v => second_derivative_symmetric (fun z => (hw.1 z).hasFDerivAt) (hw.2.1 x).hasFDerivAt u v)
      hdiag
  apply ContinuousLinearMap.opNorm_le_bound _ (le_of_lt hL₁)
  intro u
  by_cases hhu : hess w x u = 0
  · rw [hhu, norm_zero]; positivity
  · have hpos : 0 < ‖hess w x u‖ := norm_pos_iff.mpr hhu
    have h1 : ‖hess w x u‖ ^ 2 ≤ L₁ * ‖u‖ * ‖hess w x u‖ := by
      calc ‖hess w x u‖ ^ 2 = ⟪hess w x u, hess w x u⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ ≤ |⟪hess w x u, hess w x u⟫_ℝ| := le_abs_self _
        _ = |fderiv ℝ (fderiv ℝ w) x u (hess w x u)| := by rw [inner_hess_eq_snd_fderiv w hw.2.1]
        _ ≤ L₁ * ‖u‖ * ‖hess w x u‖ := hbilin u (hess w x u)
    nlinarith

private lemma gradLag_eq {n m : ℕ} (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (hf1 : Differentiable ℝ f) (ha1 : ∀ i, Differentiable ℝ (a i))
    (x : E n) (y : Fin m → ℝ) :
    gradLag f a x y = gradient f x - ∑ i, y i • gradient (a i) x := by
  have hsum : HasFDerivAt (fun w => ∑ i, y i * a i w)
      (∑ i, y i • fderiv ℝ (a i) x) x :=
    HasFDerivAt.fun_sum (fun i _ => ((ha1 i x).hasFDerivAt).const_mul (y i))
  have hL : HasFDerivAt (fun w => lagrangian f a w y)
      (fderiv ℝ f x - ∑ i, y i • fderiv ℝ (a i) x) x := by
    unfold lagrangian
    exact (hf1 x).hasFDerivAt.sub hsum
  unfold gradLag
  change (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ (fun w => lagrangian f a w y) x) = _
  rw [hL.fderiv, map_sub, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]; rfl

private lemma hessLag_eq {n m : ℕ} (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (fderiv ℝ f))
    (ha1 : ∀ i, Differentiable ℝ (a i)) (ha2 : ∀ i, Differentiable ℝ (fderiv ℝ (a i)))
    (x : E n) (y : Fin m → ℝ) :
    hessLag f a x y = hess f x - ∑ i, y i • hess (a i) x := by
  have hgrad : gradient (fun z => lagrangian f a z y) =
      fun z => gradient f z - ∑ i, y i • gradient (a i) z :=
    funext fun z => gradLag_eq f a hf1 ha1 z y
  unfold hessLag hess
  rw [hgrad]
  have hsum : HasFDerivAt (fun z => ∑ i, y i • gradient (a i) z)
      (∑ i, y i • hess (a i) x) x :=
    HasFDerivAt.fun_sum (fun i _ =>
      (differentiable_gradient (a i) (ha2 i) x).hasFDerivAt.const_smul (y i))
  exact ((differentiable_gradient f hf2 x).hasFDerivAt.sub hsum).fderiv

private lemma grad_and_hess_barrier {n m : ℕ} (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (μ : ℝ) (hf : ThriceDifferentiable f) (ha : ∀ i, ThriceDifferentiable (a i))
    (x : E n) (hx : x ∈ feasibleSet a) :
    gradient (barrier f a μ) x = gradLag f a x (centralDual a μ x) ∧
    (∀ u : E n, hess (barrier f a μ) x u =
      hessLag f a x (centralDual a μ x) u +
        ∑ i, (μ * jac a x u i / a i x ^ 2) • gradient (a i) x) ∧
    (∀ u v : E n, ⟪hess (barrier f a μ) x u, v⟫_ℝ = ⟪u, hess (barrier f a μ) x v⟫_ℝ) := by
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
  have hgrad_eq : gradient (barrier f a μ) x = gradLag f a x (centralDual a μ x) := by
    rw [hgrad_ev.self_of_nhds, gradLag_eq f a hf.1 (fun i => (ha i).1) x (centralDual a μ x)]
    dsimp only
    rw [Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul]
    simp [centralDual, div_eq_mul_inv]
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
        (-(a i x ^ 2)⁻¹ • fderiv ℝ (a i) x).smulRight (gradient (a i) x))) x :=
    (differentiable_gradient f hf.2.1 x).hasFDerivAt.sub
      ((HasFDerivAt.fun_sum (fun i _ => hterm i)).const_smul μ)
  have hhess_apply : ∀ u : E n, hess (barrier f a μ) x u =
      hessLag f a x (centralDual a μ x) u +
        ∑ i, (μ * jac a x u i / a i x ^ 2) • gradient (a i) x := by
    intro u
    have hhess_eq : hess (barrier f a μ) x =
        hess f x - μ • ∑ i, ((a i x)⁻¹ • hess (a i) x +
          (-(a i x ^ 2)⁻¹ • fderiv ℝ (a i) x).smulRight (gradient (a i) x)) := by
      change fderiv ℝ (gradient (barrier f a μ)) x = _
      rw [hgrad_ev.fderiv_eq, hbar_hd.fderiv]
    rw [hhess_eq, hessLag_eq f a hf.1 hf.2.1 (fun i => (ha i).1) (fun i => (ha i).2.1) x
      (centralDual a μ x)]
    simp only [sub_apply, smul_apply, sum_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, smul_add, Finset.smul_sum, Finset.smul_sum]
    have hs1 : ∑ i : Fin m, μ • (a i x)⁻¹ • hess (a i) x u =
        ∑ i : Fin m, centralDual a μ x i • hess (a i) x u := by
      apply Finset.sum_congr rfl; intro i _
      rw [smul_smul]; simp [centralDual, div_eq_mul_inv]
    have hs2 : -(∑ i : Fin m, μ • ((-(a i x ^ 2)⁻¹ * fderiv ℝ (a i) x u) • gradient (a i) x)) =
        ∑ i : Fin m, (μ * jac a x u i / a i x ^ 2) • gradient (a i) x := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [smul_smul, ← neg_smul]
      congr 1; unfold jac; ring
    rw [sub_add_eq_sub_sub, hs1, sub_eq_add_neg, hs2]
  have hsymm : ∀ u v : E n, ⟪hess (barrier f a μ) x u, v⟫_ℝ = ⟪u, hess (barrier f a μ) x v⟫_ℝ := by
    intro u v
    rw [hhess_apply u, hhess_apply v,
      hessLag_eq f a hf.1 hf.2.1 (fun i => (ha i).1) (fun i => (ha i).2.1) x (centralDual a μ x)]
    simp only [sub_apply, sum_apply, smul_apply, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [hess_symm f hf.1 hf.2.1 x u v]
    have h1 : ∑ i : Fin m, centralDual a μ x i * ⟪hess (a i) x u, v⟫_ℝ =
        ∑ i : Fin m, centralDual a μ x i * ⟪u, hess (a i) x v⟫_ℝ := by
      apply Finset.sum_congr rfl; intro i _
      rw [hess_symm (a i) (ha i).1 (ha i).2.1 x u v]
    have h2 : ∑ i : Fin m, μ * jac a x u i / a i x ^ 2 * ⟪gradient (a i) x, v⟫_ℝ =
        ∑ i : Fin m, μ * jac a x v i / a i x ^ 2 * ⟪u, gradient (a i) x⟫_ℝ := by
      apply Finset.sum_congr rfl; intro i _
      rw [inner_gradient_eq_fderiv, real_inner_comm, inner_gradient_eq_fderiv]
      unfold jac; ring
    rw [h1, h2]
  exact ⟨hgrad_eq, hhess_apply, hsymm⟩

private lemma trs_grad_norm_le {n : ℕ}
    (H : E n →L[ℝ] E n) (hH : ∀ u v, ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ) (g : E n)
    (r : ℝ) (hr : 0 < r) (d : E n) (hd : d ∈ Metric.closedBall 0 r)
    (hmin : IsMinOn (trsModel H g) (Metric.closedBall 0 r) d) :
    ‖H d + g‖ ≤ (-2 * trsModel H g d) / r := by
  have hd_norm : ‖d‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hd
  have hm0 : trsModel H g d ≤ 0 := by
    have h0mem : (0 : E n) ∈ Metric.closedBall 0 r := by simp [le_of_lt hr]
    simpa [trsModel] using hmin h0mem
  rcases lt_or_eq_of_le hd_norm with hlt | heq
  · -- Interior minimizer: H d + g = 0
    have horth : ∀ w : E n, ⟪H d + g, w⟫_ℝ = 0 := by
      intro w
      let φ : ℝ → ℝ := fun t => trsModel H g (d + t • w)
      have hφ_eq : ∀ t : ℝ, φ t = trsModel H g d + t * ⟪H d + g, w⟫_ℝ +
          (1 / 2 : ℝ) * t ^ 2 * ⟪H w, w⟫_ℝ := by
        intro t
        unfold φ trsModel
        simp only [map_add, map_smul, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have hsym : ⟪H w, d⟫_ℝ = ⟪H d, w⟫_ℝ := by rw [hH, real_inner_comm]
        rw [hsym]; ring
      have hderiv : HasDerivAt φ ⟪H d + g, w⟫_ℝ 0 := by
        have h1 : HasDerivAt (fun t : ℝ => trsModel H g d + t * ⟪H d + g, w⟫_ℝ +
            (1 / 2 : ℝ) * t ^ 2 * ⟪H w, w⟫_ℝ)
            ((0 + 1 * ⟪H d + g, w⟫_ℝ) + ((1 / 2 : ℝ) * (2 * (0 : ℝ) ^ 1) * ⟪H w, w⟫_ℝ)) 0 :=
          ((hasDerivAt_const 0 (trsModel H g d)).fun_add
            ((hasDerivAt_id 0).mul_const ⟪H d + g, w⟫_ℝ)).fun_add
            (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).mul_const ⟪H w, w⟫_ℝ)
        have hfun : φ = fun t : ℝ => trsModel H g d + t * ⟪H d + g, w⟫_ℝ +
            (1 / 2 : ℝ) * t ^ 2 * ⟪H w, w⟫_ℝ := funext hφ_eq
        rw [hfun]
        convert h1 using 1; ring
      have hloc : IsLocalMin φ 0 := by
        have hcont : ContinuousAt (fun t : ℝ => ‖d + t • w‖) 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousAt
        have hev : ∀ᶠ t in nhds (0 : ℝ), ‖d + t • w‖ < r :=
          hcont.eventually (Iio_mem_nhds (by simpa using hlt))
        filter_upwards [hev] with t ht
        have hmem : d + t • w ∈ Metric.closedBall (0 : E n) r := by
          simp [Metric.mem_closedBall, dist_zero_right, le_of_lt ht]
        simpa [φ] using hmin hmem
      exact hloc.hasDerivAt_eq_zero hderiv
    have hzero : H d + g = 0 := by
      have h1 := horth (H d + g)
      exact inner_self_eq_zero.mp h1
    rw [hzero, norm_zero]
    exact div_nonneg (by linarith) (le_of_lt hr)
  · -- Boundary minimizer: ‖d‖ = r > 0
    have horth : ∀ w : E n, ⟪w, d⟫_ℝ = 0 → ⟪H d + g, w⟫_ℝ = 0 := by
      intro w hwd
      set W : ℝ := ‖w‖ ^ 2
      let den : ℝ → ℝ := fun t => r ^ 2 + t ^ 2 * W
      have hden_pos : ∀ t : ℝ, 0 < den t := fun t => by
        unfold den W; positivity
      let s : ℝ → ℝ := fun t => r / Real.sqrt (den t)
      let c : ℝ → E n := fun t => s t • (d + t • w)
      have hc_mem : ∀ t : ℝ, c t ∈ Metric.closedBall (0 : E n) r := by
        intro t
        rw [Metric.mem_closedBall, dist_zero_right]
        have hnorm_dw : ‖d + t • w‖ ^ 2 = den t := by
          rw [norm_add_sq_real, heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            inner_smul_right, real_inner_comm w d, hwd]
          unfold den W; ring
        have hnorm_dw_eq : ‖d + t • w‖ = Real.sqrt (den t) := by
          rw [← hnorm_dw, Real.sqrt_sq (norm_nonneg _)]
        have hs_nn : 0 ≤ s t := div_nonneg (le_of_lt hr) (Real.sqrt_nonneg _)
        rw [show c t = s t • (d + t • w) from rfl, norm_smul, Real.norm_of_nonneg hs_nn,
          hnorm_dw_eq]
        unfold s
        rw [div_mul_cancel₀ r (ne_of_gt (Real.sqrt_pos.mpr (hden_pos t)))]
      have hc_zero : c 0 = d := by
        unfold c s den
        simp [Real.sqrt_sq (le_of_lt hr), div_self (ne_of_gt hr)]
      let φ : ℝ → ℝ := fun t => trsModel H g (c t)
      have hφ_eq : ∀ t : ℝ, φ t =
          (1 / 2 : ℝ) * (r ^ 2 / den t) * (⟪H d, d⟫_ℝ + 2 * t * ⟪H d, w⟫_ℝ + t ^ 2 * ⟪H w, w⟫_ℝ) +
          s t * (⟪g, d⟫_ℝ + t * ⟪g, w⟫_ℝ) := by
        intro t
        unfold φ trsModel c
        simp only [map_smul, map_add, inner_smul_left, inner_smul_right,
          inner_add_left, inner_add_right, RCLike.conj_to_real]
        have hs2 : s t * s t = r ^ 2 / den t := by
          unfold s
          rw [← sq, div_pow, Real.sq_sqrt (le_of_lt (hden_pos t))]
        have hsym : ⟪H w, d⟫_ℝ = ⟪H d, w⟫_ℝ := by rw [hH, real_inner_comm]
        rw [hsym]
        have hstep1 :
            (1 / 2 : ℝ) * (s t * (s t * (⟪H d, d⟫_ℝ + t * ⟪H d, w⟫_ℝ) +
              t * (s t * (⟪H d, w⟫_ℝ + t * ⟪H w, w⟫_ℝ)))) + s t * (⟪g, d⟫_ℝ + t * ⟪g, w⟫_ℝ) =
            (1 / 2 : ℝ) * (s t * s t) * (⟪H d, d⟫_ℝ + 2 * t * ⟪H d, w⟫_ℝ + t ^ 2 * ⟪H w, w⟫_ℝ) +
              s t * (⟪g, d⟫_ℝ + t * ⟪g, w⟫_ℝ) := by ring
        rw [hstep1, hs2]
      have hden_d : HasDerivAt den 0 0 := by
        have h1 : HasDerivAt (fun t : ℝ => r ^ 2 + t ^ 2 * W) (0 + (2 * (0 : ℝ) ^ 1) * W) 0 :=
          (hasDerivAt_const 0 (r ^ 2)).fun_add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const W)
        exact h1.congr_deriv (by ring)
      have hden0 : den 0 = r ^ 2 := by simp [den]
      have hinv_d : HasDerivAt (fun t => r ^ 2 / den t) 0 0 := by
        have h1 := (hasDerivAt_const 0 (r ^ 2)).div hden_d (ne_of_gt (hden_pos 0))
        exact h1.congr_deriv (by simp)
      have hs_d : HasDerivAt s 0 0 := by
        have hsq := hden_d.sqrt (ne_of_gt (hden_pos 0))
        have h1 := (hasDerivAt_const 0 r).div hsq (ne_of_gt (Real.sqrt_pos.mpr (hden_pos 0)))
        exact h1.congr_deriv (by simp)
      have hpoly_d : HasDerivAt (fun t : ℝ => ⟪H d, d⟫_ℝ + 2 * t * ⟪H d, w⟫_ℝ + t ^ 2 * ⟪H w, w⟫_ℝ)
          (2 * ⟪H d, w⟫_ℝ) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => ⟪H d, d⟫_ℝ + 2 * t * ⟪H d, w⟫_ℝ + t ^ 2 * ⟪H w, w⟫_ℝ)
            ((0 + (2 * 1) * ⟪H d, w⟫_ℝ) + (2 * (0 : ℝ) ^ 1) * ⟪H w, w⟫_ℝ) 0 :=
          ((hasDerivAt_const 0 ⟪H d, d⟫_ℝ).fun_add
            (((hasDerivAt_id 0).const_mul 2).mul_const ⟪H d, w⟫_ℝ)).fun_add
            ((hasDerivAt_pow 2 (0 : ℝ)).mul_const ⟪H w, w⟫_ℝ)
        exact h1.congr_deriv (by ring)
      have hlin_d : HasDerivAt (fun t : ℝ => ⟪g, d⟫_ℝ + t * ⟪g, w⟫_ℝ) ⟪g, w⟫_ℝ 0 := by
        have h1 : HasDerivAt (fun t : ℝ => ⟪g, d⟫_ℝ + t * ⟪g, w⟫_ℝ) (0 + 1 * ⟪g, w⟫_ℝ) 0 :=
          (hasDerivAt_const 0 ⟪g, d⟫_ℝ).fun_add ((hasDerivAt_id 0).mul_const ⟪g, w⟫_ℝ)
        exact h1.congr_deriv (by ring)
      have hφ_d : HasDerivAt φ ⟪H d + g, w⟫_ℝ 0 := by
        have ht1 := (hinv_d.const_mul (1 / 2 : ℝ)).fun_mul hpoly_d
        have ht2 := hs_d.fun_mul hlin_d
        have hsum := ht1.fun_add ht2
        have hfun : φ = fun t : ℝ =>
            (1 / 2 : ℝ) * (r ^ 2 / den t) * (⟪H d, d⟫_ℝ + 2 * t * ⟪H d, w⟫_ℝ + t ^ 2 * ⟪H w, w⟫_ℝ) +
            s t * (⟪g, d⟫_ℝ + t * ⟪g, w⟫_ℝ) := funext hφ_eq
        rw [hfun]
        refine hsum.congr_deriv ?_
        have hden0' : r ^ 2 / den 0 = 1 := by rw [hden0, div_self (ne_of_gt (sq_pos_of_pos hr))]
        have hs0' : s 0 = 1 := by
          unfold s; rw [hden0, Real.sqrt_sq (le_of_lt hr), div_self (ne_of_gt hr)]
        rw [hden0', hs0', inner_add_left]
        ring
      have hloc : IsLocalMin φ 0 :=
        Filter.Eventually.of_forall (fun t => by simpa [φ, hc_zero] using hmin (hc_mem t))
      exact hloc.hasDerivAt_eq_zero hφ_d
    set δ : ℝ := -⟪H d + g, d⟫_ℝ / r ^ 2
    have hlin_eq : H d + g = (-δ) • d := by
      let w : E n := H d + g + δ • d
      have hwd : ⟪w, d⟫_ℝ = 0 := by
        unfold w
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, heq]
        unfold δ
        field_simp [ne_of_gt hr]
        ring
      have hww : ⟪w, w⟫_ℝ = 0 := by
        calc ⟪w, w⟫_ℝ = ⟪H d + g, w⟫_ℝ + δ * ⟪d, w⟫_ℝ := by
              unfold w; rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
          _ = 0 + δ * 0 := by rw [horth w hwd, real_inner_comm w d, hwd]
          _ = 0 := by ring
      have hw0 : w = 0 := inner_self_eq_zero.mp hww
      have : H d + g + δ • d = 0 := hw0
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left this
    have hδ_nn : 0 ≤ δ := by
      by_contra hneg
      push Not at hneg
      set A : ℝ := |⟪H d, d⟫_ℝ| + 1
      have hA_pos : 0 < A := by positivity
      set t : ℝ := min 1 (-(δ * r ^ 2) / A)
      have ht_pos : 0 < t := lt_min one_pos (div_pos (by nlinarith [sq_pos_of_pos hr]) hA_pos)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_mem : (1 - t) • d ∈ Metric.closedBall (0 : E n) r := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by linarith), heq]
        nlinarith
      have hle : trsModel H g d ≤ trsModel H g ((1 - t) • d) := hmin ht_mem
      have hdiff : trsModel H g ((1 - t) • d) - trsModel H g d =
          t * (δ * r ^ 2 + (1 / 2 : ℝ) * t * ⟪H d, d⟫_ℝ) := by
        unfold trsModel
        simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        have hdot : ⟪H d, d⟫_ℝ + ⟪g, d⟫_ℝ = -δ * r ^ 2 := by
          have : ⟪H d + g, d⟫_ℝ = -δ * r ^ 2 := by
            rw [hlin_eq, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, heq]
          rwa [inner_add_left] at this
        nlinarith [hdot]
      have hnonneg : 0 ≤ δ * r ^ 2 + (1 / 2 : ℝ) * t * ⟪H d, d⟫_ℝ := by
        have h1 : 0 ≤ t * (δ * r ^ 2 + (1 / 2 : ℝ) * t * ⟪H d, d⟫_ℝ) := by linarith
        exact nonneg_of_mul_nonneg_right h1 ht_pos
      have htA : t * A ≤ -(δ * r ^ 2) := by
        have h1 : t ≤ -(δ * r ^ 2) / A := min_le_right _ _
        exact (le_div_iff₀ hA_pos).mp h1
      have hHd_le : ⟪H d, d⟫_ℝ ≤ A := by unfold A; linarith [le_abs_self ⟪H d, d⟫_ℝ]
      have hprod : t * ⟪H d, d⟫_ℝ ≤ -(δ * r ^ 2) :=
        le_trans (mul_le_mul_of_nonneg_left hHd_le (le_of_lt ht_pos)) htA
      nlinarith [sq_pos_of_pos hr]
    have hgd_np : ⟪g, d⟫_ℝ ≤ 0 := by
      have hneg_mem : -d ∈ Metric.closedBall (0 : E n) r := by
        simpa [Metric.mem_closedBall, dist_zero_right, norm_neg] using hd
      have hle : trsModel H g d ≤ trsModel H g (-d) := hmin hneg_mem
      unfold trsModel at hle
      simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg] at hle
      linarith
    have hq_le : 2 * trsModel H g d ≤ -(δ * r ^ 2) := by
      unfold trsModel
      have hdot : ⟪H d, d⟫_ℝ + ⟪g, d⟫_ℝ = -δ * r ^ 2 := by
        have : ⟪H d + g, d⟫_ℝ = -δ * r ^ 2 := by
          rw [hlin_eq, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, heq]
        rwa [inner_add_left] at this
      linarith
    rw [hlin_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hδ_nn, heq]
    rw [le_div_iff₀ hr]
    nlinarith

private lemma lemma_11_sip2 {n m : ℕ} (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (L₁ L₂ μ τc η : ℝ) (xp : E n) (yp : Fin m → ℝ) (hA1 : Assumption1 f a L₁ L₂)
    (hL₁ : 0 < L₁) (hμ : 0 < μ) (hτc_pos : 0 < τc) (hτc_le1 : τc ≤ 1)
    (hη₀ : 0 < η) (hη_le_sqrt : η ≤ 1 / 50 * Real.sqrt τc)
    (hpos_xy : (∀ i, 0 < a i xp) ∧ (∀ i, 0 < yp i))
    (hcomp_each : ∀ i, |yp i * a i xp - μ| ≤ τc * μ / 2000)
    (dp : E n) (hdp : IsTRDirection f a μ L₁ η xp dp) (hMp : -5 * η ^ 3 * μ ≤ model f a μ xp dp) :
    SIP2 f a μ τc L₁ xp yp := by
  intro u
  by_cases hu0 : u = 0
  · subst hu0; simp [jac]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hxp_feas : xp ∈ feasibleSet a := hpos_xy.1
  set ycp := centralDual a μ xp
  set rp := trRadius a μ L₁ η xp
  have hnycp_nn : 0 ≤ norm1 ycp := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hdenp_pos : 0 < L₁ * (1 + norm1 ycp) := by positivity
  have hrp_pos : 0 < rp := by unfold rp trRadius; positivity
  have hrp_sq : rp ^ 2 = η ^ 2 * μ / (4 * (L₁ * (1 + norm1 ycp))) := by
    change (η / 2 * Real.sqrt (μ / (L₁ * (1 + norm1 ycp)))) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hdenp_pos]; ring
  have hhess_bar_lb : -(4 / 5 * Real.sqrt τc * L₁ * (1 + norm1 ycp)) * ‖u‖ ^ 2 ≤
      ⟪hess (barrier f a μ) xp u, u⟫_ℝ := by
    set v : E n := (rp / ‖u‖) • u
    have hv_norm : ‖v‖ = rp := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (le_of_lt hrp_pos) (le_of_lt hu_pos)),
        div_mul_cancel₀ rp (ne_of_gt hu_pos)]
    have hv_mem : v ∈ Metric.closedBall (0 : E n) rp := by
      simp [Metric.mem_closedBall, dist_zero_right, hv_norm]
    have hnv_mem : -v ∈ Metric.closedBall (0 : E n) rp := by
      simp [Metric.mem_closedBall, dist_zero_right, norm_neg, hv_norm]
    have hle1 : model f a μ xp dp ≤ model f a μ xp v := hdp.2 hv_mem
    have hle2 : model f a μ xp dp ≤ model f a μ xp (-v) := hdp.2 hnv_mem
    have hm1 : -5 * η ^ 3 * μ ≤ model f a μ xp v := le_trans hMp hle1
    have hm2 : -5 * η ^ 3 * μ ≤ model f a μ xp (-v) := le_trans hMp hle2
    have hsum_m : model f a μ xp v + model f a μ xp (-v) = ⟪hess (barrier f a μ) xp v, v⟫_ℝ := by
      unfold model trsModel
      simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg]
      ring
    have hhv : -10 * η ^ 3 * μ ≤ ⟪hess (barrier f a μ) xp v, v⟫_ℝ := by linarith
    have hhv_scale : ⟪hess (barrier f a μ) xp v, v⟫_ℝ =
        (rp ^ 2 / ‖u‖ ^ 2) * ⟪hess (barrier f a μ) xp u, u⟫_ℝ := by
      unfold v
      simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    rw [hhv_scale] at hhv
    have hcoeff_pos : 0 < rp ^ 2 / ‖u‖ ^ 2 := div_pos (sq_pos_of_pos hrp_pos) (sq_pos_of_pos hu_pos)
    have hdiv : (-10 * η ^ 3 * μ) / (rp ^ 2 / ‖u‖ ^ 2) ≤ ⟪hess (barrier f a μ) xp u, u⟫_ℝ :=
      (div_le_iff₀' hcoeff_pos).mpr hhv
    have heq_lhs : (-10 * η ^ 3 * μ) / (rp ^ 2 / ‖u‖ ^ 2) =
        -(40 * η * L₁ * (1 + norm1 ycp)) * ‖u‖ ^ 2 := by
      rw [hrp_sq]
      field_simp [ne_of_gt hη₀, ne_of_gt hμ, ne_of_gt hdenp_pos, ne_of_gt hu_pos]
      ring
    rw [heq_lhs] at hdiv
    have h40 : 40 * η * L₁ * (1 + norm1 ycp) ≤ 4 / 5 * Real.sqrt τc * L₁ * (1 + norm1 ycp) := by
      have h1 : 40 * η ≤ 4 / 5 * Real.sqrt τc := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hdenp_pos)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h40 (sq_nonneg ‖u‖)
    linarith
  have hbar_xp := grad_and_hess_barrier f a μ hA1.2.2.1 hA1.2.2.2.1 xp hxp_feas
  have hquad_bar : ⟪hess (barrier f a μ) xp u, u⟫_ℝ =
      ⟪hessLag f a xp ycp u, u⟫_ℝ + μ * ∑ i, jac a xp u i ^ 2 / a i xp ^ 2 := by
    rw [hbar_xp.2.1 u, inner_add_left, sum_inner, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_smul_left, RCLike.conj_to_real, inner_gradient_eq_fderiv]
    unfold jac; ring
  have hHa_xp : ∀ i, ‖hess (a i) xp‖ ≤ L₁ := fun i =>
    hess_norm_le_of_lip1 a (fun j => (hA1.2.2.2.1 j).1.continuous) (a i) L₁ hL₁
      (hA1.2.2.2.1 i) (hA1.2.2.2.2.2.2 i).1 xp hxp_feas
  have hprod_lb : ∀ i, 1999 / 2000 * μ ≤ yp i * a i xp := by
    intro i
    have h1 := (abs_le.mp (hcomp_each i)).1
    nlinarith
  have hdiff_y : ∀ i, |ycp i - yp i| ≤ τc / 1999 * yp i := by
    intro i
    have h1 : |ycp i - yp i| = yp i * |yp i * a i xp - μ| / (yp i * a i xp) := by
      unfold ycp centralDual
      have hpos1 : 0 < a i xp := hpos_xy.1 i
      have hpos2 : 0 < yp i := hpos_xy.2 i
      have hrew : μ / a i xp - yp i = -(yp i * a i xp - μ) / a i xp := by
        field_simp [ne_of_gt hpos1]; ring
      rw [hrew, abs_div, abs_neg, abs_of_pos hpos1]
      field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
    rw [h1]
    have hpos_den : 0 < yp i * a i xp := mul_pos (hpos_xy.2 i) (hpos_xy.1 i)
    rw [div_le_iff₀ hpos_den]
    have ha : yp i * |yp i * a i xp - μ| ≤ yp i * (τc * μ / 2000) :=
      mul_le_mul_of_nonneg_left (hcomp_each i) (le_of_lt (hpos_xy.2 i))
    have hb : τc / 1999 * yp i * (1999 / 2000 * μ) ≤ τc / 1999 * yp i * (yp i * a i xp) :=
      mul_le_mul_of_nonneg_left (hprod_lb i) (by positivity [hpos_xy.2 i])
    linarith
  have hycp_le : norm1 ycp ≤ 2000 / 1999 * norm1 yp := by
    unfold norm1
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hpos1 : 0 < a i xp := hpos_xy.1 i
    have hpos2 : 0 < yp i := hpos_xy.2 i
    have hycp_pos : 0 < ycp i := div_pos hμ hpos1
    rw [abs_of_pos hycp_pos, abs_of_pos hpos2]
    unfold ycp centralDual
    rw [div_le_iff₀ hpos1]
    linarith [hprod_lb i]
  have hlag_diff : |⟪hessLag f a xp yp u, u⟫_ℝ - ⟪hessLag f a xp ycp u, u⟫_ℝ| ≤
      τc / 1999 * L₁ * norm1 yp * ‖u‖ ^ 2 := by
    rw [hessLag_eq f a hA1.2.2.1.1 hA1.2.2.1.2.1 (fun i => (hA1.2.2.2.1 i).1)
        (fun i => (hA1.2.2.2.1 i).2.1) xp yp,
      hessLag_eq f a hA1.2.2.1.1 hA1.2.2.1.2.1 (fun i => (hA1.2.2.2.1 i).1)
        (fun i => (hA1.2.2.2.1 i).2.1) xp ycp]
    simp only [sub_apply, sum_apply, smul_apply, inner_sub_left, sum_inner, inner_smul_left,
      RCLike.conj_to_real]
    have heq : (⟪hess f xp u, u⟫_ℝ - ∑ i, yp i * ⟪hess (a i) xp u, u⟫_ℝ) -
        (⟪hess f xp u, u⟫_ℝ - ∑ i, ycp i * ⟪hess (a i) xp u, u⟫_ℝ) =
        ∑ i, (ycp i - yp i) * ⟪hess (a i) xp u, u⟫_ℝ := by
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [heq]
    calc |∑ i, (ycp i - yp i) * ⟪hess (a i) xp u, u⟫_ℝ|
        ≤ ∑ i, |(ycp i - yp i) * ⟪hess (a i) xp u, u⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (τc / 1999 * yp i) * (L₁ * ‖u‖ ^ 2) := by
          apply Finset.sum_le_sum; intro i _
          rw [abs_mul]
          have h1 : |⟪hess (a i) xp u, u⟫_ℝ| ≤ L₁ * ‖u‖ ^ 2 := by
            have ha := abs_real_inner_le_norm (hess (a i) xp u) u
            have hb := ContinuousLinearMap.le_opNorm (hess (a i) xp) u
            have hc := mul_le_mul_of_nonneg_right hb (norm_nonneg u)
            nlinarith [hHa_xp i, norm_nonneg u]
          exact mul_le_mul (hdiff_y i) h1 (abs_nonneg _) (by positivity [hpos_xy.2 i])
      _ = τc / 1999 * L₁ * norm1 yp * ‖u‖ ^ 2 := by
          rw [← Finset.sum_mul]
          have hs : ∑ i, τc / 1999 * yp i = τc / 1999 * norm1 yp := by
            unfold norm1; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [abs_of_pos (hpos_xy.2 i)]
          rw [hs]; ring
  have hτc_le_sqrt : τc ≤ Real.sqrt τc := by
    have h1 : τc ^ 2 ≤ τc := by nlinarith
    calc τc = Real.sqrt (τc ^ 2) := (Real.sqrt_sq (le_of_lt hτc_pos)).symm
      _ ≤ Real.sqrt τc := Real.sqrt_le_sqrt h1
  have hnyp_nn : 0 ≤ norm1 yp := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have h1_ycp : 1 + norm1 ycp ≤ 2000 / 1999 * (1 + norm1 yp) := by linarith
  have hcomb1 : 4 / 5 * Real.sqrt τc * L₁ * (1 + norm1 ycp) + τc / 1999 * L₁ * norm1 yp ≤
      Real.sqrt τc * L₁ * (1 + norm1 yp) := by
    have ha : 4 / 5 * Real.sqrt τc * L₁ * (1 + norm1 ycp) ≤
        4 / 5 * Real.sqrt τc * L₁ * (2000 / 1999 * (1 + norm1 yp)) :=
      mul_le_mul_of_nonneg_left h1_ycp (by positivity)
    have hb : τc / 1999 * L₁ * norm1 yp ≤ Real.sqrt τc / 1999 * L₁ * (1 + norm1 yp) := by
      have h1 : τc / 1999 * L₁ ≤ Real.sqrt τc / 1999 * L₁ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hτc_le_sqrt (by norm_num)) (le_of_lt hL₁)
      exact mul_le_mul h1 (by linarith) hnyp_nn (by positivity)
    have hc : 4 / 5 * Real.sqrt τc * L₁ * (2000 / 1999 * (1 + norm1 yp)) +
        Real.sqrt τc / 1999 * L₁ * (1 + norm1 yp) =
        1601 / 1999 * (Real.sqrt τc * L₁ * (1 + norm1 yp)) := by ring
    have hd : 0 ≤ Real.sqrt τc * L₁ * (1 + norm1 yp) := by positivity
    linarith
  have hcomb2 := mul_le_mul_of_nonneg_right hcomb1 (sq_nonneg ‖u‖)
  have hdiff_lb : ⟪hessLag f a xp ycp u, u⟫_ℝ - τc / 1999 * L₁ * norm1 yp * ‖u‖ ^ 2 ≤
      ⟪hessLag f a xp yp u, u⟫_ℝ := by
    linarith [(abs_le.mp hlag_diff).1]
  linarith [hhess_bar_lb, hquad_bar, hdiff_lb, hcomb2]

private lemma lemma_11_sip1_grad {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (f : E n → ℝ) (a : Fin m → E n → ℝ) (L₁ L₂ μ τl η : ℝ)
    (x d xp : E n) (yp : Fin m → ℝ) (hA1 : Assumption1 f a L₁ L₂)
    (hA3 : Assumption3 L₁ L₂ μ τl) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hμ : 0 < μ)
    (hτl : 0 < τl) (hx : x ∈ feasibleSet a) (hη₀ : 0 < η) (hη_le_50 : η ≤ 1 / 50)
    (hη2_sqrt_L1μ : η ^ 2 * Real.sqrt (L₁ * μ) ≤ τl * μ / 2500)
    (hstep : IsTakeStep f a μ L₁ η x d xp yp) (hM : -5 * η ^ 3 * μ ≤ model f a μ x d)
    (hdx : xp - x = d) (hdy : yp - centralDual a μ x = dualDir a μ x d)
    (hseg : segment ℝ x xp ⊆ feasibleSet a)
    (hYinv_le : norm2 (fun i => (yp i - centralDual a μ x i) / centralDual a μ x i) ≤ η)
    (hpos_yp : ∀ i, 0 < yp i) :
    ‖gradLag f a xp yp‖ ≤ τl * μ * Real.sqrt (norm1 yp + 1) := by
  set y := centralDual a μ x
  set r := trRadius a μ L₁ η x
  have hy_pos : ∀ i, 0 < y i := fun i => div_pos hμ (hx i)
  have hy_ne : ∀ i, y i ≠ 0 := fun i => ne_of_gt (hy_pos i)
  have hny_nn : 0 ≤ norm1 y := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hden_pos : 0 < L₁ * (1 + norm1 y) := by positivity
  have hr_pos : 0 < r := by unfold r trRadius; positivity
  have hr_sq : r ^ 2 = η ^ 2 * μ / (4 * (L₁ * (1 + norm1 y))) := by
    change (η / 2 * Real.sqrt (μ / (L₁ * (1 + norm1 y)))) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hden_pos]; ring
  have hd_le_r : ‖d‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hstep.1.1
  have hbar := grad_and_hess_barrier f a μ hA1.2.2.1 hA1.2.2.2.1 x hx
  have hident : gradLag f a x y + hessLag f a x y d - jacT a x (yp - y) =
      hess (barrier f a μ) x d + gradient (barrier f a μ) x := by
    rw [hdy, hbar.1, hbar.2.1 d]
    unfold jacT dualDir
    have hneg : -(∑ i : Fin m, (-μ * jac a x d i / a i x ^ 2) • gradient (a i) x) =
        ∑ i : Fin m, (μ * jac a x d i / a i x ^ 2) • gradient (a i) x := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← neg_smul]; congr 1; ring
    rw [sub_eq_add_neg, hneg]
    abel
  have h7 := TrustIPM.lemma_7 hn hm f a L₁ L₂ x xp y yp hA1 hseg hy_ne
  rw [hdx] at h7
  have hL2_le : L₂ ≤ Real.sqrt (L₁ ^ 3 / μ) := by
    have h1 : L₂ ^ 2 ≤ L₁ ^ 3 / μ := by
      have hden : 0 < L₁ ^ 3 := pow_pos hL₁ 3
      have hmul : L₂ ^ 2 * μ ≤ L₁ ^ 3 := (div_le_one hden).mp hA3.2.2.2
      exact (le_div_iff₀ hμ).mpr hmul
    rw [← Real.sqrt_sq (le_of_lt hL₂)]
    exact Real.sqrt_le_sqrt h1
  have h7_bound : L₁ * norm2 y * ‖d‖ * norm2 (fun i => (yp i - y i) / y i) +
      L₂ / 2 * (norm1 y + 1) * ‖d‖ ^ 2 ≤ τl * μ / 4000 * Real.sqrt (norm1 y + 1) := by
    have hny1 : norm2 y ≤ norm1 y := norm2_le_norm1 y
    have hsqrt_1y_pos : 0 < Real.sqrt (norm1 y + 1) := Real.sqrt_pos.mpr (by linarith)
    have ht1 : L₁ * norm2 y * ‖d‖ * norm2 (fun i => (yp i - y i) / y i) ≤
        η ^ 2 * Real.sqrt (L₁ * μ) / 2 * (norm1 y / Real.sqrt (norm1 y + 1)) := by
      have ha : L₁ * norm2 y * ‖d‖ ≤ L₁ * norm1 y * r := by
        have h1 : L₁ * norm2 y ≤ L₁ * norm1 y := mul_le_mul_of_nonneg_left hny1 (le_of_lt hL₁)
        exact mul_le_mul h1 hd_le_r (norm_nonneg d) (by positivity)
      have hb := mul_le_mul ha hYinv_le (Real.sqrt_nonneg _) (by positivity)
      have heq : L₁ * norm1 y * r * η =
          η ^ 2 * Real.sqrt (L₁ * μ) / 2 * (norm1 y / Real.sqrt (norm1 y + 1)) := by
        have hr_def : r = η / 2 * Real.sqrt (μ / (L₁ * (1 + norm1 y))) := rfl
        rw [hr_def]
        have hsq1 : Real.sqrt (μ / (L₁ * (1 + norm1 y))) =
            Real.sqrt μ / (Real.sqrt L₁ * Real.sqrt (norm1 y + 1)) := by
          rw [Real.sqrt_div (le_of_lt hμ), Real.sqrt_mul (le_of_lt hL₁), add_comm 1 (norm1 y)]
        have hsq2 : Real.sqrt (L₁ * μ) = Real.sqrt L₁ * Real.sqrt μ :=
          Real.sqrt_mul (le_of_lt hL₁) μ
        have hsqL1 : Real.sqrt L₁ ^ 2 = L₁ := Real.sq_sqrt (le_of_lt hL₁)
        rw [hsq1, hsq2]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hL₁), ne_of_gt hsqrt_1y_pos]
        rw [hsqL1]; ring
      linarith
    have ht2 : L₂ / 2 * (norm1 y + 1) * ‖d‖ ^ 2 ≤ η ^ 2 * Real.sqrt (L₁ * μ) / 8 := by
      have hdsq : ‖d‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hd_le_r 2
      have ha : L₂ / 2 * (norm1 y + 1) * ‖d‖ ^ 2 ≤
          Real.sqrt (L₁ ^ 3 / μ) / 2 * (norm1 y + 1) * r ^ 2 := by
        have h1 : L₂ / 2 * (norm1 y + 1) ≤ Real.sqrt (L₁ ^ 3 / μ) / 2 * (norm1 y + 1) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hL2_le (by norm_num)) (by linarith)
        exact mul_le_mul h1 hdsq (sq_nonneg ‖d‖) (by positivity)
      have heq : Real.sqrt (L₁ ^ 3 / μ) / 2 * (norm1 y + 1) * r ^ 2 =
          η ^ 2 * Real.sqrt (L₁ * μ) / 8 := by
        rw [hr_sq]
        have hsq : Real.sqrt (L₁ ^ 3 / μ) * (μ / L₁) = Real.sqrt (L₁ * μ) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (L₁ ^ 3 / μ) * (μ / L₁)),
            mul_pow, Real.sq_sqrt (by positivity)]
          congr 1
          field_simp [ne_of_gt hL₁, ne_of_gt hμ]
        have hsimp : Real.sqrt (L₁ ^ 3 / μ) / 2 * (norm1 y + 1) *
            (η ^ 2 * μ / (4 * (L₁ * (1 + norm1 y)))) =
            η ^ 2 / 8 * (Real.sqrt (L₁ ^ 3 / μ) * (μ / L₁)) := by
          have hcomm : norm1 y + 1 = 1 + norm1 y := by ring
          rw [hcomm]
          field_simp [ne_of_gt hL₁, show 1 + norm1 y ≠ 0 by linarith]
          ring
        rw [hsimp, hsq]; ring
      linarith
    have hratio : norm1 y / Real.sqrt (norm1 y + 1) + 1 / 4 ≤
        5 / 4 * Real.sqrt (norm1 y + 1) := by
      have h1 : norm1 y / Real.sqrt (norm1 y + 1) ≤ Real.sqrt (norm1 y + 1) := by
        rw [div_le_iff₀ hsqrt_1y_pos, Real.mul_self_sqrt (by linarith)]
        linarith
      have h2 : (1 : ℝ) ≤ Real.sqrt (norm1 y + 1) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (norm1 y + 1) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hcomb : L₁ * norm2 y * ‖d‖ * norm2 (fun i => (yp i - y i) / y i) +
        L₂ / 2 * (norm1 y + 1) * ‖d‖ ^ 2 ≤
        5 / 8 * (η ^ 2 * Real.sqrt (L₁ * μ)) * Real.sqrt (norm1 y + 1) := by
      have h1 : η ^ 2 * Real.sqrt (L₁ * μ) / 2 * (norm1 y / Real.sqrt (norm1 y + 1)) +
          η ^ 2 * Real.sqrt (L₁ * μ) / 8 =
          η ^ 2 * Real.sqrt (L₁ * μ) / 2 * (norm1 y / Real.sqrt (norm1 y + 1) + 1 / 4) := by ring
      have h2 := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ η ^ 2 * Real.sqrt (L₁ * μ) / 2)
      linarith
    have h3 : 5 / 8 * (η ^ 2 * Real.sqrt (L₁ * μ)) * Real.sqrt (norm1 y + 1) ≤
        5 / 8 * (τl * μ / 2500) * Real.sqrt (norm1 y + 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hη2_sqrt_L1μ (by norm_num)) (le_of_lt hsqrt_1y_pos)
    linarith
  have htrs_bound : ‖hess (barrier f a μ) x d + gradient (barrier f a μ) x‖ ≤
      τl * μ / 125 * Real.sqrt (norm1 y + 1) := by
    have hgrad_le := trs_grad_norm_le (hess (barrier f a μ) x) hbar.2.2
      (gradient (barrier f a μ) x) r hr_pos d hstep.1.1 hstep.1.2
    have hnum_le : (-2 * model f a μ x d) / r ≤ (10 * η ^ 3 * μ) / r :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hr_pos)
    have heq_r : (10 * η ^ 3 * μ) / r =
        20 * (η ^ 2 * Real.sqrt (L₁ * μ)) * Real.sqrt (norm1 y + 1) := by
      have hr_def : r = η / 2 * Real.sqrt (μ / (L₁ * (1 + norm1 y))) := rfl
      rw [hr_def]
      have hsq1 : Real.sqrt (μ / (L₁ * (1 + norm1 y))) =
          Real.sqrt μ / (Real.sqrt L₁ * Real.sqrt (norm1 y + 1)) := by
        rw [Real.sqrt_div (le_of_lt hμ), Real.sqrt_mul (le_of_lt hL₁), add_comm 1 (norm1 y)]
      have hsq2 : Real.sqrt (L₁ * μ) = Real.sqrt L₁ * Real.sqrt μ :=
        Real.sqrt_mul (le_of_lt hL₁) μ
      have hsqμ : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ)
      rw [hsq1, hsq2]
      field_simp [ne_of_gt hη₀, ne_of_gt (Real.sqrt_pos.mpr hμ),
        ne_of_gt (Real.sqrt_pos.mpr hL₁), ne_of_gt (Real.sqrt_pos.mpr (by linarith : 0 < norm1 y + 1))]
      rw [hsqμ]; ring
    have h1 : 20 * (η ^ 2 * Real.sqrt (L₁ * μ)) * Real.sqrt (norm1 y + 1) ≤
        20 * (τl * μ / 2500) * Real.sqrt (norm1 y + 1) := by
      have ha : 20 * (η ^ 2 * Real.sqrt (L₁ * μ)) ≤ 20 * (τl * μ / 2500) :=
        mul_le_mul_of_nonneg_left hη2_sqrt_L1μ (by norm_num)
      exact mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
    have h2 : 20 * (τl * μ / 2500) * Real.sqrt (norm1 y + 1) =
        τl * μ / 125 * Real.sqrt (norm1 y + 1) := by ring
    exact le_trans hgrad_le (le_trans hnum_le (by linarith))
  have htri : ‖gradLag f a xp yp‖ ≤
      ‖gradLag f a x y + hessLag f a x y d - jacT a x (yp - y) - gradLag f a xp yp‖ +
      ‖gradLag f a x y + hessLag f a x y d - jacT a x (yp - y)‖ := by
    have hsplit : gradLag f a xp yp =
        -(gradLag f a x y + hessLag f a x y d - jacT a x (yp - y) - gradLag f a xp yp) +
        (gradLag f a x y + hessLag f a x y d - jacT a x (yp - y)) := by abel
    calc ‖gradLag f a xp yp‖
        ≤ ‖-(gradLag f a x y + hessLag f a x y d - jacT a x (yp - y) - gradLag f a xp yp)‖ +
          ‖gradLag f a x y + hessLag f a x y d - jacT a x (yp - y)‖ := by
          conv_lhs => rw [hsplit]
          exact norm_add_le _ _
      _ = _ := by rw [norm_neg]
  have hgrad_y : ‖gradLag f a xp yp‖ ≤
      (33 / 4000) * (τl * μ) * Real.sqrt (norm1 y + 1) := by
    rw [hident] at htri h7
    linarith [htri, h7, h7_bound, htrs_bound]
  have hny_le_nyp : norm1 y ≤ (50 / 49 : ℝ) * norm1 yp := by
    unfold norm1
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi : |(yp i - y i) / y i| ≤ 1 / 50 :=
      le_trans (le_trans (abs_le_norm2 (fun j => (yp j - y j) / y j) i) hYinv_le) hη_le_50
    rw [abs_div, abs_of_pos (hy_pos i), div_le_iff₀ (hy_pos i)] at hi
    have hlb : (49 / 50 : ℝ) * y i ≤ yp i := by linarith [(abs_le.mp hi).1]
    rw [abs_of_pos (hy_pos i), abs_of_pos (hpos_yp i)]
    linarith
  have hsqrt_le : Real.sqrt (norm1 y + 1) ≤ 2 * Real.sqrt (norm1 yp + 1) := by
    have h1 : norm1 y + 1 ≤ 4 * (norm1 yp + 1) := by
      have hnn : 0 ≤ norm1 yp := Finset.sum_nonneg (fun i _ => abs_nonneg _)
      linarith
    calc Real.sqrt (norm1 y + 1)
        ≤ Real.sqrt (4 * (norm1 yp + 1)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 4 * Real.sqrt (norm1 yp + 1) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (norm1 yp + 1) := by
          have : Real.sqrt 4 = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [this]
  have hprod := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 33 / 4000 * (τl * μ))
  have hfinal : 33 / 4000 * (τl * μ) * (2 * Real.sqrt (norm1 yp + 1)) ≤
      τl * μ * Real.sqrt (norm1 yp + 1) := by
    have hnn : 0 ≤ τl * μ * Real.sqrt (norm1 yp + 1) := by positivity
    linarith
  exact le_trans hgrad_y (le_trans hprod hfinal)

theorem solution {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (L₁ L₂ μ τl η : ℝ) (x d xp : E n) (yp : Fin m → ℝ) (hA1 : Assumption1 f a L₁ L₂)
    (hA3 : Assumption3 L₁ L₂ μ τl) (hτl : 0 < τl) (hx : x ∈ feasibleSet a) (hη₀ : 0 < η)
    (hη : η ≤ 1 / 50 * (τl ^ 2 * μ / L₁) ^ ((1 : ℝ) / 4))
    (hstep : IsTakeStep f a μ L₁ η x d xp yp) (hM : -5 * η ^ 3 * μ ≤ model f a μ x d) :
    SIP1 f a μ τl (tauC L₁ μ τl) xp yp ∧
      ∀ dp : E n, IsTRDirection f a μ L₁ η xp dp → -5 * η ^ 3 * μ ≤ model f a μ xp dp →
        SIP2 f a μ (tauC L₁ μ τl) L₁ xp yp := by
  have hL₁ : 0 < L₁ := hA1.1
  have hL₂ : 0 < L₂ := hA1.2.1
  have hμ : 0 < μ := by
    have hpos : 0 < L₂ ^ 2 * μ / L₁ ^ 3 := hA3.2.2.1
    have hden : 0 < L₁ ^ 3 := pow_pos hL₁ 3
    have hnum : 0 < L₂ ^ 2 * μ := (div_pos_iff_of_pos_right hden).mp hpos
    exact pos_of_mul_pos_right hnum (sq_nonneg L₂)
  set τc : ℝ := tauC L₁ μ τl
  have hτc_pos : 0 < τc := hA3.1
  have hτc_le1 : τc ≤ 1 := hA3.2.1
  have hτc_sq : τc ^ 2 = τl ^ 2 * μ / L₁ := Real.sq_sqrt (by positivity)
  have hfourth : (τl ^ 2 * μ / L₁) ^ ((1 : ℝ) / 4) = Real.sqrt τc := by
    rw [← hτc_sq, Real.sqrt_eq_rpow, ← Real.rpow_natCast τc 2, ← Real.rpow_mul (le_of_lt hτc_pos)]
    norm_num
  have hη_le_sqrt : η ≤ 1 / 50 * Real.sqrt τc := by rwa [← hfourth]
  have hsqrt_τc_le1 : Real.sqrt τc ≤ 1 := by
    calc Real.sqrt τc ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hτc_le1
      _ = 1 := Real.sqrt_one
  have hη_le_50 : η ≤ 1 / 50 := by linarith
  have hη_le_5 : η ≤ 1 / 5 := by linarith
  have hη_sq_le : η ^ 2 ≤ τc / 2500 := by
    have h1 := pow_le_pow_left₀ (le_of_lt hη₀) hη_le_sqrt 2
    rw [mul_pow, Real.sq_sqrt (le_of_lt hτc_pos)] at h1
    linarith
  have hη2_sqrt_L1μ : η ^ 2 * Real.sqrt (L₁ * μ) ≤ τl * μ / 2500 := by
    have hprod : τc * Real.sqrt (L₁ * μ) = τl * μ := by
      unfold τc tauC
      rw [← Real.sqrt_mul (by positivity)]
      have hsimp : τl ^ 2 * μ / L₁ * (L₁ * μ) = (τl * μ) ^ 2 := by
        field_simp [ne_of_gt hL₁]
      rw [hsimp, Real.sqrt_sq (by positivity)]
    calc η ^ 2 * Real.sqrt (L₁ * μ)
        ≤ (τc / 2500) * Real.sqrt (L₁ * μ) :=
          mul_le_mul_of_nonneg_right hη_sq_le (Real.sqrt_nonneg _)
      _ = τl * μ / 2500 := by linarith [hprod]
  -- Setup at x
  set y := centralDual a μ x
  set r := trRadius a μ L₁ η x
  have hy_pos : ∀ i, 0 < y i := fun i => div_pos hμ (hx i)
  have hy_ne : ∀ i, y i ≠ 0 := fun i => ne_of_gt (hy_pos i)
  have hny_nn : 0 ≤ norm1 y := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hden_pos : 0 < L₁ * (1 + norm1 y) := by positivity
  have hr_pos : 0 < r := by unfold r trRadius; positivity
  have hr_sq : r ^ 2 = η ^ 2 * μ / (4 * (L₁ * (1 + norm1 y))) := by
    change (η / 2 * Real.sqrt (μ / (L₁ * (1 + norm1 y)))) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [ne_of_gt hden_pos]; ring
  have hd_le_r : ‖d‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hstep.1.1
  have hHf_x : ‖hess f x‖ ≤ L₁ :=
    hess_norm_le_of_lip1 a (fun i => (hA1.2.2.2.1 i).1.continuous) f L₁ hL₁
      hA1.2.2.1 hA1.2.2.2.2.1 x hx
  have hHa_x : ∀ i, ‖hess (a i) x‖ ≤ L₁ := fun i =>
    hess_norm_le_of_lip1 a (fun j => (hA1.2.2.2.1 j).1.continuous) (a i) L₁ hL₁
      (hA1.2.2.2.1 i) (hA1.2.2.2.2.2.2 i).1 x hx
  -- Step 1: Bound ‖S⁻¹ d_s‖₂ ≤ η via eq_21, hence stepSize = 1
  have hs_le_η : norm2 (scaledSlackDir a x d) ≤ η := by
    have h21 := TrustIPM.eq_21 hn hm f a L₁ μ r x d hA1.2.2.1 hA1.2.2.2.1 hμ hL₁ hx
      (le_of_lt hr_pos) hstep.1.1 hstep.1.2 hHf_x hHa_x
    have hd_term : L₁ * (1 + norm1 y) * ‖d‖ ^ 2 ≤ η ^ 2 * μ / 4 := by
      have hdsq : ‖d‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hd_le_r 2
      calc L₁ * (1 + norm1 y) * ‖d‖ ^ 2
          ≤ L₁ * (1 + norm1 y) * r ^ 2 :=
            mul_le_mul_of_nonneg_left hdsq (le_of_lt hden_pos)
        _ = η ^ 2 * μ / 4 := by rw [hr_sq]; field_simp [ne_of_gt hden_pos]
    have hM_term : -2 * model f a μ x d ≤ 3 / 4 * η ^ 2 * μ := by
      have h1 : 10 * η ≤ 3 / 4 := by linarith
      have h2 : 0 ≤ η ^ 2 * μ := by positivity
      nlinarith
    have hnum_le : (L₁ * (1 + norm1 y) * ‖d‖ ^ 2 - 2 * model f a μ x d) / μ ≤ η ^ 2 := by
      rw [div_le_iff₀ hμ]
      linarith
    calc norm2 (scaledSlackDir a x d)
        ≤ Real.sqrt ((L₁ * (1 + norm1 y) * ‖d‖ ^ 2 - 2 * model f a μ x d) / μ) := h21
      _ ≤ Real.sqrt (η ^ 2) := Real.sqrt_le_sqrt hnum_le
      _ = η := Real.sqrt_sq (le_of_lt hη₀)
  have hα_one : stepSize a η x d = 1 := by
    unfold stepSize
    split_ifs with hs0
    · rfl
    · have hs_pos : 0 < norm2 (scaledSlackDir a x d) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
      exact min_eq_right ((one_le_div hs_pos).mpr hs_le_η)
  have hxp_eq : xp = x + d := by rw [hstep.2.1, hα_one, one_smul]
  have hyp_eq : yp = y + dualDir a μ x d := by rw [hstep.2.2, hα_one, one_smul]
  have hdx : xp - x = d := by rw [hxp_eq, add_sub_cancel_left]
  have hdy : yp - y = dualDir a μ x d := by rw [hyp_eq, add_sub_cancel_left]
  -- Segment [x, xp] ⊆ feasibleSet a via Lemma 10
  have hseg : segment ℝ x xp ⊆ feasibleSet a :=
    (TrustIPM.lemma_10 hn hm f a L₁ L₂ μ τl η x d xp yp hA1 hA3 hx (le_of_lt hη₀) hη_le_5 hstep).1
  -- Step 2: Apply Lemma 6 for centrality, positivity, and ‖Y⁻¹ d_y‖₂ ≤ η
  have hcent : ∀ i, a i x * y i + a i x * (yp i - y i) + y i * jac a x (xp - x) i = μ := by
    intro i
    have hdyi : yp i - y i = dualDir a μ x d i := congrFun hdy i
    rw [hdyi, hdx]
    unfold y centralDual dualDir
    field_simp [ne_of_gt (hx i)]
    ring
  have h6 := TrustIPM.lemma_6 hn hm f a L₁ L₂ μ x xp y yp hA1 hμ hseg hy_ne hcent
  have hYinv_le : norm2 (fun i => (yp i - y i) / y i) ≤ η := by
    have hzero : norm2 (fun i => μ / (a i x * y i) - 1) = 0 := by
      unfold norm2
      have : ∀ i : Fin m, μ / (a i x * y i) - 1 = 0 := fun i => by
        unfold y centralDual
        field_simp [ne_of_gt (hx i), ne_of_gt hμ]
        ring
      simp [this]
    have h1 := h6.1
    rw [hdx, hzero, add_zero] at h1
    exact le_trans h1 hs_le_η
  have hcomp_norm2 : norm2 (fun i => yp i * a i xp - μ) ≤ τc * μ / 2000 := by
    have h2 := h6.2.1
    rw [hdx] at h2
    have hSy_inf : normInf (fun i => a i x * y i) = μ := by
      unfold normInf
      have hconst : ∀ i : Fin m, |a i x * y i| = μ := fun i => by
        unfold y centralDual
        rw [mul_div_cancel₀ μ (ne_of_gt (hx i)), abs_of_pos hμ]
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      simp [hconst]
    rw [hSy_inf] at h2
    have ht1 : μ * norm2 (scaledSlackDir a x d) * norm2 (fun i => (yp i - y i) / y i) ≤ μ * η ^ 2 := by
      have ha : μ * norm2 (scaledSlackDir a x d) ≤ μ * η :=
        mul_le_mul_of_nonneg_left hs_le_η (le_of_lt hμ)
      have hb := mul_le_mul ha hYinv_le (Real.sqrt_nonneg _) (by positivity)
      linarith
    have ht2 : L₁ / 2 * norm2 y * (1 + norm2 (fun i => (yp i - y i) / y i)) * ‖d‖ ^ 2 ≤
        μ * η ^ 2 / 4 := by
      have hny2 : norm2 y ≤ 1 + norm1 y := le_trans (norm2_le_norm1 y) (by linarith)
      have h1Y : 1 + norm2 (fun i => (yp i - y i) / y i) ≤ 2 := by linarith
      have hdsq : ‖d‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hd_le_r 2
      have hprod1 : L₁ / 2 * norm2 y * (1 + norm2 (fun i => (yp i - y i) / y i)) ≤
          L₁ * (1 + norm1 y) := by
        have ha : L₁ / 2 * norm2 y ≤ L₁ / 2 * (1 + norm1 y) :=
          mul_le_mul_of_nonneg_left hny2 (by positivity)
        have hY_nn : 0 ≤ 1 + norm2 (fun i => (yp i - y i) / y i) := by
          unfold norm2; linarith [Real.sqrt_nonneg (∑ i, ((yp i - y i) / y i) ^ 2)]
        have hb : L₁ / 2 * norm2 y * (1 + norm2 (fun i => (yp i - y i) / y i)) ≤
            L₁ / 2 * (1 + norm1 y) * 2 :=
          mul_le_mul ha h1Y hY_nn (by positivity)
        linarith
      have hprod2 : L₁ / 2 * norm2 y * (1 + norm2 (fun i => (yp i - y i) / y i)) * ‖d‖ ^ 2 ≤
          L₁ * (1 + norm1 y) * r ^ 2 :=
        mul_le_mul hprod1 hdsq (sq_nonneg ‖d‖) (by positivity)
      have heq : L₁ * (1 + norm1 y) * r ^ 2 = μ * η ^ 2 / 4 := by
        rw [hr_sq]; field_simp [ne_of_gt hden_pos]
      linarith
    have hsum : norm2 (fun i => yp i * a i xp - μ) ≤ 5 / 4 * μ * η ^ 2 := by linarith
    have hτ : 5 / 4 * μ * η ^ 2 ≤ τc * μ / 2000 := by
      have := mul_le_mul_of_nonneg_left hη_sq_le (by positivity : 0 ≤ 5 / 4 * μ)
      linarith
    exact le_trans hsum hτ
  have hcomp_each : ∀ i, |yp i * a i xp - μ| ≤ τc * μ / 2000 := fun i =>
    le_trans (abs_le_norm2 (fun j => yp j * a j xp - μ) i) hcomp_norm2
  have hpos_xy : (∀ i, 0 < a i xp) ∧ (∀ i, 0 < yp i) := by
    apply h6.2.2
    · calc normInf (fun i => yp i * a i xp - μ)
          ≤ norm2 (fun i => yp i * a i xp - μ) := normInf_le_norm2 hm _
        _ ≤ τc * μ / 2000 := hcomp_norm2
        _ < μ := by nlinarith
    · calc normInf (fun i => (yp i - y i) / y i)
          ≤ norm2 (fun i => (yp i - y i) / y i) := normInf_le_norm2 hm _
        _ ≤ η := hYinv_le
        _ ≤ 1 := by linarith
  -- Step 3: SIP1.c via Lemma 7 and trs_grad_norm_le
  have hgrad_lag_bound : ‖gradLag f a xp yp‖ ≤ τl * μ * Real.sqrt (norm1 yp + 1) :=
    lemma_11_sip1_grad hn hm f a L₁ L₂ μ τl η x d xp yp hA1 hA3 hL₁ hL₂ hμ hτl hx hη₀ hη_le_50
      hη2_sqrt_L1μ hstep hM hdx hdy hseg hYinv_le hpos_xy.2
  have hSIP1 : SIP1 f a μ τl τc xp yp :=
    ⟨hpos_xy.1, hpos_xy.2, fun i => le_trans (hcomp_each i) (by linarith [mul_pos hτc_pos hμ]),
      hgrad_lag_bound⟩
  refine ⟨hSIP1, fun dp hdp hMp =>
    lemma_11_sip2 f a L₁ L₂ μ τc η xp yp hA1 hL₁ hμ hτc_pos hτc_le1 hη₀ hη_le_sqrt
      hpos_xy hcomp_each dp hdp hMp⟩
