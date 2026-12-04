-- Prove2me | solution 1 for TrustIPM.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T16:30:21.433304+00:00
-- url     : https://prove2.me/submissions/69d65de5-be19-46cd-a089-2df7f8d474df

import Mathlib
import Definitions.hex_07.hex_ad.Def_TrustIPM_barrier
import Theorems.hex_2d.hex_75.Thm_TrustIPM_lemma_2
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

private lemma hasFDerivAt_eval_snd_fderiv {n : ℕ} (w : E n → ℝ) (hw : ThriceDifferentiable w)
    (x v r : E n) :
    HasFDerivAt (fun z => fderiv ℝ (fderiv ℝ w) z v r)
      (((fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x).flip v).flip r) x := by
  have h1 : HasFDerivAt (fun z => fderiv ℝ (fderiv ℝ w) z v)
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x).flip v) x := by
    simpa using (hw.2.2 x).hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  simpa using h1.clm_apply (hasFDerivAt_const r x)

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

private lemma snd_fderiv_symm {n : ℕ} (w : E n → ℝ) (hw1 : Differentiable ℝ w)
    (hw2 : Differentiable ℝ (fderiv ℝ w)) (x u v : E n) :
    fderiv ℝ (fderiv ℝ w) x u v = fderiv ℝ (fderiv ℝ w) x v u :=
  second_derivative_symmetric (fun z => (hw1 z).hasFDerivAt) (hw2 x).hasFDerivAt u v

private lemma thd_fderiv_symm_23 {n : ℕ} (w : E n → ℝ) (hw : ThriceDifferentiable w)
    (x u v r : E n) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x u v r = fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x u r v := by
  have h1 := hasFDerivAt_eval_snd_fderiv w hw x v r
  have h2 := hasFDerivAt_eval_snd_fderiv w hw x r v
  have hfun : (fun z => fderiv ℝ (fderiv ℝ w) z v r) =
      (fun z => fderiv ℝ (fderiv ℝ w) z r v) := by
    funext z; exact snd_fderiv_symm w hw.1 hw.2.1 z v r
  rw [hfun] at h1
  have heq := congrArg (fun L : E n →L[ℝ] ℝ => L u) (h1.unique h2)
  simpa using heq

private lemma thd_fderiv_symm_12 {n : ℕ} (w : E n → ℝ) (hw : ThriceDifferentiable w)
    (x u v r : E n) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x u v r = fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x v u r := by
  let g : E n → ℝ := fun z => fderiv ℝ w z r
  let g' : E n → E n →L[ℝ] ℝ := fun z =>
    (ContinuousLinearMap.apply ℝ ℝ r).comp (fderiv ℝ (fderiv ℝ w) z)
  have hg : ∀ z, HasFDerivAt g (g' z) z := fun z => by
    have h1 := hasFDerivAt_eval_fderiv w hw.2.1 z r
    have heq : (fderiv ℝ (fderiv ℝ w) z).flip r = g' z := by ext y; simp [g']
    rwa [heq] at h1
  have hg' := (hasFDerivAt_const (ContinuousLinearMap.apply ℝ ℝ r) x).clm_comp (hw.2.2 x).hasFDerivAt
  have hsym := second_derivative_symmetric hg hg' u v
  simpa using hsym

private lemma dir_derivs {n : ℕ} (w : E n → ℝ) (hw : ThriceDifferentiable w) (x v : E n) :
    (∀ θ, deriv (fun t : ℝ => w (x + t • v)) θ = fderiv ℝ w (x + θ • v) v) ∧
    (∀ θ, iteratedDeriv 2 (fun t : ℝ => w (x + t • v)) θ =
        fderiv ℝ (fderiv ℝ w) (x + θ • v) v v) ∧
    (∀ θ, iteratedDeriv 3 (fun t : ℝ => w (x + t • v)) θ =
        fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (x + θ • v) v v v) := by
  have hline : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v θ := fun θ => by
    simpa using (hasDerivAt_const θ x).fun_add ((hasDerivAt_id θ).smul_const v)
  have h1 : ∀ θ, deriv (fun t : ℝ => w (x + t • v)) θ = fderiv ℝ w (x + θ • v) v := fun θ =>
    ((hw.1 (x + θ • v)).hasFDerivAt.comp_hasDerivAt θ (hline θ)).deriv
  have h2 : ∀ θ, iteratedDeriv 2 (fun t : ℝ => w (x + t • v)) θ =
      fderiv ℝ (fderiv ℝ w) (x + θ • v) v v := by
    intro θ
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have heq : deriv (fun t : ℝ => w (x + t • v)) = fun t => fderiv ℝ w (x + t • v) v :=
      funext h1
    rw [heq]
    have hfd := hasFDerivAt_eval_fderiv w hw.2.1 (x + θ • v) v
    have hd := hfd.comp_hasDerivAt θ (hline θ)
    simpa [Function.comp_def] using hd.deriv
  have h3 : ∀ θ, iteratedDeriv 3 (fun t : ℝ => w (x + t • v)) θ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (x + θ • v) v v v := by
    intro θ
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv 2 (fun t : ℝ => w (x + t • v)) =
        fun t => fderiv ℝ (fderiv ℝ w) (x + t • v) v v := funext h2
    rw [heq]
    have hfd := hasFDerivAt_eval_snd_fderiv w hw (x + θ • v) v v
    have hd := hfd.comp_hasDerivAt θ (hline θ)
    simpa [Function.comp_def] using hd.deriv
  exact ⟨h1, h2, h3⟩

private lemma dir_bounds_at {n m : ℕ} (a : Fin m → E n → ℝ) (ha_cont : ∀ i, Continuous (a i))
    (w : E n → ℝ) (L₁ L₂ : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hw : ThriceDifferentiable w)
    (hlip1 : HasLipDerivOnDir 1 L₁ w (feasibleSet a))
    (hlip2 : HasLipDerivOnDir 2 L₂ w (feasibleSet a))
    (z : E n) (hz : z ∈ feasibleSet a) (v : E n) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (fderiv ℝ w) z v v| ≤ L₁ ∧
      |fderiv ℝ (fderiv ℝ (fderiv ℝ w)) z v v v| ≤ L₂ := by
  let g : ℝ → ℝ := fun θ => w (z + θ • v)
  let S : Set ℝ := {θ : ℝ | z + θ • v ∈ feasibleSet a}
  have hS_open : IsOpen S :=
    (isOpen_feasibleSet a ha_cont).preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0S : (0 : ℝ) ∈ S := by simpa [S] using hz
  have hd := dir_derivs w hw z v
  have hline : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => z + t • v) v θ := fun θ => by
    simpa using (hasDerivAt_const θ z).fun_add ((hasDerivAt_id θ).smul_const v)
  have hdiff : ∀ k ≤ 2, ∀ θ ∈ S, DifferentiableAt ℝ (iteratedDeriv k g) θ := by
    intro k hk θ _
    interval_cases k
    · rw [iteratedDeriv_zero]
      exact ((hw.1 (z + θ • v)).hasFDerivAt.comp_hasDerivAt θ (hline θ)).differentiableAt
    · rw [iteratedDeriv_one]
      have heq : deriv g = fun t => fderiv ℝ w (z + t • v) v := funext hd.1
      rw [heq]
      exact ((hasFDerivAt_eval_fderiv w hw.2.1 (z + θ • v) v).comp_hasDerivAt θ
        (hline θ)).differentiableAt
    · have heq : iteratedDeriv 2 g = fun t => fderiv ℝ (fderiv ℝ w) (z + t • v) v v :=
        funext hd.2.1
      rw [heq]
      exact ((hasFDerivAt_eval_snd_fderiv w hw (z + θ • v) v v).comp_hasDerivAt θ
        (hline θ)).differentiableAt
  have hb1 : |fderiv ℝ (fderiv ℝ w) z v v| ≤ L₁ := by
    have hiff := TrustIPM.lemma_2 g 1 L₁ S hL₁ hS_open
      (fun k hk => hdiff k (by omega))
    have hval := hiff.mp (hlip1 z hz v hv) 0 h0S
    simpa [g, hd.2.1] using hval
  have hb2 : |fderiv ℝ (fderiv ℝ (fderiv ℝ w)) z v v v| ≤ L₂ := by
    have hiff := TrustIPM.lemma_2 g 2 L₂ S hL₂ hS_open hdiff
    have hval := hiff.mp (hlip2 z hz v hv) 0 h0S
    simpa [g, hd.2.2] using hval
  exact ⟨hb1, hb2⟩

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
  rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
  nlinarith [mul_nonneg (norm_nonneg u) (norm_nonneg v)]

private lemma trig_three_point (β : ℝ) :
    let t0 := β
    let t1 := β + 2 * Real.pi / 3
    let t2 := β + 4 * Real.pi / 3
    let w0 := (1 + 2 * Real.cos (2 * t0)) ^ 2 / 9
    let w1 := (1 + 2 * Real.cos (2 * t1)) ^ 2 / 9
    let w2 := (1 + 2 * Real.cos (2 * t2)) ^ 2 / 9
    w0 + w1 + w2 = 1 ∧
    w0 * Real.cos t0 ^ 3 + w1 * Real.cos t1 ^ 3 + w2 * Real.cos t2 ^ 3 = Real.cos (3 * β) ∧
    w0 * (3 * Real.cos t0 ^ 2 * Real.sin t0) + w1 * (3 * Real.cos t1 ^ 2 * Real.sin t1) +
      w2 * (3 * Real.cos t2 ^ 2 * Real.sin t2) = Real.sin (3 * β) ∧
    w0 * (3 * Real.cos t0 * Real.sin t0 ^ 2) + w1 * (3 * Real.cos t1 * Real.sin t1 ^ 2) +
      w2 * (3 * Real.cos t2 * Real.sin t2 ^ 2) = 0 ∧
    w0 * Real.sin t0 ^ 3 + w1 * Real.sin t1 ^ 3 + w2 * Real.sin t2 ^ 3 = 0 := by
  dsimp only
  set c := Real.cos β
  set s := Real.sin β
  set q := Real.sqrt 3
  have hc2s : c ^ 2 = 1 - s ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
  have hq2 : q ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hc1 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs1 : Real.sin (2 * Real.pi / 3) = q / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hc2 : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
    have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_three]
  have hs2 : Real.sin (4 * Real.pi / 3) = -(q / 2) := by
    have : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_three]
  have hcos_t1 : Real.cos (β + 2 * Real.pi / 3) = -(1 / 2) * c - (q / 2) * s := by
    rw [Real.cos_add, hc1, hs1]; ring
  have hsin_t1 : Real.sin (β + 2 * Real.pi / 3) = -(1 / 2) * s + (q / 2) * c := by
    rw [Real.sin_add, hc1, hs1]; ring
  have hcos_t2 : Real.cos (β + 4 * Real.pi / 3) = -(1 / 2) * c + (q / 2) * s := by
    rw [Real.cos_add, hc2, hs2]; ring
  have hsin_t2 : Real.sin (β + 4 * Real.pi / 3) = -(1 / 2) * s - (q / 2) * c := by
    rw [Real.sin_add, hc2, hs2]; ring
  have hw0 : (1 + 2 * Real.cos (2 * β)) ^ 2 / 9 = (3 - 4 * s ^ 2) ^ 2 / 9 := by
    rw [Real.cos_two_mul]
    have : 1 + 2 * (2 * c ^ 2 - 1) = 3 - 4 * s ^ 2 := by linarith [hc2s]
    rw [this]
  have hw1 : (1 + 2 * Real.cos (2 * (β + 2 * Real.pi / 3))) ^ 2 / 9 =
      4 * s ^ 2 * (s + q * c) ^ 2 / 9 := by
    rw [Real.cos_two_mul, hcos_t1]
    have hinner : 1 + 2 * (2 * (-(1 / 2) * c - q / 2 * s) ^ 2 - 1) = 2 * s * (s + q * c) := by
      linear_combination hc2s + s ^ 2 * hq2
    rw [hinner]; ring
  have hw2 : (1 + 2 * Real.cos (2 * (β + 4 * Real.pi / 3))) ^ 2 / 9 =
      4 * s ^ 2 * (s - q * c) ^ 2 / 9 := by
    rw [Real.cos_two_mul, hcos_t2]
    have hinner : 1 + 2 * (2 * (-(1 / 2) * c + q / 2 * s) ^ 2 - 1) = 2 * s * (s - q * c) := by
      linear_combination hc2s + s ^ 2 * hq2
    rw [hinner]; ring
  have hcos3 : Real.cos (3 * β) = c * (1 - 4 * s ^ 2) := by
    rw [Real.cos_three_mul]; linear_combination 4 * c * hc2s
  have hsin3 : Real.sin (3 * β) = 3 * s - 4 * s ^ 3 := Real.sin_three_mul β
  rw [hw0, hw1, hw2, hcos_t1, hsin_t1, hcos_t2, hsin_t2, hcos3, hsin3]
  have hq3 : q ^ 3 = 3 * q := by linear_combination q * hq2
  have hq4 : q ^ 4 = 9 := by linear_combination (q ^ 2 + 3) * hq2
  have hq5 : q ^ 5 = 9 * q := by linear_combination q * hq4
  have hc3 : c ^ 3 = c * (1 - s ^ 2) := by linear_combination c * hc2s
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by linear_combination (c ^ 2 + 1 - s ^ 2) * hc2s
  have hc5 : c ^ 5 = c * (1 - s ^ 2) ^ 2 := by linear_combination c * hc4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (8 / 9 * s ^ 2 * c ^ 2) * hq2 + (8 / 3 * s ^ 2) * hc2s
  · ring_nf
    rw [hq4, hq2, hc5, hc3]
    ring
  · ring_nf
    rw [hq4, hq2, hc4, hc2s]
    ring
  · ring_nf
    rw [hq4, hq2, hc5, hc3]
    ring
  · ring_nf
    rw [hq4, hq2, hc4, hc2s]
    ring

private lemma symm_trilinear_bound {n : ℕ}
    (T : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hsym12 : ∀ u v r, T u v r = T v u r)
    (hsym23 : ∀ u v r, T u v r = T u r v)
    (hdiag : ∀ v, ‖v‖ ≤ 1 → |T v v v| ≤ L) (d u : E n) :
    |T d d u| ≤ L * ‖d‖ ^ 2 * ‖u‖ := by
  by_cases hd : d = 0
  · subst hd; simp
  by_cases hu : u = 0
  · subst hu; simp
  have hdp : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set e₁ : E n := ‖d‖⁻¹ • d
  set u₀ : E n := ‖u‖⁻¹ • u
  have he1 : ‖e₁‖ = 1 := by simp [e₁, norm_smul, inv_mul_cancel₀ (ne_of_gt hdp)]
  have hu0 : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ (ne_of_gt hup)]
  have hunit : |T e₁ e₁ u₀| ≤ L := by
    set c : ℝ := ⟪u₀, e₁⟫_ℝ
    set w : E n := u₀ - c • e₁
    have hw_orth : ⟪w, e₁⟫_ℝ = 0 := by
      simp [w, inner_sub_left, inner_smul_left, he1, c]
    have hpyth : c ^ 2 + ‖w‖ ^ 2 = 1 := by
      have h1 : ‖u₀‖ ^ 2 = ‖c • e₁ + w‖ ^ 2 := by
        congr 1; simp [w]
      have h2 : ‖c • e₁ + w‖ ^ 2 = ‖c • e₁‖ ^ 2 + ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, inner_smul_left, RCLike.conj_to_real, real_inner_comm w e₁, hw_orth]
        ring
      rw [hu0] at h1
      rw [norm_smul, he1, Real.norm_eq_abs, mul_one, sq_abs] at h2
      linarith
    have hc_le : |c| ≤ 1 := by
      have : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    by_cases hw0 : w = 0
    · have hu0_eq : u₀ = c • e₁ := sub_eq_zero.mp hw0
      rw [hu0_eq, map_smul, smul_eq_mul, abs_mul]
      have h1 : |T e₁ e₁ e₁| ≤ L := hdiag e₁ (le_of_eq he1)
      have h2 : |c| * |T e₁ e₁ e₁| ≤ 1 * L := mul_le_mul hc_le h1 (abs_nonneg _) (by norm_num)
      linarith
    · set s : ℝ := ‖w‖
      have hs : 0 < s := norm_pos_iff.mpr hw0
      set e₂ : E n := s⁻¹ • w
      have he2 : ‖e₂‖ = 1 := by simp [e₂, norm_smul, inv_mul_cancel₀ (ne_of_gt hs), s]
      have horth : ⟪e₁, e₂⟫_ℝ = 0 := by
        rw [real_inner_comm]
        simp [e₂, inner_smul_left, hw_orth]
      set α : ℝ := Real.arccos c
      have hcos_α : Real.cos α = c := Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2
      have hsin_α : Real.sin α = s := by
        rw [Real.sin_arccos]
        have : 1 - c ^ 2 = s ^ 2 := by linarith
        rw [this, Real.sqrt_sq (le_of_lt hs)]
      have hu0_eq : u₀ = Real.cos α • e₁ + Real.sin α • e₂ := by
        rw [hcos_α, hsin_α]
        have hsw : s • e₂ = w := by simp [e₂, smul_smul, mul_inv_cancel₀ (ne_of_gt hs)]
        rw [hsw]
        simp [w]
      set β : ℝ := α / 3
      have h3β : 3 * β = α := by ring
      have htrig := trig_three_point β
      dsimp only at htrig
      rw [h3β] at htrig
      let t0 := β
      let t1 := β + 2 * Real.pi / 3
      let t2 := β + 4 * Real.pi / 3
      let w0 := (1 + 2 * Real.cos (2 * t0)) ^ 2 / 9
      let w1 := (1 + 2 * Real.cos (2 * t1)) ^ 2 / 9
      let w2 := (1 + 2 * Real.cos (2 * t2)) ^ 2 / 9
      let vfn : ℝ → E n := fun t => Real.cos t • e₁ + Real.sin t • e₂
      have hv_norm : ∀ t, ‖vfn t‖ ≤ 1 := by
        intro t
        have hsqn : ‖vfn t‖ ^ 2 = 1 := by
          simp only [vfn, norm_add_sq_real, norm_smul, he1, he2, mul_one, Real.norm_eq_abs,
            sq_abs, inner_smul_left, inner_smul_right, horth, mul_zero]
          have := Real.sin_sq_add_cos_sq t
          linarith
        nlinarith [norm_nonneg (vfn t)]
      have hexpand : ∀ t, T (vfn t) (vfn t) (vfn t) =
          Real.cos t ^ 3 * T e₁ e₁ e₁ +
          (3 * Real.cos t ^ 2 * Real.sin t) * T e₁ e₁ e₂ +
          (3 * Real.cos t * Real.sin t ^ 2) * T e₁ e₂ e₂ +
          Real.sin t ^ 3 * T e₂ e₂ e₂ := by
        intro t
        have h121 : T e₁ e₂ e₁ = T e₁ e₁ e₂ := hsym23 e₁ e₂ e₁
        have h211 : T e₂ e₁ e₁ = T e₁ e₁ e₂ := by rw [hsym12, hsym23]
        have h212 : T e₂ e₁ e₂ = T e₁ e₂ e₂ := hsym12 e₂ e₁ e₂
        have h221 : T e₂ e₂ e₁ = T e₁ e₂ e₂ := by rw [hsym23, hsym12]
        simp only [vfn, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
          h121, h211, h212, h221]
        ring
      have hlhs_u0 : T e₁ e₁ u₀ = Real.cos α * T e₁ e₁ e₁ + Real.sin α * T e₁ e₁ e₂ := by
        calc T e₁ e₁ u₀
            = T e₁ e₁ (Real.cos α • e₁ + Real.sin α • e₂) := by rw [hu0_eq]
          _ = T e₁ e₁ (Real.cos α • e₁) + T e₁ e₁ (Real.sin α • e₂) := map_add _ _ _
          _ = Real.cos α * T e₁ e₁ e₁ + Real.sin α * T e₁ e₁ e₂ := by
              rw [(T e₁ e₁).map_smul (Real.cos α) e₁, (T e₁ e₁).map_smul (Real.sin α) e₂,
                smul_eq_mul, smul_eq_mul]
      have hcomb : T e₁ e₁ u₀ =
          w0 * T (vfn t0) (vfn t0) (vfn t0) +
          w1 * T (vfn t1) (vfn t1) (vfn t1) +
          w2 * T (vfn t2) (vfn t2) (vfn t2) := by
        rw [hlhs_u0, hexpand t0, hexpand t1, hexpand t2]
        have ⟨_, hA, hB, hC, hD⟩ := htrig
        linear_combination -(T e₁ e₁ e₁) * hA - (T e₁ e₁ e₂) * hB -
          (T e₁ e₂ e₂) * hC - (T e₂ e₂ e₂) * hD
      rw [hcomb]
      have hw0_nn : 0 ≤ w0 := by positivity
      have hw1_nn : 0 ≤ w1 := by positivity
      have hw2_nn : 0 ≤ w2 := by positivity
      have hb0 := hdiag (vfn t0) (hv_norm t0)
      have hb1 := hdiag (vfn t1) (hv_norm t1)
      have hb2 := hdiag (vfn t2) (hv_norm t2)
      have hsum1 : w0 + w1 + w2 = 1 := htrig.1
      have htri01 := abs_add_le (w0 * T (vfn t0) (vfn t0) (vfn t0))
        (w1 * T (vfn t1) (vfn t1) (vfn t1))
      calc |w0 * T (vfn t0) (vfn t0) (vfn t0) + w1 * T (vfn t1) (vfn t1) (vfn t1) +
              w2 * T (vfn t2) (vfn t2) (vfn t2)|
          ≤ |w0 * T (vfn t0) (vfn t0) (vfn t0) + w1 * T (vfn t1) (vfn t1) (vfn t1)| +
              |w2 * T (vfn t2) (vfn t2) (vfn t2)| := abs_add_le _ _
        _ ≤ |w0 * T (vfn t0) (vfn t0) (vfn t0)| + |w1 * T (vfn t1) (vfn t1) (vfn t1)| +
              |w2 * T (vfn t2) (vfn t2) (vfn t2)| := by linarith
        _ = w0 * |T (vfn t0) (vfn t0) (vfn t0)| + w1 * |T (vfn t1) (vfn t1) (vfn t1)| +
              w2 * |T (vfn t2) (vfn t2) (vfn t2)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw0_nn, abs_of_nonneg hw1_nn,
              abs_of_nonneg hw2_nn]
        _ ≤ w0 * L + w1 * L + w2 * L := by
            gcongr
        _ = L := by rw [← add_mul, ← add_mul, hsum1, one_mul]
  have hscale : T d d u = ‖d‖ ^ 2 * ‖u‖ * T e₁ e₁ u₀ := by
    have hd' : d = ‖d‖ • e₁ := by simp [e₁, smul_smul, mul_inv_cancel₀ (ne_of_gt hdp)]
    have hu' : u = ‖u‖ • u₀ := by simp [u₀, smul_smul, mul_inv_cancel₀ (ne_of_gt hup)]
    conv_lhs => rw [hd', hu']
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hscale, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg ‖d‖) (norm_nonneg u))]
  nlinarith [mul_nonneg (sq_nonneg ‖d‖) (norm_nonneg u)]

private lemma norm_le_of_inner_le {n : ℕ} (v : E n) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ u : E n, ‖u‖ ≤ 1 → |⟪v, u⟫_ℝ| ≤ C) : ‖v‖ ≤ C := by
  by_cases hv : v = 0
  · subst hv; simpa
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu : ‖‖v‖⁻¹ • v‖ ≤ 1 := by simp [norm_smul, inv_mul_cancel₀ (ne_of_gt hpos)]
    have h1 := h (‖v‖⁻¹ • v) hu
    rw [inner_smul_right, real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)] at h1
    have h2 : ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ := by field_simp [ne_of_gt hpos]
    linarith

private lemma grad_lip_and_taylor2 {n m : ℕ} (a : Fin m → E n → ℝ)
    (ha_cont : ∀ i, Continuous (a i)) (w : E n → ℝ) (L₁ L₂ : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hw : ThriceDifferentiable w) (hlip1 : HasLipDerivOnDir 1 L₁ w (feasibleSet a))
    (hlip2 : HasLipDerivOnDir 2 L₂ w (feasibleSet a)) (x xp : E n)
    (hseg : segment ℝ x xp ⊆ feasibleSet a) :
    ‖gradient w x - gradient w xp‖ ≤ L₁ * ‖xp - x‖ ∧
      ‖gradient w x + hess w x (xp - x) - gradient w xp‖ ≤ L₂ / 2 * ‖xp - x‖ ^ 2 := by
  set d : E n := xp - x
  have hseg_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • d ∈ feasibleSet a := by
    intro t ht
    apply hseg
    refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
    simp only [d, sub_smul, one_smul, smul_sub]
    abel
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • d) d t := fun t => by
    simpa using (hasDerivAt_const t x).fun_add ((hasDerivAt_id t).smul_const d)
  have h1 : ‖gradient w x - gradient w xp‖ ≤ L₁ * ‖d‖ := by
    apply norm_le_of_inner_le _ _ (by positivity)
    intro u hu
    let φ : ℝ → ℝ := fun t => ⟪gradient w (x + t • d), u⟫_ℝ
    have hφd : ∀ t : ℝ, HasDerivAt φ (fderiv ℝ (fderiv ℝ w) (x + t • d) d u) t := by
      intro t
      have heq : φ = fun s => fderiv ℝ w (x + s • d) u := by
        funext s; exact inner_gradient_eq_fderiv w (x + s • d) u
      rw [heq]
      simpa [Function.comp_def] using
        (hasFDerivAt_eval_fderiv w hw.2.1 (x + t • d) u).comp_hasDerivAt t (hline t)
    have hφb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |fderiv ℝ (fderiv ℝ w) (x + t • d) d u| ≤ L₁ * ‖d‖ := by
      intro t ht
      have hdb := fun v hv => (dir_bounds_at a ha_cont w L₁ L₂ hL₁ hL₂ hw hlip1 hlip2
        (x + t • d) (hseg_pt t ht) v hv).1
      have hbb := symm_bilinear_bound (fderiv ℝ (fderiv ℝ w) (x + t • d)) L₁ (le_of_lt hL₁)
        (snd_fderiv_symm w hw.1 hw.2.1 (x + t • d)) hdb d u
      have : L₁ * ‖d‖ * ‖u‖ ≤ L₁ * ‖d‖ * 1 :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      linarith
    let B : ℝ → ℝ := fun t => L₁ * ‖d‖ * t
    have hB : ∀ t : ℝ, HasDerivAt B (L₁ * ‖d‖) t := fun t => by
      simpa using (hasDerivAt_id t).const_mul (L₁ * ‖d‖)
    have hmono1 : MonotoneOn (fun t => B t - (φ t - φ 0)) (Set.Icc 0 1) := by
      have hd_all : ∀ t : ℝ, HasDerivAt (fun s => B s - (φ s - φ 0))
          (L₁ * ‖d‖ - fderiv ℝ (fderiv ℝ w) (x + t • d) d u) t := fun t => by
        simpa using (hB t).fun_sub ((hφd t).fun_sub (hasDerivAt_const t (φ 0)))
      have hdiff : Differentiable ℝ (fun s => B s - (φ s - φ 0)) := fun t => (hd_all t).differentiableAt
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        hdiff.continuous.continuousOn hdiff.differentiableOn
      intro t ht
      rw [(hd_all t).deriv]
      linarith [(abs_le.mp (hφb t (interior_subset ht))).2]
    have hmono2 : MonotoneOn (fun t => B t + (φ t - φ 0)) (Set.Icc 0 1) := by
      have hd_all : ∀ t : ℝ, HasDerivAt (fun s => B s + (φ s - φ 0))
          (L₁ * ‖d‖ + fderiv ℝ (fderiv ℝ w) (x + t • d) d u) t := fun t => by
        simpa using (hB t).fun_add ((hφd t).fun_sub (hasDerivAt_const t (φ 0)))
      have hdiff : Differentiable ℝ (fun s => B s + (φ s - φ 0)) := fun t => (hd_all t).differentiableAt
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        hdiff.continuous.continuousOn hdiff.differentiableOn
      intro t ht
      rw [(hd_all t).deriv]
      linarith [(abs_le.mp (hφb t (interior_subset ht))).1]
    have ha := hmono1 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
    have hb := hmono2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
    dsimp only [B] at ha hb
    have heq_inner : ⟪gradient w x - gradient w xp, u⟫_ℝ = -(φ 1 - φ 0) := by
      simp only [φ, inner_sub_left, zero_smul, add_zero, one_smul, d, add_sub_cancel]
      ring
    rw [heq_inner, abs_neg]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : ‖gradient w x + hess w x d - gradient w xp‖ ≤ L₂ / 2 * ‖d‖ ^ 2 := by
    apply norm_le_of_inner_le _ _ (by positivity)
    intro u hu
    let φ : ℝ → ℝ := fun t => ⟪gradient w (x + t • d), u⟫_ℝ
    let φ' : ℝ → ℝ := fun t => fderiv ℝ (fderiv ℝ w) (x + t • d) d u
    have hφd : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
      intro t
      have heq : φ = fun s => fderiv ℝ w (x + s • d) u := by
        funext s; exact inner_gradient_eq_fderiv w (x + s • d) u
      rw [heq]
      simpa [φ', Function.comp_def] using
        (hasFDerivAt_eval_fderiv w hw.2.1 (x + t • d) u).comp_hasDerivAt t (hline t)
    have hφ'd : ∀ t : ℝ, HasDerivAt φ' (fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (x + t • d) d d u) t := by
      intro t
      simpa [φ', Function.comp_def] using
        (hasFDerivAt_eval_snd_fderiv w hw (x + t • d) d u).comp_hasDerivAt t (hline t)
    have hφ''b : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (x + t • d) d d u| ≤ L₂ * ‖d‖ ^ 2 := by
      intro t ht
      have hdb := fun v hv => (dir_bounds_at a ha_cont w L₁ L₂ hL₁ hL₂ hw hlip1 hlip2
        (x + t • d) (hseg_pt t ht) v hv).2
      have htb := symm_trilinear_bound (fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (x + t • d)) L₂
        (le_of_lt hL₂) (thd_fderiv_symm_12 w hw (x + t • d))
        (thd_fderiv_symm_23 w hw (x + t • d)) hdb d u
      have : L₂ * ‖d‖ ^ 2 * ‖u‖ ≤ L₂ * ‖d‖ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      linarith
    have hφ'lip : ∀ t ∈ Set.Icc (0 : ℝ) 1, |φ' t - φ' 0| ≤ L₂ * ‖d‖ ^ 2 * t := by
      intro t ht
      let B1 : ℝ → ℝ := fun s => L₂ * ‖d‖ ^ 2 * s
      have hB1 : ∀ s : ℝ, HasDerivAt B1 (L₂ * ‖d‖ ^ 2) s := fun s => by
        simpa using (hasDerivAt_id s).const_mul (L₂ * ‖d‖ ^ 2)
      have hm1 : MonotoneOn (fun s => B1 s - (φ' s - φ' 0)) (Set.Icc 0 t) := by
        have hd_all : ∀ s : ℝ, HasDerivAt (fun r => B1 r - (φ' r - φ' 0))
            (L₂ * ‖d‖ ^ 2 - fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (x + s • d) d d u) s := fun s => by
          simpa using (hB1 s).fun_sub ((hφ'd s).fun_sub (hasDerivAt_const s (φ' 0)))
        have hdiff : Differentiable ℝ (fun r => B1 r - (φ' r - φ' 0)) := fun s => (hd_all s).differentiableAt
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          hdiff.continuous.continuousOn hdiff.differentiableOn
        intro s hs
        have hs' : s ∈ Set.Icc (0 : ℝ) 1 := (Set.Icc_subset_Icc_right ht.2) (interior_subset hs)
        rw [(hd_all s).deriv]
        linarith [(abs_le.mp (hφ''b s hs')).2]
      have hm2 : MonotoneOn (fun s => B1 s + (φ' s - φ' 0)) (Set.Icc 0 t) := by
        have hd_all : ∀ s : ℝ, HasDerivAt (fun r => B1 r + (φ' r - φ' 0))
            (L₂ * ‖d‖ ^ 2 + fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (x + s • d) d d u) s := fun s => by
          simpa using (hB1 s).fun_add ((hφ'd s).fun_sub (hasDerivAt_const s (φ' 0)))
        have hdiff : Differentiable ℝ (fun r => B1 r + (φ' r - φ' 0)) := fun s => (hd_all s).differentiableAt
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          hdiff.continuous.continuousOn hdiff.differentiableOn
        intro s hs
        have hs' : s ∈ Set.Icc (0 : ℝ) 1 := (Set.Icc_subset_Icc_right ht.2) (interior_subset hs)
        rw [(hd_all s).deriv]
        linarith [(abs_le.mp (hφ''b s hs')).1]
      have ha := hm1 (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
      have hb := hm2 (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1) ht.1
      dsimp only [B1] at ha hb
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    let R : ℝ → ℝ := fun t => φ 0 + t * φ' 0 - φ t
    let B2 : ℝ → ℝ := fun t => L₂ * ‖d‖ ^ 2 * (t ^ 2 / 2)
    have hRd : ∀ t : ℝ, HasDerivAt R (φ' 0 - φ' t) t := fun t => by
      have h0 : HasDerivAt (fun s : ℝ => φ 0 + s * φ' 0) (0 + 1 * φ' 0) t :=
        (hasDerivAt_const t (φ 0)).add ((hasDerivAt_id t).mul_const (φ' 0))
      simpa [R] using h0.fun_sub (hφd t)
    have hB2 : ∀ t : ℝ, HasDerivAt B2 (L₂ * ‖d‖ ^ 2 * t) t := fun t => by
      have h0 : HasDerivAt (fun s : ℝ => L₂ * ‖d‖ ^ 2 * (s ^ 2 / 2))
          (L₂ * ‖d‖ ^ 2 * (2 * t / 2)) t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2).const_mul (L₂ * ‖d‖ ^ 2)
      convert h0 using 1; ring
    have hm1 : MonotoneOn (fun t => B2 t - R t) (Set.Icc 0 1) := by
      have hd_all : ∀ t : ℝ, HasDerivAt (fun s => B2 s - R s) (L₂ * ‖d‖ ^ 2 * t - (φ' 0 - φ' t)) t :=
        fun t => (hB2 t).fun_sub (hRd t)
      have hdiff : Differentiable ℝ (fun s => B2 s - R s) := fun t => (hd_all t).differentiableAt
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        hdiff.continuous.continuousOn hdiff.differentiableOn
      intro t ht
      rw [(hd_all t).deriv]
      have h := hφ'lip t (interior_subset ht)
      rw [abs_sub_comm] at h
      linarith [(abs_le.mp h).2]
    have hm2 : MonotoneOn (fun t => B2 t + R t) (Set.Icc 0 1) := by
      have hd_all : ∀ t : ℝ, HasDerivAt (fun s => B2 s + R s) (L₂ * ‖d‖ ^ 2 * t + (φ' 0 - φ' t)) t :=
        fun t => (hB2 t).fun_add (hRd t)
      have hdiff : Differentiable ℝ (fun s => B2 s + R s) := fun t => (hd_all t).differentiableAt
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        hdiff.continuous.continuousOn hdiff.differentiableOn
      intro t ht
      rw [(hd_all t).deriv]
      have h := hφ'lip t (interior_subset ht)
      rw [abs_sub_comm] at h
      linarith [(abs_le.mp h).1]
    have ha := hm1 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
    have hb := hm2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
    dsimp only [B2, R] at ha hb
    have hR1 : R 1 = ⟪gradient w x + hess w x d - gradient w xp, u⟫_ℝ := by
      simp only [R, φ, φ', zero_smul, add_zero, one_mul, one_smul, d, add_sub_cancel,
        inner_sub_left, inner_add_left, inner_hess_eq_snd_fderiv w hw.2.1 x d u]
    rw [← hR1]
    have hRbound : |R 1| ≤ L₂ * ‖d‖ ^ 2 * (1 ^ 2 / 2) := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  exact ⟨h1, h2⟩

private lemma gradLag_eq {n m : ℕ} (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (hf : Differentiable ℝ f) (ha : ∀ i, Differentiable ℝ (a i)) (x : E n) (y : Fin m → ℝ) :
    gradLag f a x y = gradient f x - ∑ i, y i • gradient (a i) x := by
  unfold gradLag
  have h1 : HasFDerivAt (fun z => lagrangian f a z y)
      (fderiv ℝ f x - ∑ i, y i • fderiv ℝ (a i) x) x := by
    unfold lagrangian
    have hsum : HasFDerivAt (fun z => ∑ i, y i * a i z) (∑ i, y i • fderiv ℝ (a i) x) x :=
      HasFDerivAt.fun_sum (fun i _ => (ha i x).hasFDerivAt.const_mul (y i))
    exact (hf x).hasFDerivAt.sub hsum
  have hfd : fderiv ℝ (fun z => lagrangian f a z y) x =
      fderiv ℝ f x - ∑ i, y i • fderiv ℝ (a i) x := h1.fderiv
  change (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ (fun z => lagrangian f a z y) x) = _
  rw [hfd, map_sub, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

private lemma hessLag_eq {n m : ℕ} (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (hf : ThriceDifferentiable f) (ha : ∀ i, ThriceDifferentiable (a i))
    (x d : E n) (y : Fin m → ℝ) :
    hessLag f a x y d = hess f x d - ∑ i, y i • hess (a i) x d := by
  unfold hessLag hess
  have hfun : gradient (fun z => lagrangian f a z y) =
      fun z => gradient f z - ∑ i, y i • gradient (a i) z := by
    funext z
    exact gradLag_eq f a hf.1 (fun i => (ha i).1) z y
  rw [hfun]
  have h1 : HasFDerivAt (fun z => gradient f z - ∑ i, y i • gradient (a i) z)
      (fderiv ℝ (gradient f) x - ∑ i, y i • fderiv ℝ (gradient (a i)) x) x := by
    have hsum : HasFDerivAt (fun z => ∑ i, y i • gradient (a i) z)
        (∑ i, y i • fderiv ℝ (gradient (a i)) x) x :=
      HasFDerivAt.fun_sum (fun i _ => (differentiable_gradient (a i) (ha i).2.1 x).hasFDerivAt.const_smul (y i))
    exact (differentiable_gradient f hf.2.1 x).hasFDerivAt.sub hsum
  rw [h1.fderiv]
  simp

theorem solution {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (L₁ L₂ : ℝ) (x xp : E n) (y yp : Fin m → ℝ) (hA1 : Assumption1 f a L₁ L₂)
    (hseg : segment ℝ x xp ⊆ feasibleSet a) (hy : ∀ i, y i ≠ 0) :
    ‖gradLag f a x y + hessLag f a x y (xp - x) - jacT a x (yp - y) - gradLag f a xp yp‖ ≤
      L₁ * norm2 y * ‖xp - x‖ * norm2 (fun i => (yp i - y i) / y i) +
        L₂ / 2 * (norm1 y + 1) * ‖xp - x‖ ^ 2 := by
  have ha_cont : ∀ i, Continuous (a i) := fun i => (hA1.2.2.2.1 i).1.continuous
  have hf_b := grad_lip_and_taylor2 a ha_cont f L₁ L₂ hA1.1 hA1.2.1 hA1.2.2.1
    hA1.2.2.2.2.1 hA1.2.2.2.2.2.1 x xp hseg
  have ha_b : ∀ i, ‖gradient (a i) x - gradient (a i) xp‖ ≤ L₁ * ‖xp - x‖ ∧
      ‖gradient (a i) x + hess (a i) x (xp - x) - gradient (a i) xp‖ ≤ L₂ / 2 * ‖xp - x‖ ^ 2 :=
    fun i => grad_lip_and_taylor2 a ha_cont (a i) L₁ L₂ hA1.1 hA1.2.1 (hA1.2.2.2.1 i)
      (hA1.2.2.2.2.2.2 i).1 (hA1.2.2.2.2.2.2 i).2 x xp hseg
  set d : E n := xp - x
  have hdecomp :
      gradLag f a x y + hessLag f a x y d - jacT a x (yp - y) - gradLag f a xp yp =
        (gradient f x + hess f x d - gradient f xp) -
        ∑ i, (y i • (gradient (a i) x + hess (a i) x d - gradient (a i) xp) +
          (yp i - y i) • (gradient (a i) x - gradient (a i) xp)) := by
    rw [gradLag_eq f a hA1.2.2.1.1 (fun i => (hA1.2.2.2.1 i).1) x y,
      hessLag_eq f a hA1.2.2.1 hA1.2.2.2.1 x d y,
      gradLag_eq f a hA1.2.2.1.1 (fun i => (hA1.2.2.2.1 i).1) xp yp]
    unfold jacT
    simp only [Pi.sub_apply, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sub_smul]
    abel
  rw [hdecomp]
  have htri1 : ‖(gradient f x + hess f x d - gradient f xp) -
        ∑ i, (y i • (gradient (a i) x + hess (a i) x d - gradient (a i) xp) +
          (yp i - y i) • (gradient (a i) x - gradient (a i) xp))‖ ≤
      ‖gradient f x + hess f x d - gradient f xp‖ +
      ∑ i, (|y i| * ‖gradient (a i) x + hess (a i) x d - gradient (a i) xp‖ +
        |yp i - y i| * ‖gradient (a i) x - gradient (a i) xp‖) := by
    calc ‖(gradient f x + hess f x d - gradient f xp) -
          ∑ i, (y i • (gradient (a i) x + hess (a i) x d - gradient (a i) xp) +
            (yp i - y i) • (gradient (a i) x - gradient (a i) xp))‖
        ≤ ‖gradient f x + hess f x d - gradient f xp‖ +
          ‖∑ i, (y i • (gradient (a i) x + hess (a i) x d - gradient (a i) xp) +
            (yp i - y i) • (gradient (a i) x - gradient (a i) xp))‖ := norm_sub_le _ _
      _ ≤ ‖gradient f x + hess f x d - gradient f xp‖ +
          ∑ i, ‖y i • (gradient (a i) x + hess (a i) x d - gradient (a i) xp) +
            (yp i - y i) • (gradient (a i) x - gradient (a i) xp)‖ := by
            gcongr; exact norm_sum_le _ _
      _ ≤ ‖gradient f x + hess f x d - gradient f xp‖ +
          ∑ i, (|y i| * ‖gradient (a i) x + hess (a i) x d - gradient (a i) xp‖ +
            |yp i - y i| * ‖gradient (a i) x - gradient (a i) xp‖) := by
            gcongr with i
            calc ‖y i • (gradient (a i) x + hess (a i) x d - gradient (a i) xp) +
                  (yp i - y i) • (gradient (a i) x - gradient (a i) xp)‖
                ≤ ‖y i • (gradient (a i) x + hess (a i) x d - gradient (a i) xp)‖ +
                  ‖(yp i - y i) • (gradient (a i) x - gradient (a i) xp)‖ := norm_add_le _ _
              _ = |y i| * ‖gradient (a i) x + hess (a i) x d - gradient (a i) xp‖ +
                  |yp i - y i| * ‖gradient (a i) x - gradient (a i) xp‖ := by
                    simp [norm_smul, Real.norm_eq_abs]
  have hsum_bound : ∑ i, (|y i| * ‖gradient (a i) x + hess (a i) x d - gradient (a i) xp‖ +
        |yp i - y i| * ‖gradient (a i) x - gradient (a i) xp‖) ≤
      L₂ / 2 * norm1 y * ‖d‖ ^ 2 + L₁ * (∑ i, |yp i - y i|) * ‖d‖ := by
    calc ∑ i, (|y i| * ‖gradient (a i) x + hess (a i) x d - gradient (a i) xp‖ +
          |yp i - y i| * ‖gradient (a i) x - gradient (a i) xp‖)
        ≤ ∑ i, (|y i| * (L₂ / 2 * ‖d‖ ^ 2) + |yp i - y i| * (L₁ * ‖d‖)) := by
            apply Finset.sum_le_sum
            intro i _
            exact add_le_add
              (mul_le_mul_of_nonneg_left (ha_b i).2 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (ha_b i).1 (abs_nonneg _))
      _ = L₂ / 2 * norm1 y * ‖d‖ ^ 2 + L₁ * (∑ i, |yp i - y i|) * ‖d‖ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
            unfold norm1
            ring
  have hcs : ∑ i, |yp i - y i| ≤ norm2 y * norm2 (fun i => (yp i - y i) / y i) := by
    have heq : ∑ i, |yp i - y i| = ∑ i, |y i| * |(yp i - y i) / y i| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← abs_mul, mul_div_cancel₀ _ (hy i)]
    rw [heq]
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |y i|)
      (fun i => |(yp i - y i) / y i|)
    simpa [norm2, sq_abs] using h1
  have hL1d : 0 ≤ L₁ * ‖d‖ := by positivity [hA1.1]
  have hdy : L₁ * (∑ i, |yp i - y i|) * ‖d‖ ≤
      L₁ * norm2 y * ‖d‖ * norm2 (fun i => (yp i - y i) / y i) := by
    have h1 : (∑ i, |yp i - y i|) * (L₁ * ‖d‖) ≤
        (norm2 y * norm2 (fun i => (yp i - y i) / y i)) * (L₁ * ‖d‖) :=
      mul_le_mul_of_nonneg_right hcs hL1d
    linarith
  linarith [hf_b.2]
