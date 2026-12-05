-- Prove2me | solution 1 for JHolomorphic.hasDerivAt_dbarJ_add_smul_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T10:47:30.315818+00:00
-- url     : https://prove2.me/submissions/19b0bab1-1eff-4e93-bc33-83c105197a34

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Theorems.hex_58.hex_0d.Thm_JHolomorphic_hasDerivAt_dbarJ_add_smul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric



namespace JHolomorphic

open Metric Filter Topology
open scoped ContDiff

theorem hasDerivAt_dbarJ_add_smul_fderiv_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (U : Set ℂ) (hU : IsOpen U) (u : ℂ → E) (hu : ContDiffOn ℝ 2 u U)
    (hJ : ∀ z ∈ U, DifferentiableAt ℝ J (u z))
    (hJJ : ∀ z ∈ U, (J (u z)).comp (J (u z)) = -ContinuousLinearMap.id ℝ E)
    (hhol : IsJHolomorphicOn J U u) (v : ℂ → ℂ) (hv : ∀ z ∈ U, DifferentiableAt ℝ v z)
    (z : ℂ) (hz : z ∈ U) :
    HasDerivAt (fun τ : ℝ => dbarJ J (u + τ • fun w => fderiv ℝ u w (v w)) z)
      (fderiv ℝ u z (fderiv ℝ v z 1 + Complex.I * fderiv ℝ v z Complex.I)) 0 := by
  have hUz : U ∈ 𝓝 z := hU.mem_nhds hz
  have hcz : ContDiffAt ℝ 2 u z := hu.contDiffAt hUz
  have hdu : DifferentiableAt ℝ u z := hcz.differentiableAt (by norm_num)
  have hfd1 : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by norm_num)
  have hDdiff : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hfd1.contDiffAt hUz).differentiableAt (by norm_num)
  set D2 := fderiv ℝ (fderiv ℝ u) z with hD2
  set Du := fderiv ℝ u z with hDu
  have hsymm : ∀ a b, D2 a b = D2 b a := by
    have := hcz.isSymmSndFDerivAt (by simp)
    intro a b; exact this a b
  -- the vector field ξ
  set ξ : ℂ → E := fun w => fderiv ℝ u w (v w) with hξdef
  have hξ : HasFDerivAt ξ (Du.comp (fderiv ℝ v z) + D2.flip (v z)) z :=
    HasFDerivAt.clm_apply hDdiff.hasFDerivAt (hv z hz).hasFDerivAt
  have hlin := hasDerivAt_dbarJ_add_smul J u ξ z hdu hξ.differentiableAt (hJ z hz)
  refine hlin.congr_deriv ?_
  rw [hξ.fderiv]
  -- complex linearity of Du
  have hh := (hhol z hz).2
  simp only [dbarJ] at hh
  have hJ2 : ∀ w, J (u z) (J (u z) w) = -w := by
    intro w
    have := congrArg (fun L : E →L[ℝ] E => L w) (hJJ z hz)
    simpa using this
  have hut : J (u z) (Du 1) = Du Complex.I := by
    have h1 : Du 1 = -J (u z) (Du Complex.I) := eq_neg_of_add_eq_zero_left hh
    rw [h1, map_neg, hJ2, neg_neg]
  have hus : J (u z) (Du Complex.I) = -Du 1 := by
    exact eq_neg_of_add_eq_zero_right hh
  have hdec : ∀ b : ℂ, Du b = b.re • Du 1 + b.im • Du Complex.I := by
    intro b
    conv_lhs => rw [show b = b.re • (1 : ℂ) + b.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  have hDuI : ∀ a : ℂ, Du (Complex.I * a) = J (u z) (Du a) := by
    intro a
    rw [hdec (Complex.I * a), hdec a, map_add, map_smul, map_smul, hut, hus]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, zero_add, neg_smul, smul_neg]
    abel
  -- differentiate the Cauchy–Riemann equation in the direction v z
  set g : ℂ → E := fun w => fderiv ℝ u w 1 + J (u w) (fderiv ℝ u w Complex.I) with hg
  have hJu : HasFDerivAt (fun w => J (u w)) ((fderiv ℝ J (u z)).comp Du) z :=
    (hJ z hz).hasFDerivAt.comp z hdu.hasFDerivAt
  have hgd : HasFDerivAt g (D2.flip 1 +
      ((J (u z)).comp (D2.flip Complex.I) + ((fderiv ℝ J (u z)).comp Du).flip (Du Complex.I))) z := by
    have h1 : HasFDerivAt (fun w => fderiv ℝ u w 1) (D2.flip 1) z := by
      have := HasFDerivAt.clm_apply hDdiff.hasFDerivAt (hasFDerivAt_const (1 : ℂ) z)
      simpa using this
    have h2 : HasFDerivAt (fun w => fderiv ℝ u w Complex.I) (D2.flip Complex.I) z := by
      have := HasFDerivAt.clm_apply hDdiff.hasFDerivAt (hasFDerivAt_const Complex.I z)
      simpa using this
    exact h1.add (HasFDerivAt.clm_apply hJu h2)
  have hg0 : g =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hUz] with w hw
    exact (hhol w hw).2
  have hgz : HasFDerivAt g (0 : ℂ →L[ℝ] E) z :=
    (hasFDerivAt_const (0 : E) z).congr_of_eventuallyEq hg0
  have hzero := congrArg (fun L : ℂ →L[ℝ] E => L (v z)) (hgd.unique hgz)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.zero_apply] at hzero
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, map_add, hDuI]
  rw [hsymm 1 (v z), hsymm Complex.I (v z)]
  have : D2 (v z) 1 + J (u z) (D2 (v z) Complex.I) + (fderiv ℝ J (u z) (Du (v z))) (Du Complex.I)
      = 0 := by rw [← hzero]; abel
  exact sub_eq_zero.mp (by rw [← this]; abel)

end JHolomorphic

open JHolomorphic

open Metric Filter Topology
open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] E) (U : Set ℂ) (hU : IsOpen U) (u : ℂ → E) (hu : ContDiffOn ℝ 2 u U)
    (hJ : ∀ z ∈ U, DifferentiableAt ℝ J (u z))
    (hJJ : ∀ z ∈ U, (J (u z)).comp (J (u z)) = -ContinuousLinearMap.id ℝ E)
    (hhol : IsJHolomorphicOn J U u) (v : ℂ → ℂ) (hv : ∀ z ∈ U, DifferentiableAt ℝ v z)
    (z : ℂ) (hz : z ∈ U) :
    HasDerivAt (fun τ : ℝ => dbarJ J (u + τ • fun w => fderiv ℝ u w (v w)) z)
      (fderiv ℝ u z (fderiv ℝ v z 1 + Complex.I * fderiv ℝ v z Complex.I)) 0 :=
  hasDerivAt_dbarJ_add_smul_fderiv_aux J U hU u hu hJ hJJ hhol v hv z hz
