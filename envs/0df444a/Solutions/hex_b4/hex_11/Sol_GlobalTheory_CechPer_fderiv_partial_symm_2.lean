-- Prove2me | solution 2 for GlobalTheory.CechPer.fderiv_partial_symm
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:29:47.090877+00:00
-- url     : https://prove2.me/submissions/f9e4e40a-65f8-44df-9c3e-f49d21c2c724

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_c9.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamDerivativeEqZeroOfSymmetricFrameStatement
import Definitions.hex_86.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerDifferentialsFreeCoordinateFormsAbelianStatement
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfValEqZeroStatement
import Definitions.hex_83.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedAlgebraicFormFderivUniformised
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
open Filter Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CechPer
theorem solution {g : ℕ} {s : Set (Fin g → ℂ)} (hs : IsOpen s) {h : (Fin g → ℂ) → ℂ}
    (hh : DifferentiableOn ℂ h s) {k : Fin g → (Fin g → ℂ) → ℂ} (hk : ∀ a, DifferentiableOn ℂ (k a) s)
    (e : ∀ a, ∀ z ∈ s, fderiv ℂ h z (Pi.single a 1) = k a z) (a b : Fin g) {z : Fin g → ℂ} (hz : z ∈ s) :
    fderiv ℂ (k b) z (Pi.single a 1) = fderiv ℂ (k a) z (Pi.single b 1) := by
  have hzn : s ∈ 𝓝 z := hs.mem_nhds hz
  let G : (Fin g → ℂ) → (Fin g → ℂ) →L[ℂ] ℂ := fun w =>
    ∑ c, k c w • (ContinuousLinearMap.proj c : (Fin g → ℂ) →L[ℂ] ℂ)
  have hFG : fderiv ℂ h =ᶠ[𝓝 z] G := by
    filter_upwards [hzn] with w hw
    ext1 v
    conv_lhs => rw [pi_eq_sum_univ v]
    simp only [G, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← e c w hw, mul_comm]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  have hGd : DifferentiableAt ℂ G z := by
    apply DifferentiableAt.fun_sum
    intro c _
    exact ((hk c).differentiableAt hzn).smul_const _
  have hf' : HasFDerivAt (fderiv ℂ h) (fderiv ℂ G z) z :=
    hGd.hasFDerivAt.congr_of_eventuallyEq hFG
  have hev : ∀ᶠ y in 𝓝 z, HasFDerivAt h (fderiv ℂ h y) y := by
    filter_upwards [hzn] with y hy
    exact (hh.differentiableAt (hs.mem_nhds hy)).hasFDerivAt
  have hsym := second_derivative_symmetric_of_eventually hev hf'
  have key : ∀ c u, fderiv ℂ (k c) z u = fderiv ℂ G z u (Pi.single c 1) := by
    intro c u
    have ev : k c =ᶠ[𝓝 z] fun w => fderiv ℂ h w (Pi.single c 1) := by
      filter_upwards [hzn] with w hw
      exact (e c w hw).symm
    rw [ev.fderiv_eq]
    have hc : HasFDerivAt (fun w => fderiv ℂ h w (Pi.single c 1))
        ((ContinuousLinearMap.apply ℂ ℂ (Pi.single c (1 : ℂ))).comp (fderiv ℂ G z)) z :=
      by
        have := (ContinuousLinearMap.apply ℂ ℂ (Pi.single c (1 : ℂ))).hasFDerivAt.comp z hf'
        exact this
    rw [hc.fderiv]
    rfl
  rw [key, key]
  exact hsym _ _
