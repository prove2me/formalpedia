-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.OneDim.gau_le_far
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:18:25.22964+00:00
-- url     : https://prove2.me/submissions/adf567a6-6692-4031-8819-5616cf9b009f

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_09.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProfileIntegrable
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval GlobalTheory.CompanionTheory.Parseval.OneDim
open GlobalTheory.CompanionTheory.Parseval
namespace GlobalTheory.CompanionTheory.Parseval.OneDim
theorem _root_.solution {ε l ζ : ℝ} (hε : 0 < ε) (hl : l ≠ 0) (h : |l| / 2 ≤ |ζ|) :
    gau ε ζ ≤ 1 / |l| := by
  have hlp : 0 < |l| := abs_pos.2 hl
  set x := |l| / ε with hx
  have hxp : 0 < x := by positivity
  have hpi := Real.pi_gt_three
  set u := Real.pi * x ^ 2 / 4 with hu
  have h1 : x ≤ Real.exp u := by
    have := Real.add_one_le_exp u
    have hx2 : 3 * x ^ 2 / 4 ≤ u := by
      rw [hu]
      have : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith
    nlinarith [sq_nonneg (x - 1), sq_nonneg x]
  have h2 : Real.exp (-u) ≤ x⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hxp h1
  have h3 : -Real.pi * ζ ^ 2 / ε ^ 2 ≤ -u := by
    have hz : |l| ^ 2 / 4 ≤ ζ ^ 2 := by
      rw [← sq_abs ζ]
      nlinarith
    have hux : u = Real.pi * (|l| ^ 2 / 4) / ε ^ 2 := by
      rw [hu, hx]; field_simp
    rw [hux, neg_mul, neg_div, neg_le_neg_iff]
    gcongr
  have h4 : Real.exp (-Real.pi * ζ ^ 2 / ε ^ 2) ≤ x⁻¹ := (Real.exp_le_exp.2 h3).trans h2
  unfold gau
  calc ε⁻¹ * Real.exp (-Real.pi * ζ ^ 2 / ε ^ 2) ≤ ε⁻¹ * x⁻¹ := by gcongr
    _ = 1 / |l| := by rw [hx]; field_simp
end GlobalTheory.CompanionTheory.Parseval.OneDim
