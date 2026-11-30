-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.lossP_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:38:11.221385+00:00
-- url     : https://prove2.me/submissions/631e253b-7cf8-4af8-974e-57d75dcb5728

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Theorems.hex_c6.hex_76.Thm_Formalism_MainNotions_BridgeLemma_one_le_foldr_max

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge
variable {k r : ℕ} (b : ℝ) (m : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (γ : MatKR k r) (p : Point ℂ (r + 1))
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (hb : 1 ≤ b) {C C₂ : ℝ} (hC : 0 ≤ C) (h : C ≤ C₂) :
    lossP b C m z z' γ p ≤ lossP b C₂ m z z' γ p := by
  unfold lossP
  have h2 := one_le_foldr_max ((ptBlockEnds p).map fun l => max 1 ‖DminN z z' γ l‖⁻¹)
  have h1 : 1 ≤ b ^ (C * (m : ℝ)) := Real.one_le_rpow hb (by positivity)
  have h3 : b ^ (C * (m : ℝ)) ≤ b ^ (C₂ * (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hb (mul_le_mul_of_nonneg_right h (by positivity))
  set Fm := ((ptBlockEnds p).map fun l => max 1 ‖DminN z z' γ l‖⁻¹).foldr max 1 with hF
  have h4 : b ^ (C * (m : ℝ)) * Fm ≤ b ^ (C₂ * (m : ℝ)) * Fm := mul_le_mul_of_nonneg_right h3 (by linarith)
  have h5 : 1 ≤ b ^ (C₂ * (m : ℝ)) * Fm := by nlinarith
  calc (b ^ (C * (m : ℝ)) * Fm) ^ (C * (r : ℝ) ^ 3) ≤ (b ^ (C₂ * (m : ℝ)) * Fm) ^ (C * (r : ℝ) ^ 3) :=
        Real.rpow_le_rpow (by nlinarith) h4 (by positivity)
    _ ≤ (b ^ (C₂ * (m : ℝ)) * Fm) ^ (C₂ * (r : ℝ) ^ 3) :=
        Real.rpow_le_rpow_of_exponent_le h5 (mul_le_mul_of_nonneg_right h (by positivity))
end Formalism.MainNotions.BridgeLemma
