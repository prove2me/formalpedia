-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.constant_bound_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:27:21.724103+00:00
-- url     : https://prove2.me/submissions/eb5fd863-1df2-4e55-8ec0-a90469c46d16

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
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Theorems.hex_46.hex_62.Thm_Formalism_MainNotions_BridgeLemma_one_le_scale_base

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
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.Cnt MeasureTheory
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 C1 C C₂ : ℝ) (h : C ≤ C₂)
    (hA : VanishingOnXAndXPlusBranching.Conclusion1 D large₂ C' Cl Cg cb Cu cT CT C0 C1 C) : VanishingOnXAndXPlusBranching.Conclusion1 D large₂ C' Cl Cg cb Cu cT CT C0 C1 C₂ := by
  intro hH τ w w' hTT θ hθ W hGW S hGS hdeg μsec hμ
  refine le_trans (hA hH τ w w' hTT θ hθ W hGW S hGS hdeg μsec hμ) ?_
  have hb := one_le_scale_base large₂
  have h1 : large₂.sc.b ^ (C * (D.R.m : ℝ) ^ 2) ≤ large₂.sc.b ^ (C₂ * (D.R.m : ℝ) ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le hb (by gcongr)
  have hti0 : 0 ≤ (tvPr D τ w' ^ D.R.k)⁻¹ := inv_nonneg.2 (D.R.k_even.pow_nonneg _)
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (Nat.cast_nonneg _) hti0)
end Formalism.MainNotions.BridgeLemma
