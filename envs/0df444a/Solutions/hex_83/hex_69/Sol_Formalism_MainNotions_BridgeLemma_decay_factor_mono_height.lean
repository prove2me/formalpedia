-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.decay_factor_mono_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:21:22.318456+00:00
-- url     : https://prove2.me/submissions/d955aad6-49bc-41a0-9433-03d6c2516b7f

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
import Theorems.hex_10.hex_91.Thm_Formalism_MainNotions_BridgeLemma_one_le_size_volume
import Theorems.hex_87.hex_67.Thm_Formalism_MainNotions_BridgeLemma_size_volume_antitone_height
import Theorems.hex_a5.hex_d6.Thm_Formalism_MainNotions_BridgeLemma_height_constant_mono_pos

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.LatticeSumBounds
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) {Ch Ch' a : ℝ} (h : Ch ≤ Ch') (ha : 0 ≤ a)
    (z z' : Fin (2 * D.R.rS + D.R.k + 1) → ℂ) (γ : MatKR D.R.k D.R.rS) :
    sizeV (scalePowQuadraticExponent D large₂ Ch) z z' γ ^ (-a) ≤ sizeV (scalePowQuadraticExponent D large₂ Ch') z z' γ ^ (-a) := by
  obtain ⟨h0, h1⟩ := height_constant_mono_pos D large₂ h
  exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le one_pos (one_le_size_volume _ _ _ _))
    (size_volume_antitone_height h0 h1 z z' γ) (by linarith)
end Formalism.MainNotions.BridgeLemma
