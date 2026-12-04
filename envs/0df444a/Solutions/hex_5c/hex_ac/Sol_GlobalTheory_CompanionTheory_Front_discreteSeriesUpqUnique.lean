-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Front.discreteSeriesUpqUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:28:14.143472+00:00
-- url     : https://prove2.me/submissions/53ec4868-d336-439e-a284-0ae063f04903

import Mathlib
import Definitions.hex_68.hex_d7.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraFinal
import Definitions.hex_01.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_ExistsDiagonalCongrOfSimilitudeDistinctEigenvalu
import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_ce.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowHCParameterIsHCParamAndFormalDegreePos
import Definitions.hex_bc.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DiscreteSeriesUpqUnique
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8e.hex_86.Thm_GlobalTheory_CompanionTheory_DS_dsUnique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Front
namespace GlobalTheory.CompanionTheory.Front
theorem _root_.solution : GlobalTheory.Published.DiscreteSeriesUpqUnique := by
  have h := GlobalTheory.CompanionTheory.DS.dsUnique
  unfold GlobalTheory.CompanionTheory.DS.DSUnique at h
  unfold GlobalTheory.Published.DiscreteSeriesUpqUnique
  intros
  apply h <;> assumption
end GlobalTheory.CompanionTheory.Front
