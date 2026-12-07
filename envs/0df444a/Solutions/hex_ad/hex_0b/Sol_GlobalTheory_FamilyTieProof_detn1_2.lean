-- Prove2me | solution 2 for GlobalTheory.FamilyTieProof.detn1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:15:57.693762+00:00
-- url     : https://prove2.me/submissions/fa9865e4-457d-4642-929c-2ee040630c27

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
import Definitions.hex_fd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumMovedThetaVacuum
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_6c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseThetaVectorIsVacuumEvenRanksStatement
import Definitions.hex_cb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelDetIdealSelfDualNormOneStatement
import Definitions.hex_38.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneCharacterModulusOneAllEmbeddingsStatement
import Definitions.hex_42.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyEqTensorPowerVacuum
import Theorems.hex_23.hex_01.Thm_Formalism_L2_Indef_IndefRows_detId
import Theorems.hex_5d.hex_dc.Thm_GlobalTheory_T_relDetIdeal_selfDual_normOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.FamilyTieProof
namespace GlobalTheory.FamilyTieProof
theorem _root_.solution : ∀ (D : D7) (N : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)), StandardLatticesGL3.SD D L → TaylorLogMetric.N1 D (TaylorLogMetric.detId D (StandardLatticesGL3.stdL D N) L) := GlobalTheory.T.relDetIdeal_selfDual_normOne
end GlobalTheory.FamilyTieProof
