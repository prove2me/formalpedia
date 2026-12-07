-- Prove2me | solution 2 for GlobalTheory.FamilyTieProof.chin1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:15:54.294435+00:00
-- url     : https://prove2.me/submissions/56cec05b-d879-4e6e-9ed5-5fbe9a51b7dd

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
import Definitions.hex_fd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumMovedThetaVacuum
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_6c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseThetaVectorIsVacuumEvenRanksStatement
import Definitions.hex_cb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelDetIdealSelfDualNormOneStatement
import Definitions.hex_38.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneCharacterModulusOneAllEmbeddingsStatement
import Definitions.hex_42.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyEqTensorPowerVacuum
import Theorems.hex_52.hex_8a.Thm_GlobalTheory_T_normOneCharacter_modulusOne_all_embeddings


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
theorem _root_.solution : ∀ (D : D7) (χ : TaylorLogMetric.IdE D → ℂ), TaylorLogMetric.IsChi D χ → ∀ 𝔞 : TaylorLogMetric.IdE D, TaylorLogMetric.N1 D 𝔞 → StandardLatticesGL3.Mod1All (χ 𝔞) := GlobalTheory.T.normOneCharacter_modulusOne_all_embeddings
end GlobalTheory.FamilyTieProof
