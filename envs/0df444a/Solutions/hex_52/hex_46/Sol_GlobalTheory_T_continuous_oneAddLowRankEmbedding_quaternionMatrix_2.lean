-- Prove2me | solution 2 for GlobalTheory.T.continuous_oneAddLowRankEmbedding_quaternionMatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:44:25.194027+00:00
-- url     : https://prove2.me/submissions/8b29bec7-33b9-470f-abfd-34e3873e1a57

import Mathlib
import Definitions.hex_e3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOneAddLowRankEmbeddingQuaternionMatrix
import Mathlib
import Definitions.hex_71.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbUnitary
import Definitions.hex_65.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOneAddLowRankEmbeddingQuaternionMatrixStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_17.hex_99.Thm_GlobalTheory_emb_qm_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published GlobalTheory.QSA GlobalTheory.PlaneSU
open scoped TensorProduct Quaternion
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] (a b : F) (M : ℕ) (A : Matrix (Fin M) (Fin 2) (AF F ⊗[F] E)) (B : Matrix (Fin 2) (Fin M) (AF F ⊗[F] E)) (θ : AF F ⊗[F] E), Continuous fun x : DA F a b => emb A B (qm (algebraMap (AF F) (AF F ⊗[F] E)) θ x) := by
  first | exact @GlobalTheory.emb_qm_continuous | exact GlobalTheory.emb_qm_continuous | (intros; apply GlobalTheory.emb_qm_continuous <;> assumption)
end _root_.GlobalTheory.T
