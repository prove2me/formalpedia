-- Prove2me | solution 1 for GlobalTheory.T.trace_adelic_cm_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:45:53.588117+00:00
-- url     : https://prove2.me/submissions/a0da4933-cf61-46f5-9fc3-d4af1675a5e4

import Mathlib
import Definitions.hex_6a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceAdelicCmExtension
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_2f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceAdelicCmExtensionStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5d.hex_89.Thm_GlobalTheory_CMTrace_adele_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → (∀ x : AF F, Algebra.trace (AF F) (AE F E) (algebraMap (AF F) (AE F E) x) = 2 * x) ∧ ∀ c : AE F E, algebraMap (AF F) (AE F E) (Algebra.trace (AF F) (AE F E) c) = c + cA σ c := by
  first | exact @GlobalTheory.CMTrace.adele_trace | exact GlobalTheory.CMTrace.adele_trace | (intros; apply GlobalTheory.CMTrace.adele_trace <;> assumption)
end _root_.GlobalTheory.T
