-- Prove2me | solution 1 for GlobalTheory.InvDecay.continuous_eMsymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:51:12.248986+00:00
-- url     : https://prove2.me/submissions/eb4e5dd8-cbfa-4b79-a7e7-1eb3bd6a1f6b

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_0c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InverseAdelicThetaTransformRapidDecay

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.InvDecay
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.InvDecay
theorem _root_.solution : Continuous (eM F).symm := by
  refine continuous_pi fun v => ?_
  rcases v.isReal_or_isComplex with hv | hv
  · rw [(InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).isEmbedding.continuous_iff]
    refine ((continuous_apply (⟨v, hv⟩ : {w : InfinitePlace F // w.IsReal})).comp continuous_fst).congr fun y => ?_
    exact (congrFun (congrArg Prod.fst ((eM F).apply_symm_apply y)) ⟨v, hv⟩).symm
  · rw [(InfinitePlace.Completion.isometry_extensionEmbedding v).isEmbedding.continuous_iff]
    refine ((continuous_apply (⟨v, hv⟩ : {w : InfinitePlace F // w.IsComplex})).comp continuous_snd).congr fun y => ?_
    exact (congrFun (congrArg Prod.snd ((eM F).apply_symm_apply y)) ⟨v, hv⟩).symm
end GlobalTheory.InvDecay
