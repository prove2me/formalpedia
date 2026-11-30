-- Prove2me | solution 1 for GlobalTheory.InvDecay.re_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:50:06.057741+00:00
-- url     : https://prove2.me/submissions/878984d3-ecb6-4d30-86f6-0e36d9cf3f8d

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
theorem _root_.solution (a : Ainf F) (w : InfinitePlace F) (h : w.IsReal) : re a w = (eM F a).1 ⟨w, h⟩ := by
  rw [re, ← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply h, Complex.ofReal_re]
  rfl
end GlobalTheory.InvDecay
