-- Prove2me | solution 1 for GlobalTheory.HeisDerivZero.evI_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:56:12.175352+00:00
-- url     : https://prove2.me/submissions/d81d6c81-ebd2-4f0b-aef3-fe7b2ddb8482

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_b7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergDerivativeZeroOrEmptyEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open scoped Classical
open GlobalTheory GlobalTheory.HeisDerivZero
namespace GlobalTheory.HeisDerivZero
theorem _root_.solution {F : Type} [Field F] [NumberField F] (y : mixedEmbedding.mixedSpace F) : ∃ a : AF F, evI F a = y :=
  ⟨((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm y, 0), (InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply y⟩
end GlobalTheory.HeisDerivZero
