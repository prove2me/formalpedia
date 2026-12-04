-- Prove2me | solution 1 for GlobalTheory.ThK.matching_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:28:33.365911+00:00
-- url     : https://prove2.me/submissions/31c7d517-543d-4113-92e8-078692da82b6

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThK
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.ThK
theorem _root_.solution (h1 : KReal) (h2 : KFin) : LocalMatching := fun F E _ _ _ _ _ σ B a a' G X om om' h =>
  let ⟨R, r⟩ := h1 F E σ B a a' G X om om' h
  let ⟨Rf, f⟩ := h2 F E σ B a a' G X om om' h
  ⟨R, Rf, h, r, f⟩
end GlobalTheory.ThK
