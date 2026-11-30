-- Prove2me | solution 1 for GlobalTheory.CoordinateEmbeddingSplits.pInf_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:09:54.501391+00:00
-- url     : https://prove2.me/submissions/8e9981f5-5225-4a0a-a8b8-882218cd5cd0

import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CoordinateEmbeddingSplits
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CoordinateEmbeddingSplits
theorem _root_.solution (a : Ad E) : pInf E (conjAd E a) = star (pInf E a) := by
  change (infEq E).symm (infEq E _) = _
  rw [RingEquiv.symm_apply_apply]
  rfl
end GlobalTheory.CoordinateEmbeddingSplits
