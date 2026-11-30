-- Prove2me | solution 1 for GlobalTheory.CoordinateEmbeddingSplits.coord_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:09:48.073253+00:00
-- url     : https://prove2.me/submissions/76595abd-c282-413c-817e-2bc2bdd464b2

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
omit [NumberField E] [IsCMField E]
namespace GlobalTheory.CoordinateEmbeddingSplits
theorem _root_.solution (w : InfinitePlace E) (a : Cinf E) : coord w.embedding a = a w := by
  unfold coord
  rw [InfinitePlace.mk_embedding, if_pos rfl]
  rfl
end GlobalTheory.CoordinateEmbeddingSplits
