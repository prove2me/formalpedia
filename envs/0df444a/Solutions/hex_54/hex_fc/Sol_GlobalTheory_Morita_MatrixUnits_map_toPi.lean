-- Prove2me | solution 1 for GlobalTheory.Morita.MatrixUnits.map_toPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:03:27.212316+00:00
-- url     : https://prove2.me/submissions/23cd716a-9356-455f-b33d-bcc6549841b6

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Morita GlobalTheory.Morita.MatrixUnits
variable {R : Type*} [CommRing R] {N : Type*} [AddCommGroup N] [Module R N]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (U : MatrixUnits R N ι)
namespace GlobalTheory.Morita.MatrixUnits
theorem _root_.solution {L : Submodule R N} (hL : U.IsStable L) (a : ι) :
    L.map (U.toPi a).toLinearMap = Submodule.pi Set.univ fun _ => U.cornerPart a L := by
  conv_lhs => rw [← U.spread_cornerPart hL a]
  rw [spread, Submodule.map_comap_eq_of_surjective (U.toPi a).surjective]
end GlobalTheory.Morita.MatrixUnits
