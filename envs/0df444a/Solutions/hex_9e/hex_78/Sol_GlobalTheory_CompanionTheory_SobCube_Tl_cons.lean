-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobCube.Tl_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:01:43.466953+00:00
-- url     : https://prove2.me/submissions/18b94c85-f818-4d21-ba71-32e04b535ddf

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_e2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoincareValueBoundOnCube

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ENNReal
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobCube
namespace GlobalTheory.CompanionTheory.SobCube
theorem _root_.solution {ι : Type} [DecidableEq ι] (i : ι) (l : List ι) :
    Tl (i :: l) = Tl l ∪ (Tl l).image (fun M => M ++ [i]) := rfl
end GlobalTheory.CompanionTheory.SobCube
