-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveWords.zOp_mem_CE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:06:47.559145+00:00
-- url     : https://prove2.me/submissions/b0fbba31-eb1b-41a3-b369-f3374d4934d3

import Mathlib
import Definitions.hex_c5.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_GelfandEvenSmoothness_GelfEven
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpMemCE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveWords
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open PositivityTheory.RgBcC.Mult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveWords
theorem _root_.solution (hR : RCalc) (E : KMod n) (w : List (Bool × ℕ)) {f : Mat n → E.V}
    (hf : f ∈ CE E) : zOp w f ∈ CE E := by
  induction w with
  | nil => exact hf
  | cons p w ih => exact (hR n).2.1 E _ ih p.1 p.2
end GlobalTheory.CompanionTheory.WaveWords
