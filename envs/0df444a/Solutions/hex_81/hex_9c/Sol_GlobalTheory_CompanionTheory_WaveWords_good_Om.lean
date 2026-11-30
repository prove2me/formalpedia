-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveWords.good_Om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:51:00.151556+00:00
-- url     : https://prove2.me/submissions/c5cd8297-7f08-4640-9bde-2af1e55bc296

import Mathlib
import Definitions.hex_c5.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_GelfandEvenSmoothness_GelfEven
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpMemCE
import Theorems.hex_c8.hex_8f.Thm_GlobalTheory_CompanionTheory_WaveWords_good_add
import Theorems.hex_35.hex_ac.Thm_GlobalTheory_CompanionTheory_WaveWords_good_smul
import Theorems.hex_b0.hex_7c.Thm_GlobalTheory_CompanionTheory_WaveWords_good_gel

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
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveWords
theorem _root_.solution (hR : RCalc) : Good (n := n) (V := V) Om :=
  good_smul (2 : ℂ) (good_add (good_gel hR true 2) (good_gel hR false 2))
end GlobalTheory.CompanionTheory.WaveWords
