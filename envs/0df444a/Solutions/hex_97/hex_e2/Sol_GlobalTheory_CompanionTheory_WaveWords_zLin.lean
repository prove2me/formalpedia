-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveWords.zLin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:57:54.798765+00:00
-- url     : https://prove2.me/submissions/5f549b7d-dc4e-49ba-9309-b71f08940a19

import Mathlib
import Definitions.hex_c5.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_GelfandEvenSmoothness_GelfEven
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZOpMemCE
import Theorems.hex_81.hex_9c.Thm_GlobalTheory_CompanionTheory_WaveWords_good_Om
import Theorems.hex_94.hex_36.Thm_GlobalTheory_CompanionTheory_WaveWords_good_zOp
import Theorems.hex_88.hex_b7.Thm_GlobalTheory_CompanionTheory_WaveWords_zOp_mem_CE
import Theorems.hex_ae.hex_42.Thm_GlobalTheory_CompanionTheory_WaveWords_Om_mem_CE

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
theorem _root_.solution : ZLin := by
  intro hR n
  refine ⟨?_, ?_, ?_⟩
  · intro V _ _ w f h a b hf hh
    exact ⟨(good_zOp hR w).1 f hf, (good_Om hR).1 f hf, fun x hx =>
      ⟨(good_zOp hR w).2.1 f h a b hf hh x hx, (good_Om hR).2.1 f h a b hf hh x hx⟩⟩
  · intro V _ _ w f f' hE x hx
    exact ⟨(good_zOp hR w).2.2 f f' hE hx, (good_Om hR).2.2 f f' hE hx⟩
  · intro E w f hf
    exact ⟨zOp_mem_CE hR E w hf, Om_mem_CE hR E hf⟩
end GlobalTheory.CompanionTheory.WaveWords
