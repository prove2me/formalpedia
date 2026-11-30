-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveKer.asmKerEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:33:30.886954+00:00
-- url     : https://prove2.me/submissions/c88ad48c-e9fa-4439-838d-2ceb509dccd7

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_06.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelExistence
import Theorems.hex_55.hex_e9.Thm_GlobalTheory_CompanionTheory_WaveKer_ker_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveKer
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.WaveKer
theorem _root_.solution : AsmKerEx := by
  intro hL _ hS hE hU hO n
  obtain ⟨c₀, hc⟩ := hS n
  refine ⟨max c₀ 0 + lg (1 : Mat n) + 1, ?_⟩
  intro _ _ μ _ E
  refine ⟨fun w g T hg => hO n μ E w g T hg, ?_⟩
  rintro k val T hT ⟨m, c, w, g, ks, hi, hsum, -⟩ y hy hlt
  rw [hsum y hy]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ker_support hL hE hU μ E c₀ hc hT (hi i).1 (hi i).2 hy hlt, smul_zero]
end GlobalTheory.CompanionTheory.WaveKer
