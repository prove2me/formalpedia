-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelC.rd_cmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:48:56.457123+00:00
-- url     : https://prove2.me/submissions/4de38588-c56f-4c0d-94cd-06c17c165a69

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommute
import Theorems.hex_c0.hex_41.Thm_GlobalTheory_CompanionTheory_GelC_rd_val
import Theorems.hex_fe.hex_21.Thm_GlobalTheory_CompanionTheory_GelC_Rd_clm
import Theorems.hex_d7.hex_0d.Thm_GlobalTheory_CompanionTheory_GelC_cmap_val
import Theorems.hex_57.hex_d7.Thm_GlobalTheory_CompanionTheory_RCalc_Rd_congr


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
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelC
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.RCalc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']
namespace GlobalTheory.CompanionTheory.GelC
theorem _root_.solution (X : Mat n) (A : V →L[ℂ] V') (x : Sm n V) : cmap A (rd X x) = rd X (cmap A x) := by
  refine Sm.ext' fun g hg => ?_
  rw [cmap_val _ _ hg, rd_val _ _ hg, rd_val _ _ hg, ← Rd_clm X A (Sm.sm x) hg]
  exact (Rd_congr X (fun g' hg' => cmap_val A x hg') hg).symm
end GlobalTheory.CompanionTheory.GelC
