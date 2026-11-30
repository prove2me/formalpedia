-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelC.rd_ltr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:48:58.343124+00:00
-- url     : https://prove2.me/submissions/331d43e7-94dd-454a-93c6-28027fc56c3b

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommute
import Theorems.hex_c0.hex_41.Thm_GlobalTheory_CompanionTheory_GelC_rd_val
import Theorems.hex_28.hex_be.Thm_GlobalTheory_CompanionTheory_GelC_Rd_left
import Theorems.hex_44.hex_bf.Thm_GlobalTheory_CompanionTheory_GelC_ltr_val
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
theorem _root_.solution (X h : Mat n) (hh : h ∈ GLs n) (x : Sm n V) : ltr h hh (rd X x) = rd X (ltr h hh x) := by
  refine Sm.ext' fun g hg => ?_
  rw [ltr_val _ _ _ hg, rd_val _ _ (mul_mem hh hg), rd_val _ _ hg, ← Rd_left X h hh (Sm.sm x) hg]
  exact (Rd_congr X (fun g' hg' => ltr_val h hh x hg') hg).symm
end GlobalTheory.CompanionTheory.GelC
