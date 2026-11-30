-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GelC.rd_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:25:42.356524+00:00
-- url     : https://prove2.me/submissions/f6c700a0-531d-4ffa-ae55-3a9d05b7932c

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_0d.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorsCommute
import Theorems.hex_4c.hex_be.Thm_GlobalTheory_CompanionTheory_GelC_lift_val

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
theorem _root_.solution (X : Mat n) (x : Sm n V) {g : Mat n} (hg : g ∈ GLs n) : (rd X x).1 g = Rd X x.1 g := lift_val _ _ _ _ x hg
end GlobalTheory.CompanionTheory.GelC
