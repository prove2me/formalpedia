-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FlagHerm.cd_ent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:28:44.425253+00:00
-- url     : https://prove2.me/submissions/3c64d127-a899-412b-ba73-1da8859fc4aa

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_d0.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagFieldHolds
import Theorems.hex_82.hex_50.Thm_GlobalTheory_CompanionTheory_LengthGL_contDiff_ent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlagHerm
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.FlagHerm
theorem _root_.solution {f : Mat n → Mat n} {s : Set (Mat n)} (h : ContDiffOn ℝ ∞ f s) (a b : Fin n) :
    ContDiffOn ℝ ∞ (fun x => f x a b) s :=
  (GlobalTheory.CompanionTheory.LengthGL.contDiff_ent a b).comp_contDiffOn h
end GlobalTheory.CompanionTheory.FlagHerm
