-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveFc.Asm.CE_Om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:20:52.715296+00:00
-- url     : https://prove2.me/submissions/a5127bb4-8e18-4300-a6bc-4012750ba140

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_d5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusFirstAssumption
import Theorems.hex_53.hex_38.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_CE_add
import Theorems.hex_ec.hex_1e.Thm_GlobalTheory_CompanionTheory_WaveFc_Asm_CE_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveFc GlobalTheory.CompanionTheory.WaveFc.Asm
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveFc.Asm
theorem _root_.solution (hR : RCalc) (E : KMod n) {f : Mat n → E.V} (h : f ∈ CE E) : Om f ∈ CE E :=
  CE_smul E 2 (CE_add E ((hR n).2.1 E f h true 2) ((hR n).2.1 E f h false 2))
end GlobalTheory.CompanionTheory.WaveFc.Asm
