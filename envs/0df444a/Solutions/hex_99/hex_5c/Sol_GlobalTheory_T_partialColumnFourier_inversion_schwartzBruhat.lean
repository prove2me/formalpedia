-- Prove2me | solution 1 for GlobalTheory.T.partialColumnFourier_inversion_schwartzBruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:08:22.473606+00:00
-- url     : https://prove2.me/submissions/d585bb04-c427-401d-aaa8-649302955cc7

import Mathlib
import Definitions.hex_b0.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialColumnFourierInversionSchwartzBruhat
import Mathlib
import Definitions.hex_8e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingPiCurry
import Definitions.hex_2a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialColumnFourierInversionSchwartzBruhatStatement
import Theorems.hex_d4.hex_5e.Thm_GlobalTheory_ColFourier_fourierInt_inv_fourierInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.ColFourier
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (A C : Type) [Fintype A] [DecidableEq A] [DecidableEq C] (ψ : AddChar k Circle) (m : Measure k), HasConductor ψ 1 → IsUnitVol m → ∀ (P : Finset C), ∀ Ξ ∈ SB (Matrix A C k), fourierInt ψ⁻¹ m P (fourierInt ψ m P Ξ) = Ξ := by
  first | exact @GlobalTheory.ColFourier.fourierInt_inv_fourierInt | exact GlobalTheory.ColFourier.fourierInt_inv_fourierInt | (intros; apply GlobalTheory.ColFourier.fourierInt_inv_fourierInt <;> assumption)
end _root_.GlobalTheory.T
