-- Prove2me | solution 1 for GlobalTheory.T.partialColumnFourier_mem_schwartzBruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:07:46.609186+00:00
-- url     : https://prove2.me/submissions/ee905aa6-733a-4649-ba4f-2488dae0c378

import Mathlib
import Definitions.hex_f0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialColumnFourierMemSchwartzBruhat
import Mathlib
import Definitions.hex_8e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingPiCurry
import Definitions.hex_c8.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialColumnFourierMemSchwartzBruhatStatement
import Theorems.hex_03.hex_10.Thm_GlobalTheory_ColFourier_fourierInt_mem_SB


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (A C : Type) [Fintype A] [DecidableEq A] [DecidableEq C] (ψ : AddChar k Circle) (m : Measure k), HasConductor ψ 1 → IsUnitVol m → ∀ (P : Finset C), ∀ Ξ ∈ SB (Matrix A C k), fourierInt ψ m P Ξ ∈ SB (Matrix A C k) := by
  first | exact @GlobalTheory.ColFourier.fourierInt_mem_SB | exact GlobalTheory.ColFourier.fourierInt_mem_SB | (intros; apply GlobalTheory.ColFourier.fourierInt_mem_SB <;> assumption)
end _root_.GlobalTheory.T
