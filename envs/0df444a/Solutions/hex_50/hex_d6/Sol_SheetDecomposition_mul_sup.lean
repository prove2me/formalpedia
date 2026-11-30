-- Prove2me | solution 1 for SheetDecomposition.mul_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:51:58.931891+00:00
-- url     : https://prove2.me/submissions/26b9db10-2a53-4936-bd5a-029c22959d42

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_e4.hex_8c.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushFibLinkA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open GlobalTheory.CompanionTheory.Ar
variable {Ω₃ : Type} [Field Ω₃] (O : ValuationSubring Ω₃)
namespace SheetDecomposition
theorem _root_.solution {ι : Type} [Fintype ι] (γ : O.ValueGroup) (f : ι → O.ValueGroup) :
    γ * Finset.univ.sup f = Finset.univ.sup fun I => γ * f I :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x => γ * x) (fun _ _ h => mul_le_mul_right h γ)
    (by rw [show (⊥ : O.ValueGroup) = 0 from le_antisymm bot_le zero_le']; exact mul_zero γ)
end SheetDecomposition
