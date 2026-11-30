-- Prove2me | solution 1 for GlobalTheory.T.orderedCharacterFamily_splits_or_constant_on_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:42:45.818264+00:00
-- url     : https://prove2.me/submissions/86976015-ba71-4e69-89e3-41cb2a3df24d

import Mathlib
import Definitions.hex_58.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrderedCharacterFamilySplitsOrConstantOnUnits
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_34.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrderedCharacterFamilySplitsOrConstantOnUnitsStatement
import Theorems.hex_dd.hex_38.Thm_GlobalTheory_PsType_cut_or_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ), Ordered ψ → (∃ r : ℕ, 0 < r ∧ r < n ∧ Cut ψ r) ∨ ∃ χ : kˣ →* ℂˣ, ((∀ i, IsSmoothChar (ψ i)) → IsSmoothChar χ) ∧ Agree ψ (fun _ => χ) := by
  first | exact @GlobalTheory.PsType.cut_or_const | exact GlobalTheory.PsType.cut_or_const | (intros; apply GlobalTheory.PsType.cut_or_const <;> assumption)
end _root_.GlobalTheory.T
