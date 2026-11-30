-- Prove2me | solution 1 for GlobalTheory.T.principalSeriesType_constant_family_det_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:41:04.726074+00:00
-- url     : https://prove2.me/submissions/7a22bd9a-921f-4fb9-b3a2-f3e8455be763

import Mathlib
import Definitions.hex_65.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeConstantFamilyDetCharacter
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_03.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeConstantFamilyDetCharacterStatement
import Theorems.hex_e3.hex_e8.Thm_GlobalTheory_PsType_const_family_main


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (χ : kˣ →* ℂˣ), grp (fun _ : Fin n => χ) = (KO k (Fin n) : Set (GL (Fin n) k)) ∧ ∀ g ∈ KO k (Fin n), theta (fun _ : Fin n => χ) g = (detChar (Fin n) χ g : ℂ) := by
  first | exact @GlobalTheory.PsType.const_family_main | exact GlobalTheory.PsType.const_family_main | (intros; apply GlobalTheory.PsType.const_family_main <;> assumption)
end _root_.GlobalTheory.T
