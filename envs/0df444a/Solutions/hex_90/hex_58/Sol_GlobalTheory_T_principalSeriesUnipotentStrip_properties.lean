-- Prove2me | solution 1 for GlobalTheory.T.principalSeriesUnipotentStrip_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:45:01.452592+00:00
-- url     : https://prove2.me/submissions/5ba3e83d-ed7a-4bf4-9405-50d52896ed49

import Mathlib
import Definitions.hex_58.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesUnipotentStripProperties
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_85.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesUnipotentStripPropertiesStatement
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_PsType_strip_props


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ) (r : ℕ) (ϖ : k), ϖ ≠ 0 → valuation k ϖ < 1 → (∀ x : k, valuation k x < 1 → valuation k x ≤ valuation k ϖ) → Cut ψ r → (∀ y ∈ strip ψ r ϖ 0, y ∈ grp ψ) ∧ (∀ m, ∀ y ∈ strip ψ r ϖ m, theta ψ y = 1) ∧ (∀ y ∈ strip ψ r ϖ 1, y ∈ KO k (Fin n)) ∧ ∀ (z : GL (Fin n) k), z.val = Matrix.diagonal (fun i : Fin n => if (i : ℕ) < r then ϖ else 1) → ∀ m y, y ∈ strip ψ r ϖ (m + 1) ↔ z * y * z⁻¹ ∈ strip ψ r ϖ m := by
  first | exact @GlobalTheory.PsType.strip_props | exact GlobalTheory.PsType.strip_props | (intros; apply GlobalTheory.PsType.strip_props <;> assumption)
end _root_.GlobalTheory.T
