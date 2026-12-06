-- Prove2me | solution 1 for GlobalTheory.T.conj_blockLower_mem_principalSeriesCongruence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:19.327595+00:00
-- url     : https://prove2.me/submissions/2cfbbc4a-1c82-4ef8-a872-1ef39c5dd191

import Mathlib
import Definitions.hex_7f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjBlockLowerMemPrincipalSeriesCongruence
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjBlockLowerMemPrincipalSeriesCongruenceStatement
import Theorems.hex_5c.hex_74.Thm_GlobalTheory_PsType_conj_blockLower_mem_theta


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ) (r : ℕ) (ϖ : k), ϖ ≠ 0 → valuation k ϖ < 1 → ∀ (z : GL (Fin n) k), z.val = Matrix.diagonal (fun i : Fin n => if (i : ℕ) < r then ϖ else 1) → ∀ g ∈ grp ψ, (∀ a b : Fin n, (a : ℕ) < r → r ≤ (b : ℕ) → g.val a b = 0) → z⁻¹ * g * z ∈ grp ψ ∧ theta ψ (z⁻¹ * g * z) = theta ψ g := by
  first | exact @GlobalTheory.PsType.conj_blockLower_mem_theta | exact GlobalTheory.PsType.conj_blockLower_mem_theta | (intros; apply GlobalTheory.PsType.conj_blockLower_mem_theta <;> assumption)
end _root_.GlobalTheory.T
