-- Prove2me | solution 1 for GlobalTheory.T.exists_pos_nat_smul_mem_of_fg_and_spanning_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:14:34.34186+00:00
-- url     : https://prove2.me/submissions/1a9842da-ccb1-4719-bfb0-2a4dbc032d3a

import Mathlib
import Definitions.hex_cb.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNatSmulMemOfFgAndSpanningLattice
import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_8b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosNatSmulMemOfFgAndSpanningLatticeStatement
import Theorems.hex_18.hex_37.Thm_GlobalTheory_exists_pos_nat_smul_mem_of_fg_of_span_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] {r : ℕ} (Λ Λ' : Submodule (𝓞 E) (Fin r → E)), Λ'.FG → Submodule.span E (Λ : Set (Fin r → E)) = ⊤ → ∃ n : ℕ, 0 < n ∧ ∀ v ∈ Λ', (n : E) • v ∈ Λ := by
  first | exact @GlobalTheory.exists_pos_nat_smul_mem_of_fg_of_span_eq_top | exact GlobalTheory.exists_pos_nat_smul_mem_of_fg_of_span_eq_top | (intros; apply GlobalTheory.exists_pos_nat_smul_mem_of_fg_of_span_eq_top <;> assumption)
end _root_.GlobalTheory.T
