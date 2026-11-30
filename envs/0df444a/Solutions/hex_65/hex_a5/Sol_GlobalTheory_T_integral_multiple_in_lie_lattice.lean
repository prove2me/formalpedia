-- Prove2me | solution 1 for GlobalTheory.T.integral_multiple_in_lie_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:35:16.005813+00:00
-- url     : https://prove2.me/submissions/25658c9b-f9f6-4499-b8cf-eec8306a1de3

import Mathlib
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLattice
import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_02.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLatticeStatement
import Theorems.hex_ff.hex_6b.Thm_GlobalTheory_DenClear_exists_natSmul_mem_lieLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)), Λ.FG → Submodule.span E (Λ : Set (Fin r → E)) = ⊤ → ∀ X : Matrix (Fin r) (Fin r) E, X.trace = 0 → (∀ x y, herm G (X *ᵥ x) y + herm G x (X *ᵥ y) = 0) → ∃ N : ℕ, 0 < N ∧ (N : E) • X ∈ lieLat G Λ := by
  first | exact @GlobalTheory.DenClear.exists_natSmul_mem_lieLat | exact GlobalTheory.DenClear.exists_natSmul_mem_lieLat | (intros; apply GlobalTheory.DenClear.exists_natSmul_mem_lieLat <;> assumption)
end _root_.GlobalTheory.T
