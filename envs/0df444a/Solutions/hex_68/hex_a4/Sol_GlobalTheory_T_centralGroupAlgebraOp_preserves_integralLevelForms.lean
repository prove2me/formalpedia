-- Prove2me | solution 1 for GlobalTheory.T.centralGroupAlgebraOp_preserves_integralLevelForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:46.278765+00:00
-- url     : https://prove2.me/submissions/1aa85441-9035-47e1-b08c-037c2d8f6704

import Mathlib
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentralGroupAlgebraOpPreservesIntegralLevelForms
import Mathlib
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_d9.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentralGroupAlgebraOpPreservesIntegralLevelFormsStatement
import Theorems.hex_e9.hex_aa.Thm_GlobalTheory_CentralLevelOp_lvlOp_mem_lvlNab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (v0 : NumberField.InfinitePlace K), Formalism.DivisionValues.IsConjAt v0 →
    ∀ (S : Formalism.L2.DIV.CSD K), (S.H.map v0.embedding).PosDef →
    ∀ (G : Type) [Group G] [Fintype G] (r : Representation K G S.Forms), S.ActGood r →
    ∀ (P : Subgroup G) (ψ : P →* Kˣ) (a : MonoidAlgebra K G), (∀ b, a * b = b * a) → (∀ t : G, ∃ n : ℤ, a.coeff t = n) →
    ∀ x ∈ S.lvlNab r P ψ, (S.lvlOp r P ψ a).mulVec x ∈ S.lvlNab r P ψ := by
  first | exact @GlobalTheory.CentralLevelOp.lvlOp_mem_lvlNab | exact GlobalTheory.CentralLevelOp.lvlOp_mem_lvlNab | (intros; apply GlobalTheory.CentralLevelOp.lvlOp_mem_lvlNab <;> assumption)
end _root_.GlobalTheory.T
