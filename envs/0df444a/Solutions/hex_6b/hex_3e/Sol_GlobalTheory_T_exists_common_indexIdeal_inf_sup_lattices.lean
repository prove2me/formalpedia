-- Prove2me | solution 1 for GlobalTheory.T.exists_common_indexIdeal_inf_sup_lattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:42:06.654128+00:00
-- url     : https://prove2.me/submissions/0721ecff-e97b-48ee-9ba5-17e51af67830

import Mathlib
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonIndexIdealInfSupLattices
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_ce.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonIndexIdealInfSupLatticesStatement
import Theorems.hex_16.hex_94.Thm_GlobalTheory_BetaEx_exists_index_ideal_inf_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (M M' : Submodule (𝓞 E) (Fin n → E)), GlobalTheory.BetaEx.Bdd (M' ⊔ M) → (∀ m ∈ M, ∃ a : 𝓞 E, a ≠ 0 ∧ a • m ∈ M') → ∃ 𝔞 : Ideal (𝓞 E), 𝔞 ≠ ⊥ ∧ GlobalTheory.BetaEx.detSpan (M ⊓ M') = 𝔞 • GlobalTheory.BetaEx.detSpan M ∧ GlobalTheory.BetaEx.detSpan M' = 𝔞 • GlobalTheory.BetaEx.detSpan (M' ⊔ M) ∧ Ideal.absNorm 𝔞 = (M ⊓ M').toAddSubgroup.relIndex M.toAddSubgroup := by
  first | exact @GlobalTheory.BetaEx.exists_index_ideal_inf_sup | exact GlobalTheory.BetaEx.exists_index_ideal_inf_sup | (intros; apply GlobalTheory.BetaEx.exists_index_ideal_inf_sup <;> assumption)
end _root_.GlobalTheory.T
