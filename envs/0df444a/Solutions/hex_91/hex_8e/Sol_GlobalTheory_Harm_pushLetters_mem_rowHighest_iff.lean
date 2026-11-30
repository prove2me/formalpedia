-- Prove2me | solution 1 for GlobalTheory.Harm.pushLetters_mem_rowHighest_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:23:45.167101+00:00
-- url     : https://prove2.me/submissions/7ae69996-4471-402d-9903-2f6e7cb6a64e

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_68.hex_bd.Thm_GlobalTheory_Harm_pushLetters_eq_colAct
import Theorems.hex_54.hex_f5.Thm_GlobalTheory_Harm_colAct_mem_rowHighest_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix NumberField
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open GlobalTheory GlobalTheory.Harm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {K : Type*} [Field K]
  {T : Type*} {p q n : ℕ}
variable (τ : T → E →+* K) {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ}
  {Λ Λ' : Submodule (𝓞 E) (Fin n → E)} {P : Poly K T p q (Fin n)}
namespace GlobalTheory.Harm
theorem _root_.solution {γ : GL (Fin n) E}
    (hγ : ∀ x y, herm 1 (γ.val *ᵥ x) (γ.val *ᵥ y) = herm 1 x y) :
    pushLetters p q τ γ.val P ∈ rowHighest K c c' ↔ P ∈ rowHighest K c c' := by
  rw [pushLetters_eq_colAct τ hγ, colAct_mem_rowHighest_iff]
end GlobalTheory.Harm
