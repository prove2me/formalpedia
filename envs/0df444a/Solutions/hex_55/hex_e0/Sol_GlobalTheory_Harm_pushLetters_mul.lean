-- Prove2me | solution 1 for GlobalTheory.Harm.pushLetters_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:58:36.996423+00:00
-- url     : https://prove2.me/submissions/123319cf-1c41-4a9f-84bd-71d0ab88d090

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_66.hex_a1.Thm_GlobalTheory_Harm_pushLetters_xForm
import Theorems.hex_95.hex_d2.Thm_GlobalTheory_Harm_pushLetters_yForm
import Theorems.hex_db.hex_e6.Thm_GlobalTheory_Harm_eq_pushLetters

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
theorem _root_.solution (A B : Matrix (Fin n) (Fin n) E) :
    pushLetters p q τ (A * B) = (pushLetters p q τ A).comp (pushLetters p q τ B) :=
  (eq_pushLetters τ _ _
    (fun t a v => by rw [AlgHom.comp_apply, pushLetters_xForm, pushLetters_xForm, mulVec_mulVec])
    fun t b v => by rw [AlgHom.comp_apply, pushLetters_yForm, pushLetters_yForm, mulVec_mulVec]).symm
end GlobalTheory.Harm
