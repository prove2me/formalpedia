-- Prove2me | solution 1 for GlobalTheory.Harm.span_pi_one_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:37.038057+00:00
-- url     : https://prove2.me/submissions/765186aa-1cbc-45c4-9135-75cc1a0ebec5

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_03.hex_12.Thm_GlobalTheory_Harm_span_range_single_eq_pi_one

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
omit [NumberField E] [IsCMField E]
namespace GlobalTheory.Harm
theorem _root_.solution : Submodule.span E
    (Submodule.pi Set.univ (fun _ : Fin n => (1 : Submodule (𝓞 E) E)) : Set (Fin n → E)) = ⊤ := by
  rw [← span_range_single_eq_pi_one, Submodule.span_span_of_tower, ← (Pi.basisFun E (Fin n)).span_eq]
  congr 2; funext k; simp
end GlobalTheory.Harm
