-- Prove2me | solution 1 for GlobalTheory.Harm.minorProd_mem_Ha
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:13:00.245114+00:00
-- url     : https://prove2.me/submissions/af62458e-3c11-4859-b851-9c73a17b115e

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_ce.hex_a5.Thm_GlobalTheory_Harm_herm_one_eq_sum
import Theorems.hex_10.hex_92.Thm_GlobalTheory_Harm_minorProd_mem_symO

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
variable (c c')
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype T] {e : T → Fin p → Fin n → E} {f : T → Fin q → Fin n → E}
    (he : ∀ t a, e t a ∈ Λ) (hf : ∀ t b, f t b ∈ Λ) (h : ∀ t a b, herm 1 (e t a) (f t b) = 0) :
    minorProd c c' (fun t a k => τ t (e t a k)) (fun t b k => τ t (cc (f t b k))) ∈ Ha τ c c' Λ :=
  ⟨minorProd_mem_rowHighest c c' fun t a b => by
    have := congrArg (τ t) (h t a b)
    rw [herm_one_eq_sum] at this
    simpa [dotProduct] using this, minorProd_mem_symO τ c c' he hf⟩
end GlobalTheory.Harm
