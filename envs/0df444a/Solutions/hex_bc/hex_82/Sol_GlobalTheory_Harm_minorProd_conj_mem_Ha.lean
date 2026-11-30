-- Prove2me | solution 1 for GlobalTheory.Harm.minorProd_conj_mem_Ha
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:26:34.950784+00:00
-- url     : https://prove2.me/submissions/f708651a-b5f3-4294-9fb8-cd572df7df99

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_ce.hex_a5.Thm_GlobalTheory_Harm_herm_one_eq_sum
import Theorems.hex_6e.hex_8f.Thm_GlobalTheory_Harm_minorProd_mem_Ha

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
theorem _root_.solution [Fintype T] (hΛ : ∀ v ∈ Λ, (fun k => cc (v k)) ∈ Λ')
    {e : T → Fin p → Fin n → E} {f : T → Fin q → Fin n → E}
    (he : ∀ t a, e t a ∈ Λ) (hf : ∀ t b, f t b ∈ Λ) (h : ∀ t a b, herm 1 (f t b) (e t a) = 0) :
    minorProd c c' (fun t a k => τ t (cc (e t a k))) (fun t b k => τ t (f t b k)) ∈
      Ha τ c c' Λ' := by
  have hcc (x : E) : cc (cc x) = x := IsCMField.complexConj_apply_apply E x
  have := minorProd_mem_Ha τ c c' (e := fun t a k => cc (e t a k)) (f := fun t b k => cc (f t b k))
    (fun t a => hΛ _ (he t a)) (fun t b => hΛ _ (hf t b)) fun t a b => by
      rw [← h t a b, herm_one_eq_sum, herm_one_eq_sum]
      simp only [hcc, mul_comm]
  simpa only [hcc] using this
end GlobalTheory.Harm
