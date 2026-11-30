-- Prove2me | solution 1 for GlobalTheory.Harm.transpose_mul_map_ccHom_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:16:24.754689+00:00
-- url     : https://prove2.me/submissions/d25734ec-1a8f-4984-ae98-c19968c9ff7e

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_f2.hex_2a.Thm_GlobalTheory_Harm_ccHom_apply
import Theorems.hex_ce.hex_a5.Thm_GlobalTheory_Harm_herm_one_eq_sum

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
theorem _root_.solution {A : Matrix (Fin n) (Fin n) E}
    (hA : ∀ x y, herm 1 (A *ᵥ x) (A *ᵥ y) = herm 1 x y) : Aᵀ * A.map (ccHom E) = 1 := by
  ext i j
  have := hA (Pi.single i 1) (Pi.single j 1)
  rw [herm_one_eq_sum, herm_one_eq_sum] at this
  simp only [mulVec_single_one, col_apply, ← ccHom_apply] at this
  rw [mul_apply]
  refine this.trans ?_
  by_cases h : i = j <;> simp [Pi.single_apply, one_apply, h, eq_comm]
end GlobalTheory.Harm
