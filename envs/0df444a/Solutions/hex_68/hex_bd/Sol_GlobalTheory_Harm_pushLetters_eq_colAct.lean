-- Prove2me | solution 1 for GlobalTheory.Harm.pushLetters_eq_colAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:44:10.016725+00:00
-- url     : https://prove2.me/submissions/0966a8bf-69af-4adc-b4e7-5976516478dd

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_4e.hex_11.Thm_GlobalTheory_Harm_transpose_mul_map_ccHom_eq_one
import Theorems.hex_5e.hex_e3.Thm_GlobalTheory_Harm_colAct_apply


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
    (hγ : ∀ x y, herm 1 (γ.val *ᵥ x) (γ.val *ᵥ y) = herm 1 x y) (P : Poly K T p q (Fin n)) :
    pushLetters p q τ γ.val P = colAct K T p q (Fin n)
      (fun t => Matrix.GeneralLinearGroup.map ((τ t).comp (ccHom E)) γ) P := by
  rw [colAct_apply, pushLetters]
  congr 2
  funext t
  refine (Units.inv_eq_of_mul_eq_one_left ?_).symm
  have := congrArg (fun B => B.map (τ t)) (transpose_mul_map_ccHom_eq_one hγ)
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this
end GlobalTheory.Harm
