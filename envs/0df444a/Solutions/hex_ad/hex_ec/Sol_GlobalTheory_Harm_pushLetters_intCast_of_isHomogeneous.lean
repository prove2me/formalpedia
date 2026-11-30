-- Prove2me | solution 1 for GlobalTheory.Harm.pushLetters_intCast_of_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:34:40.313821+00:00
-- url     : https://prove2.me/submissions/d99483f6-1c93-4e08-bc8f-b2f08abe2097

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_b8.hex_05.Thm_GlobalTheory_Harm_aeval_C_mul_X_of_isHomogeneous
import Theorems.hex_f2.hex_2a.Thm_GlobalTheory_Harm_ccHom_apply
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
theorem _root_.solution (M : ℤ) {d : ℕ} (hP : P.IsHomogeneous d) :
    pushLetters p q τ ((M : E) • 1) P = (M : 𝓞 K) ^ d • P := by
  have : (aeval fun v => C (M : K) * X v) =
      pushLetters p q τ ((M : E) • (1 : Matrix (Fin n) (Fin n) E)) := by
    refine eq_pushLetters τ _ _ (fun t a v => ?_) fun t b v => ?_
    · simp [xForm_apply, smul_mulVec, mul_left_comm, mul_assoc]
    · simp [yForm_apply, smul_mulVec, mul_left_comm, mul_assoc, ← ccHom_apply]
  rw [← this, aeval_C_mul_X_of_isHomogeneous _ hP]
  change _ = algebraMap (𝓞 K) K ((M : 𝓞 K) ^ d) • P
  rw [map_pow, map_intCast]
end GlobalTheory.Harm
