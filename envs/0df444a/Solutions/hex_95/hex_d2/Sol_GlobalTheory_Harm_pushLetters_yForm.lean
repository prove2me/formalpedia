-- Prove2me | solution 1 for GlobalTheory.Harm.pushLetters_yForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:31:51.153617+00:00
-- url     : https://prove2.me/submissions/b0c7c9c8-1ba3-41e7-9a09-0adae1ed92f6

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_f2.hex_2a.Thm_GlobalTheory_Harm_ccHom_apply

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
theorem _root_.solution (A : Matrix (Fin n) (Fin n) E) (t : T) (b : Fin q) (v : Fin n → E) :
    pushLetters p q τ A (yForm t b fun k => τ t (cc (v k))) =
      yForm t b fun k => τ t (cc ((A *ᵥ v) k)) := by
  rw [pushLetters, colSubst_yForm]
  congr 1; funext k; simp [mulVec, dotProduct, ← ccHom_apply]
end GlobalTheory.Harm
