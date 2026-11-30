-- Prove2me | solution 1 for GlobalTheory.Harm.map_pushLetters_symO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:40:49.028408+00:00
-- url     : https://prove2.me/submissions/de03675e-59c5-4c51-befa-5221f89b2fc6

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_8c.hex_03.Thm_GlobalTheory_Harm_xForm_mem_symO
import Theorems.hex_fc.hex_5f.Thm_GlobalTheory_Harm_yForm_mem_symO
import Theorems.hex_e8.hex_c1.Thm_GlobalTheory_Harm_symO_le_iff
import Theorems.hex_66.hex_a1.Thm_GlobalTheory_Harm_pushLetters_xForm
import Theorems.hex_95.hex_d2.Thm_GlobalTheory_Harm_pushLetters_yForm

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
theorem _root_.solution (A : Matrix (Fin n) (Fin n) E) (Λ : Submodule (𝓞 E) (Fin n → E)) :
    (symO p q τ Λ).map ((pushLetters p q τ A).restrictScalars (𝓞 K)) =
      symO p q τ (Λ.map (A.mulVecLin.restrictScalars (𝓞 E))) := by
  apply le_antisymm
  · rw [Subalgebra.map_le, symO_le_iff]
    refine ⟨fun t a v hv => ?_, fun t b v hv => ?_⟩
    · rw [Subalgebra.mem_comap, AlgHom.restrictScalars_apply, pushLetters_xForm]
      exact xForm_mem_symO τ t a (Submodule.mem_map_of_mem hv)
    · rw [Subalgebra.mem_comap, AlgHom.restrictScalars_apply, pushLetters_yForm]
      exact yForm_mem_symO τ t b (Submodule.mem_map_of_mem hv)
  · rw [symO_le_iff]
    constructor
    · rintro t a _ ⟨v, hv, rfl⟩
      exact ⟨_, xForm_mem_symO τ t a hv, pushLetters_xForm τ A t a v⟩
    · rintro t b _ ⟨v, hv, rfl⟩
      exact ⟨_, yForm_mem_symO τ t b hv, pushLetters_yForm τ A t b v⟩
end GlobalTheory.Harm
