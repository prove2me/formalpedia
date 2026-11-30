-- Prove2me | solution 1 for GlobalTheory.Harm.span_Ha
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:04:20.982185+00:00
-- url     : https://prove2.me/submissions/916b7095-48a2-4994-990b-8ddeb9b64bf4

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_2c.hex_c6.Thm_GlobalTheory_Harm_exists_zsmul_mem_Ha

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
variable [NumberField K]
variable [Fintype T]
variable (c c')
namespace GlobalTheory.Harm
theorem _root_.solution (hΛ : Submodule.span E (Λ : Set (Fin n → E)) = ⊤) :
    Submodule.span K (Ha τ c c' Λ : Set (Poly K T p q (Fin n))) = rowHighest K c c' := by
  refine le_antisymm (Submodule.span_le.2 fun P hP => hP.1) fun P hP => ?_
  obtain ⟨N, hN, h⟩ := exists_zsmul_mem_Ha τ hΛ hP
  rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 hN : (N : K) ≠ 0), Int.cast_smul_eq_zsmul]
  exact Submodule.subset_span h
end GlobalTheory.Harm
