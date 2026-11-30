-- Prove2me | solution 1 for GlobalTheory.Harm.pow_smul_mem_Ha
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:29:10.28251+00:00
-- url     : https://prove2.me/submissions/a0e82858-fa0f-4892-b336-9d9201937abc

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_d0.hex_2e.Thm_GlobalTheory_Harm_pow_smul_mem_symO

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
theorem _root_.solution [Fintype T] {M : ℤ} (h : ∀ v ∈ Λ, M • v ∈ Λ') (hP : P ∈ Ha τ c c' Λ) :
    (M : 𝓞 K) ^ typeDegree c c' • P ∈ Ha τ c c' Λ' :=
  ⟨((rowHighest K c c').restrictScalars (𝓞 K)).smul_mem _ hP.1,
    pow_smul_mem_symO τ h (isHomogeneous_of_mem_rowHighest hP.1) hP.2⟩
end GlobalTheory.Harm
