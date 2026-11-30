-- Prove2me | solution 1 for GlobalTheory.Harm.exists_zsmul_mem_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:09:37.702435+00:00
-- url     : https://prove2.me/submissions/a0851c0a-5dea-4d6a-bce6-98e8f10636e5

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous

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
omit [IsCMField E]
namespace GlobalTheory.Harm
theorem _root_.solution {v : Fin n → E} (hv : v ∈ Submodule.span E (Λ : Set _)) :
    ∃ N : ℤ, N ≠ 0 ∧ N • v ∈ Λ := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact ⟨1, one_ne_zero, by simpa using hv⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨M, hM, hv⟩ := hv
    obtain ⟨N, hN, hw⟩ := hw
    refine ⟨M * N, mul_ne_zero hM hN, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact zsmul_mem hv N
    · rw [mul_smul]; exact zsmul_mem hw M
  | smul r v _ hv =>
    obtain ⟨N, hN, hv⟩ := hv
    have : Algebra.IsAlgebraic ℤ E := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
    obtain ⟨M, hM, hr⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) r).exists_integral_multiple
    refine ⟨M * N, mul_ne_zero hM hN, ?_⟩
    have := Λ.smul_mem (⟨M • r, hr⟩ : 𝓞 E) hv
    convert this using 1
    change _ = (M • r) • N • v
    rw [smul_assoc, smul_comm r N v, mul_smul]
end GlobalTheory.Harm
