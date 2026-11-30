-- Prove2me | solution 1 for GlobalTheory.Harm.rowHighest_le_span_colWord_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:12:19.501705+00:00
-- url     : https://prove2.me/submissions/062085b6-1a6a-417c-bbc6-8397fefb34b3

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Theorems.hex_a1.hex_ac.Thm_GlobalTheory_Harm_fockInner_colLie
import Theorems.hex_86.hex_7a.Thm_GlobalTheory_Harm_colWord_mem_rowHighest
import Theorems.hex_26.hex_27.Thm_GlobalTheory_Harm_colLie_mem_span_colWord
import Theorems.hex_e7.hex_23.Thm_GlobalTheory_Harm_basePoly_mem_of_colLie_stable
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_b2.hex_50.Thm_GlobalTheory_Harm_basePoly_ne_zero
import Theorems.hex_f0.hex_ac.Thm_GlobalTheory_Harm_colLie_mem_of_colAct_mem
import Theorems.hex_98.hex_8f.Thm_GlobalTheory_Harm_exists_fockInner_sub_eq_zero
import Theorems.hex_4e.hex_f3.Thm_GlobalTheory_MvPoly_fockInner_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial Matrix TensorProduct
open GlobalTheory.MvPoly
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T κ : Type*} {p q n : ℕ}
variable [Fintype T] (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
namespace GlobalTheory.Harm
theorem _root_.solution :
    rowHighest ℂ c c' ≤ Submodule.span ℂ (Set.range (colWord ℂ h c c')) := by
  have hself (P : Poly ℂ T p q (Fin n)) (hP : fockInner P P = 0) : P = 0 := by
    rw [fockInner_self] at hP
    exact fockNormSq_eq_zero.mp (RCLike.ofReal_eq_zero.mp hP)
  set U := Submodule.span ℂ (Set.range (colWord ℂ h c c')) with hU
  have hUle : U ≤ rowHighest ℂ c c' :=
    Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; exact colWord_mem_rowHighest h c c' w)
  have := Submodule.finiteDimensional_of_le hUle
  let W : Submodule ℂ (Poly ℂ T p q (Fin n)) :=
    rowHighest ℂ c c' ⊓ ⨅ u ∈ U, LinearMap.ker ((fockInnerₛₗ _ ℂ).flip u)
  have hW (P) : P ∈ W ↔ P ∈ rowHighest ℂ c c' ∧ ∀ u ∈ U, fockInner P u = 0 := by
    simp [W, Submodule.mem_iInf]
  have hW0 : W = ⊥ := by
    by_contra hW0
    have := basePoly_mem_of_colLie_stable h c c' W inf_le_left (fun t k l w hw => ?_) hW0
    · exact basePoly_ne_zero h c c'
        (hself _ (((hW _).1 this).2 _ (Submodule.subset_span ⟨[], rfl⟩)))
    · rw [hW] at hw ⊢
      refine ⟨colLie_mem_of_colAct_mem _ (fun g _ hP => colAct_mem_rowHighest g hP) t k l hw.1,
        fun u hu => ?_⟩
      rw [fockInner_colLie]
      exact hw.2 _ (colLie_mem_span_colWord h c c' t l k hu)
  intro P hP
  obtain ⟨Q, hQ, hperp⟩ := exists_fockInner_sub_eq_zero U P
  have : P - Q ∈ W := (hW _).2 ⟨sub_mem hP (hUle hQ), hperp⟩
  rw [hW0, Submodule.mem_bot, sub_eq_zero] at this
  exact this ▸ hQ
end GlobalTheory.Harm
