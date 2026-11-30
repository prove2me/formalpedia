-- Prove2me | solution 1 for GlobalTheory.Harm.coeffForm_mem_rowHighest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:58:51.628951+00:00
-- url     : https://prove2.me/submissions/06fd8ed5-ce9e-4af3-9ad8-0473b4f6797d

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Theorems.hex_07.hex_4a.Thm_GlobalTheory_Harm_coeff_coeffForm
import Theorems.hex_bd.hex_e8.Thm_GlobalTheory_Harm_coeffForm_comm
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_c6.hex_8a.Thm_GlobalTheory_Harm_map_rowAdd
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
variable {F K σ : Type*} [Field F] [CommRing K] [Algebra F K]
variable {T κ : Type*} [Fintype κ] {p q : ℕ}
namespace GlobalTheory.Harm
theorem _root_.solution (φ : K →ₗ[F] F) {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ}
    {P : Poly K T p q κ} (hP : P ∈ rowHighest K c c') : coeffForm φ P ∈ rowHighest F c c' := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_rowHighest_iff_rowAdd.1 hP
  refine mem_rowHighest_iff_rowAdd.2 ⟨fun t a b => ?_, fun t r m hm => h₂ t r fun e => hm ?_,
    fun t r r' hr s => ?_⟩
  · rw [← coeffForm_comm φ _ _ (map_laplacian _ t a b), h₁, map_zero]
  · rw [coeff_coeffForm, e, map_zero]
  · have := coeffForm_comm φ (rowAdd t r r' (s : F)).toLinearMap
      (rowAdd t r r' (s : K)).toLinearMap
      (fun Q => by simpa using map_rowAdd (algebraMap F K) t r r' (s : F) Q) P
    simpa [h₃ t r r' hr s] using this.symm
end GlobalTheory.Harm
