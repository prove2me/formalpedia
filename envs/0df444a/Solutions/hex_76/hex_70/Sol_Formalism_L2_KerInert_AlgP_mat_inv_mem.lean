-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.mat_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:37:17.759683+00:00
-- url     : https://prove2.me/submissions/57eaa583-3a2f-47bd-ae09-82019afa13ad

import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_73.hex_9c.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_TopsChoicePartA
import Definitions.hex_4b.hex_26.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgTrans
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4 kernel4 alphaQ stdH matH)
open Formalism.L2.KerInert.AlgP
variable {W : Type} [Fintype W] [DecidableEq W]
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (K : IntermediateField ℚ ℂ) {m : Type} [Fintype m] [DecidableEq m] (A Bm : Matrix m m ℂ)
    (hAB : A * Bm = 1) (hA : ∀ i j, A i j ∈ K) : ∀ i j, Bm i j ∈ K := by
  let φ : K →+* ℂ := algebraMap K ℂ
  let AK : Matrix m m K := fun i j => ⟨A i j, hA i j⟩
  have hmap : AK.map φ = A := by
    ext i j
    rfl
  have hdA : A.det ≠ 0 := by
    intro h
    have h1 := congrArg Matrix.det hAB
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hdet : IsUnit AK.det := by
    refine isUnit_iff_ne_zero.2 fun h => hdA ?_
    rw [← hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero]
  have h2 : A * (AK⁻¹).map φ = 1 := by
    rw [← hmap, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have h3 : Bm * A = 1 := mul_eq_one_comm.mp hAB
  have hB : Bm = (AK⁻¹).map φ := by
    calc Bm = Bm * (A * (AK⁻¹).map φ) := by rw [h2, Matrix.mul_one]
      _ = (AK⁻¹).map φ := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  intro i j
  rw [hB]
  exact (AK⁻¹ i j).2
end Formalism.L2.KerInert.AlgP
