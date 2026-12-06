-- Prove2me | solution 1 for GlobalTheory.EisMidHtScale.eventually_nnnorm_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:50:29.878433+00:00
-- url     : https://prove2.me/submissions/78bd38a9-6a81-4305-8ea1-c10e9c4c92f6

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_80.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyLocalLatticeCompletionEqCoordinateLatt
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_ff.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightSmulInvariant
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_8b.hex_c2.Thm_GlobalTheory_AdelicU_Cofinite_eventually_mem_intLoc_iff_repr
import Theorems.hex_03.hex_3d.Thm_GlobalTheory_Doubling_absE_apply
import Theorems.hex_ca.hex_41.Thm_GlobalTheory_Doubling_absE_inclR
import Theorems.hex_f7.hex_3d.Thm_GlobalTheory_Doubling_absEv_apply
import Theorems.hex_ab.hex_20.Thm_GlobalTheory_Doubling_absEw_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.EisMidHtScale
open GlobalTheory.Doubling (absEv absEw absE_apply absEv_apply absEw_apply unitFin unitInf finite_mulSupport_absEv absE_inclR)
open GlobalTheory.EisMidHt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.EisMidHtScale
theorem _root_.solution :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ y ∈ intLoc F E v, ‖Algebra.norm (Fv F v) y‖₊ ≤ 1 := by
  let b := Module.finBasis F E
  filter_upwards [GlobalTheory.AdelicU.Cofinite.eventually_mem_intLoc_iff_repr b,
    eventually_all.2 fun k => eventually_one_tmul_mem_intLoc (F := F) (b k)] with v hv hb y hy
  let B := Algebra.TensorProduct.basis (Fv F v) b
  have hM : ∀ i j, Algebra.leftMulMatrix B y i j ∈ v.adicCompletionIntegers F := fun i j => by
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    refine (hv _).1 (mul_mem hy ?_) i
    rw [Algebra.TensorProduct.basis_apply]
    exact hb j
  have hdet : (Algebra.leftMulMatrix B y).det ∈ v.adicCompletionIntegers F := by
    rw [Matrix.det_apply]
    exact sum_mem fun σ _ => by
      rw [Units.smul_def]
      exact zsmul_mem (prod_mem fun i _ => hM _ _) _
  rw [Algebra.norm_eq_matrix_det B, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
  exact Valued.toNormedField.norm_le_one_iff.2 hdet
end GlobalTheory.EisMidHtScale
