-- Prove2me | solution 1 for GlobalTheory.SliceForm.l2O_le_supN_of_measure_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:31:07.462943+00:00
-- url     : https://prove2.me/submissions/dc56fecd-d882-4cea-a00b-138478be039f

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_b0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupNormWordSumSubLeAndDerivativeCost
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_c7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelModerateGrowthWithSeminorms
import Definitions.hex_e6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFunctionProductsSlicesOrthogonalDecompositiStatement
import Definitions.hex_01.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorOrthSummandSlicesSobolevBounded
import Theorems.hex_72.hex_ff.Thm_GlobalTheory_Size_l2O_sq_eq_lintegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.SliceForm
open GlobalTheory.Size GlobalTheory.OrientedHeis GlobalTheory.FockCompare
variable {D : D7} {S A B T : HSp D}
namespace GlobalTheory.SliceForm
theorem _root_.solution {μ : Measure (WO S T)} {𝓕 : Set (WO S T)} (h1 : μ 𝓕 = 1) (φ : WO S T → ℂ) :
    l2O μ 𝓕 φ ≤ supN φ := by
  have h : l2O μ 𝓕 φ ^ 2 ≤ supN φ ^ 2 := by
    rw [l2O_sq_eq_lintegral]
    calc ∫⁻ w in 𝓕, ‖φ w‖ₑ ^ 2 ∂μ ≤ ∫⁻ _ in 𝓕, supN φ ^ 2 ∂μ :=
          lintegral_mono fun w => by gcongr; exact le_iSup (fun w => ‖φ w‖ₑ) w
      _ = supN φ ^ 2 := by rw [setLIntegral_const, h1, mul_one]
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h
end GlobalTheory.SliceForm
