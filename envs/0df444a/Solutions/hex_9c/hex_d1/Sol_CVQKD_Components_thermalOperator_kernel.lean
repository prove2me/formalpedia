-- Prove2me | solution 1 for CVQKD.Components.thermalOperator_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:43.414583+00:00
-- url     : https://prove2.me/submissions/a17dbc9d-c3e3-4b7d-b09c-a0608e8cb850

import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_1e.hex_86.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_count_hasSum

noncomputable section

section
/-! The literal countable one-mode thermal operator in the existing occupation
space, including zero ratio and convergence in the genuine trace norm. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace

private theorem thermalOperator_hasSum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (thermalTerm r) (thermalOperator r) :=
  densityIntegral_count_hasSum (thermalTerm_integrable hr0 hr1) (thermalTerm_positive hr0 hr1)

private theorem oneModeCoeff_conj_mul (z w : ℂ) (k : ℕ) :
    conj (opticalCoeff (oneModeAmplitude z) (oneOccupation k)) *
      opticalCoeff (oneModeAmplitude w) (oneOccupation k) =
      Complex.exp (-((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) / 2) *
        (conj z * w) ^ k / (k.factorial : ℂ) := by
  simp only [opticalCoeff, map_mul, Complex.conj_ofReal]
  calc
    _ = ((Real.exp (-‖oneModeAmplitude z‖ ^ 2 / 2) : ℂ) *
        (Real.exp (-‖oneModeAmplitude w‖ ^ 2 / 2) : ℂ)) *
          (conj (exponentialCoeff (oneModeAmplitude z) (oneOccupation k)) *
            exponentialCoeff (oneModeAmplitude w) (oneOccupation k)) := by ring
    _ = _ := by
      rw [exponentialCoeff_conj_mul]
      simp only [Fin.prod_univ_one, oneModeAmplitude_apply, oneOccupation_apply,
        oneCopyAlice_norm_sq, Complex.ofReal_exp, ← Complex.exp_add]
      have he : (((-‖z‖ ^ 2 / 2 : ℝ) : ℂ) + ((-‖w‖ ^ 2 / 2 : ℝ) : ℂ)) =
          -((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) / 2 := by push_cast; ring
      rw [he]
      ring

private theorem thermalTerm_kernel (r : ℝ) (k : ℕ) (z w : ℂ) :
    inner ℂ (oneModeCoherent z) (operator (thermalTerm r k) (oneModeCoherent w)) =
      ((1 - r : ℝ) : ℂ) * Complex.exp (-((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) / 2) *
        (((r : ℂ) * conj z * w) ^ k / (k.factorial : ℂ)) := by
  rw [thermalTerm, map_smul, rankOneHermitian_operator]
  change inner ℂ (oneModeCoherent z) ((thermalWeight r k : ℂ) •
    (rankOne ℂ (oneModeBasis k) (oneModeBasis k) (oneModeCoherent w))) = _
  rw [inner_smul_right, inner_right_rankOne_apply, oneModeBasis_eq_ket]
  simp only [oneModeCoherent, opticalCoherent_inner_occupationKet,
    occupationKet_inner_vector, opticalCoherent_apply]
  rw [oneModeCoeff_conj_mul]
  simp only [thermalWeight, Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
  ring
end CVQKD.Components
end

/-! The literal countable one-mode thermal operator in the existing occupation
space, including zero ratio and convergence in the genuine trace norm. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC InnerProductSpace

theorem solution {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (z w : ℂ) :
    inner ℂ (oneModeCoherent z) (operator (thermalOperator r) (oneModeCoherent w)) =
      ((1 - r : ℝ) : ℂ) * Complex.exp
        (-((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) / 2 + (r : ℂ) * conj z * w) := by
  have h := (innerSL ℂ (oneModeCoherent z)).hasSum
    ((ContinuousLinearMap.apply ℂ (Space (Fin 1)) (oneModeCoherent w)).hasSum
      ((operatorCLM (H := Space (Fin 1))).hasSum (thermalOperator_hasSum hr0 hr1)))
  change HasSum (fun k => inner ℂ (oneModeCoherent z)
    (operator (thermalTerm r k) (oneModeCoherent w))) _ at h
  simp only [thermalTerm_kernel] at h
  have he := (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * conj z * w)).mul_left
    (((1 - r : ℝ) : ℂ) * Complex.exp (-((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) / 2))
  rw [← Complex.exp_eq_exp_ℂ] at he
  have hh := h.unique he
  rw [mul_assoc, ← Complex.exp_add] at hh
  exact hh
