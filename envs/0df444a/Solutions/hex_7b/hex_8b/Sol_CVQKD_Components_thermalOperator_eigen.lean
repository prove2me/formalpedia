-- Prove2me | solution 1 for CVQKD.Components.thermalOperator_eigen
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:42.690131+00:00
-- url     : https://prove2.me/submissions/8ba53a45-73fe-4175-b2f4-329185b2a695

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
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

theorem solution {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    operator (thermalOperator r) (oneModeBasis k) = (thermalWeight r k : ℂ) • oneModeBasis k := by
  have h := (ContinuousLinearMap.apply ℂ (Space (Fin 1)) (oneModeBasis k)).hasSum
    ((operatorCLM (H := Space (Fin 1))).hasSum (thermalOperator_hasSum hr0 hr1))
  change HasSum (fun j => operator (thermalTerm r j) (oneModeBasis k))
    (operator (thermalOperator r) (oneModeBasis k)) at h
  have he (j : ℕ) : operator (thermalTerm r j) (oneModeBasis k) =
      if j = k then (thermalWeight r k : ℂ) • oneModeBasis k else 0 := by
    rw [thermalTerm, map_smul, rankOneHermitian_operator, smul_apply,
      rankOne_apply, oneModeBasis_inner]
    by_cases hj : j = k
    · subst j; simp
    · simp [hj]
  simp only [he] at h
  exact h.unique (hasSum_ite_eq k _)
