-- Prove2me | solution 1 for CVQKD.Purification.haarTwirl_positive
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:26.443113+00:00
-- url     : https://prove2.me/submissions/453d8276-f9e2-4771-8499-070ee2704733

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_b4.hex_49.Def_CVQKD_Purification_FiniteConvexity
import Definitions.hex_b6.hex_b5.Def_CVQKD_Purification_FiniteTwirl
import Definitions.hex_f8.hex_d4.Def_CVQKD_Purification_HaarMeasure
import Theorems.hex_5b.hex_21.Thm_MatrixMap_IsCompletelyPositive_IsPositive
import Theorems.hex_68.hex_8b.Thm_MatrixMap_IsCompletelyPositive_sum
import Theorems.hex_ab.hex_a6.Thm_MatrixMap_conj_isCompletelyPositive

noncomputable section

section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Set MeasureTheory Matrix
namespace CVQKD.Purification
variable {I : Type*} [Fintype I] [DecidableEq I]

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]
  (W : G →* Matrix.unitaryGroup I ℂ)

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
private theorem haarTwirl_completelyPositive (hW : Continuous W) :
    MatrixMap.IsCompletelyPositive (haarTwirl μ W).toLinearMap := by
  obtain ⟨m, _, U, p, hp, _, heq⟩ := haarTwirl_uniform_finite μ W hW
  have hlin : (haarTwirl μ W).toLinearMap =
      ∑ j, (p j : ℂ) • MatrixMap.conj (W (U j)).val := by
    ext M : 1
    simpa only [ContinuousLinearMap.coe_coe, LinearMap.sum_apply, LinearMap.smul_apply,
      MatrixMap.conj_apply, Complex.coe_smul] using heq M
  rw [hlin]
  exact MatrixMap.IsCompletelyPositive_sum _ fun j =>
    (MatrixMap.conj_isCompletelyPositive (W (U j)).val).smul (by exact_mod_cast hp j)
end CVQKD.Purification
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Set MeasureTheory Matrix
open CVQKD
open CVQKD.Purification
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]
  (W : G →* Matrix.unitaryGroup I ℂ)
omit [IsTopologicalGroup G] [SecondCountableTopology G]

theorem solution (hW : Continuous W) {M : Matrix I I ℂ} (hM : M.PosSemidef) :
    (haarTwirl μ W M).PosSemidef :=
  (haarTwirl_completelyPositive μ W hW).IsPositive hM
