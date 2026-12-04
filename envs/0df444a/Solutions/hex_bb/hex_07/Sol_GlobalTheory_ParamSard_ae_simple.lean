-- Prove2me | solution 1 for GlobalTheory.ParamSard.ae_simple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:10:37.692157+00:00
-- url     : https://prove2.me/submissions/cde157a3-a8be-43fa-840b-f5c043c4840f

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_eb.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_KappaStatementHolds
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_d6.hex_eb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfE
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_d5.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AeCoefficientsCommonZerosSimple
import Theorems.hex_d4.hex_d9.Thm_GlobalTheory_ParamSard_ae_simple_col

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.ParamSard
namespace GlobalTheory.ParamSard
theorem _root_.solution {n N : ℕ} (U : Set (EuclideanSpace ℂ (Fin n))) (hU : IsOpen U)
    (w : Fin N → EuclideanSpace ℂ (Fin n) → ℂ) (hw : ∀ j, DifferentiableOn ℂ (w j) U) :
    ∀ᵐ t : Fin (n + 1) × Fin N → ℂ, ∀ z ∈ U, ∑ j, t (0, j) * w j z ≠ 0 →
      (∀ k : Fin n, ∑ j, t (k.succ, j) * w j z = 0) →
      (fderiv ℂ (fun y => (WithLp.toLp 2 fun k : Fin n =>
        (∑ j, t (k.succ, j) * w j y) / ∑ j, t (0, j) * w j y : EuclideanSpace ℂ (Fin n))) z).det ≠ 0 := by
  filter_upwards [ae_all_iff.2 (ae_simple_col U hU w hw)] with t ht z hz h0 hk
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  exact ht j z hz (right_ne_zero_of_mul hj) h0 hk
end GlobalTheory.ParamSard
