-- Prove2me | solution 1 for GlobalTheory.WpSeries.exists_wpSer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:12:07.010638+00:00
-- url     : https://prove2.me/submissions/b3fb5fed-e542-4df9-8503-fa0c6dea07a6

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_eb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsWeierstrassPSeriesAndSigmaStarQuotientSeri
import Theorems.hex_7c.hex_2c.Thm_P2M_GlobalTheory_WpSeries_tay_congr__4b161ad1257a
import Theorems.hex_c9.hex_1b.Thm_GlobalTheory_WpSeries_tay_sub
import Theorems.hex_c5.hex_a6.Thm_GlobalTheory_WpSeries_tay_mul
import Theorems.hex_2f.hex_f6.Thm_GlobalTheory_WpSeries_tay_const
import Theorems.hex_32.hex_b9.Thm_GlobalTheory_WpSeries_tay_id
import Theorems.hex_67.hex_20.Thm_GlobalTheory_WpSeries_tay_pow
import Theorems.hex_63.hex_e9.Thm_GlobalTheory_WpSeries_analyticAt_sqWp
import Theorems.hex_23.hex_5a.Thm_GlobalTheory_WpSeries_sqWp_eq
import Theorems.hex_bd.hex_fa.Thm_GlobalTheory_WpSeries_eventually_notMem
import Theorems.hex_83.hex_51.Thm_GlobalTheory_WpSeries_isWpSer_sqWp
import Theorems.hex_b2.hex_c7.Thm_GlobalTheory_EvenTheta_IsLat_differentiable
import Theorems.hex_e1.hex_5e.Thm_GlobalTheory_EvenTheta_IsLat_differentiable_sqTh
import Theorems.hex_31.hex_13.Thm_GlobalTheory_EvenTheta_IsLat_sqTh_eq
import Theorems.hex_84.hex_79.Thm_GlobalTheory_LatticeInvariants_g2_eq
import Theorems.hex_22.hex_98.Thm_GlobalTheory_LatticeInvariants_lattice_invariant_g3_eq
import Theorems.hex_58.hex_24.Thm_GlobalTheory_LatticeInvariants_wpF_eq
import Theorems.hex_13.hex_a9.Thm_GlobalTheory_OddTheta_exists_periodPair
import Theorems.hex_25.hex_8a.Thm_GlobalTheory_OddTheta_wpF_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.WpSeries
variable {f g : ℂ → ℂ}
namespace GlobalTheory.WpSeries
theorem _root_.solution : ∀ Λ : AddSubgroup ℂ, IsLat Λ → ∃ P : PowerSeries ℂ, IsWpSer (g2 Λ) (g3 Λ) P ∧ ∀ v, v ∉ Λ → PowerSeries.X ^ 2 * PowerSeries.mk (coef1 (sqTh Λ v)) = PowerSeries.mk (coef1 (sgStar Λ)) ^ 2 * lineSer P (wpF Λ v) := by
  intro Λ h
  obtain ⟨L, hL⟩ := GlobalTheory.OddTheta.exists_periodPair Λ h
  refine ⟨tay (sqWp L), ?_, fun v hv => ?_⟩
  · rw [GlobalTheory.LatticeInvariants.g2_eq hL, GlobalTheory.LatticeInvariants.lattice_invariant_g3_eq hL]
    exact isWpSer_sqWp L
  have hp := analyticAt_sqWp L
  have hi : AnalyticAt ℂ (fun z : ℂ => z) 0 := analyticAt_id
  have hs : AnalyticAt ℂ (sgStar Λ) 0 := h.differentiable.analyticAt 0
  have ht : AnalyticAt ℂ (sqTh Λ v) 0 := (h.differentiable_sqTh v).analyticAt 0
  have key := tay_congr' (f := fun z => z ^ 2 * sqTh Λ v z)
    (g := fun z => sgStar Λ z ^ 2 * (sqWp L z - wpF Λ v * z ^ 2))
    (by fun_prop) (by fun_prop) (by
      filter_upwards [eventually_notMem L, self_mem_nhdsWithin] with z h1 h2
      rw [h.sqTh_eq hv ((hL z).not.2 h1), sqWp_eq L h2, GlobalTheory.LatticeInvariants.wpF_eq hL z]
      ring)
  rw [tay_mul (hi.fun_pow 2) ht, tay_mul (hs.fun_pow 2) (by fun_prop), tay_sub hp (by fun_prop),
    tay_mul analyticAt_const (hi.fun_pow 2), tay_pow hi, tay_pow hs, tay_id, tay_const] at key
  exact key
end GlobalTheory.WpSeries
