-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_proof_76e1b6a8b94f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:50:27.070531+00:00
-- url     : https://prove2.me/submissions/0223d138-64d9-4853-a77a-86fdff7d95b5

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_88.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMetric
import Theorems.hex_76.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_secNormAt_eq_6a065535d6df
import Theorems.hex_c7.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_oldPart_mem_c1411eec72d1
import Theorems.hex_2c.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_graph_prop_68de326730a2
import Theorems.hex_b9.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_tangent_old_43b3f4049a4e
import Theorems.hex_b9.hex_21.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_leviForm_congr_0ea99d295a3a
import Theorems.hex_8f.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_isOpen_blocks_1e5899857f06
import Theorems.hex_cf.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_isSmoothHerm_graphLine_2c6232783162
import Theorems.hex_0d.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_conj_graphLine_7db8289b2338

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open PowerBlockMetric
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace PowerBlockMetric
theorem _root_.solution (hExt : SectionNormSqExtension.Statement) : PowerBlockMetric.Statement := by
  intro K _ _ ι _ Ω _ y A P0 m N v hP0 hsemi hconj hv hgen
  obtain ⟨S, hSs, hSp, hSt, hSc, hSv, hSl⟩ := hExt K ι Ω y A m N v hsemi.1 hconj hv hgen
  refine ⟨graphLine S hSp hSt N, mCoordIdeal (addBlock y v), rfl, conj_graphLine hSp hSt hSc, le_rfl,
    ⟨isSmoothHerm_graphLine hSp hSt hSs, fun z hz w hw => ?_⟩, fun z hz j => ?_⟩
  · have hU : ∀ᶠ z' in 𝓝 z, z' ∈ {z' : (Σ k, addIdx ι N k) → ℂ | ∀ k, ∃ i, z' ⟨k, i⟩ ≠ 0} :=
      isOpen_blocks.mem_nhds hz.1
    have heq : (fun z' => Real.log ((graphLine S hSp hSt N).h z')) =ᶠ[𝓝 z]
        (fun z' : (Σ k, addIdx ι N k) → ℂ =>
          Real.log (∑ j, ‖z' ⟨none, j⟩‖ ^ 2) / 2 - Real.log (S (basePart₂ z')) / 2) := by
      filter_upwards [hU] with z' hz'
      have h1 := newSq_pos hz'
      have h2 := hSp (basePart₂ z') (fun k => hz' (some k))
      show Real.log (Real.sqrt (addedBlockNormSq z') / Real.sqrt (S (basePart₂ z'))) = _
      rw [Real.log_div (Real.sqrt_pos.mpr h1).ne' (Real.sqrt_pos.mpr h2).ne', Real.log_sqrt h1.le,
        Real.log_sqrt h2.le]
      rfl
    rw [leviForm_congr heq, hSl z hz w hw]
    exact mul_nonneg (Nat.cast_nonneg m)
      (hsemi.2 (basePart₂ z) (oldPart_mem hz) (basePart₂ w) (tangent_old hP0 hw))
  · obtain ⟨c, hc⟩ := graph_prop hv hgen hz
    have hx := oldPart_mem hz
    have hsn : ∀ j, secNormAt y A m (v j) (basePart₂ z) = ‖val y A m (v j) (basePart₂ z)‖ :=
      fun j => secNormAt_eq (hv j) hx
    have hT : S (basePart₂ z) = ∑ j, secNormAt y A m (v j) (basePart₂ z) ^ 2 := hSv _ hx
    have hTpos : 0 < S (basePart₂ z) := hSp _ hx.1
    have hN : addedBlockNormSq z = ‖c‖ ^ 2 * S (basePart₂ z) := by
      rw [hT, Finset.mul_sum, addedBlockNormSq]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcj : z ⟨none, j⟩ = c * val y A m (v j) (basePart₂ z) := hc j
      rw [hcj, norm_mul, mul_pow, hsn]
    have hB : (graphLine S hSp hSt N).h z = ‖c‖ := by
      show Real.sqrt (addedBlockNormSq z) / Real.sqrt (S (basePart₂ z)) = ‖c‖
      rw [hN, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_div_assoc,
        div_self (Real.sqrt_pos.mpr hTpos).ne', mul_one]
    rw [hB, hc j, norm_mul, hsn j, mul_comm]
end PowerBlockMetric
end GroundTheory.Heights₂.Heights.HilbertSamuel
