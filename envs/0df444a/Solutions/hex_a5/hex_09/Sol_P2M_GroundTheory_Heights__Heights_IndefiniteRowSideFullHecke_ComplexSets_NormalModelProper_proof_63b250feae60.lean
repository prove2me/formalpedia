-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_NormalModelProper_proof_63b250feae60
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T04:10:18.34234+00:00
-- url     : https://prove2.me/submissions/e32e5eb7-0f0c-4adf-a846-b37952a0ecf0

import Mathlib
import Definitions.hex_3c.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalModelProper
import Definitions.hex_a4.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelProper
import Theorems.hex_52.hex_51.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_isRoot_map_eval_of_mem_zeroSetIn_9b21e58aa6cf
import Theorems.hex_4d.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_norm_lt_of_isRoot_map_eval_c7fa46924b2e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MvPolynomial
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
namespace NormalModelProper
theorem _root_.solution : NormalModelProper.Statement := by
  intro n J M K hK
  choose P hPm hP using M.integral
  set f : (Fin n → ℂ) → ℝ := fun x =>
    ∑ i, ∑ j ∈ Finset.range (P i).natDegree, ‖eval x ((P i).coeff j)‖ with hf
  have hfc : Continuous f := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (MvPolynomial.continuous_eval _).norm
  obtain ⟨C, hC⟩ := hK.isCompact_closure.exists_bound_of_continuousOn hfc.continuousOn
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK
  refine isBounded_iff_forall_norm_le.2 ⟨max R (1 + C), fun w hw => ?_⟩
  obtain ⟨hwZ, hwK⟩ := hw
  have hxR : ‖firstCoords w‖ ≤ R := hR _ hwK
  have hR0 : 0 ≤ max R (1 + C) := (norm_nonneg _).trans (hxR.trans (le_max_left _ _))
  refine (pi_norm_le_iff_of_nonneg hR0).2 fun s => ?_
  rcases s with j | i
  · exact ((norm_le_pi_norm (firstCoords w) j).trans hxR).trans (le_max_left _ _)
  · have hroot := isRoot_map_eval_of_mem_zeroSetIn hwZ i (P i) (hP i)
    have hlt := norm_lt_of_isRoot_map_eval (hPm i) (firstCoords w) hroot
    have hfi : ∑ j ∈ Finset.range (P i).natDegree, ‖eval (firstCoords w) ((P i).coeff j)‖ ≤
        f (firstCoords w) :=
      Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (P i).natDegree,
        ‖eval (firstCoords w) ((P i).coeff j)‖) (fun i _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)
    have hfC : f (firstCoords w) ≤ C := by
      have := hC _ (subset_closure hwK)
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)
    exact (hlt.le.trans (by linarith)).trans (le_max_right _ _)
end NormalModelProper
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
