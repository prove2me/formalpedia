-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_tangent_old_43b3f4049a4e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:46:31.425133+00:00
-- url     : https://prove2.me/submissions/1abc8017-ffb3-4e6f-906a-194ba1bef30e

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_88.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMetric
import Theorems.hex_a0.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_oldIdx_injective_ff585c7742db
import Theorems.hex_10.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_rename_mem_c94fcd2dce97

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
theorem _root_.solution {y : (Σ k, ι k) → Ω} {N : ℕ} {v : Fin N → Ω} {P0 : Ideal (MRing ι)}
    (hP0 : P0 ≤ mCoordIdeal y) {z w : (Σ k, addIdx ι N k) → ℂ}
    (hw : IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal (addBlock y v)) z w) :
    IsConeTangent (Int.castRingHom ℂ) P0 (basePart₂ z) (basePart₂ w) := by
  classical
  intro f hf
  refine Eq.trans ?_ (hw _ (rename_mem v (hP0 hf)))
  refine Fintype.sum_of_injective (oldIdx N) (oldIdx_injective N) _ _ (fun p hp => ?_) (fun p => ?_)
  · have h0 : pderiv p (map (Int.castRingHom ℂ) (rename (oldIdx N) f)) = 0 := by
      rw [map_rename]
      apply pderiv_eq_zero_of_notMem_vars
      intro hmem
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
      exact hp ⟨q, rfl⟩
    rw [h0, map_zero, zero_mul]
  · rw [map_rename, pderiv_rename (oldIdx_injective N), eval_rename]
    rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
