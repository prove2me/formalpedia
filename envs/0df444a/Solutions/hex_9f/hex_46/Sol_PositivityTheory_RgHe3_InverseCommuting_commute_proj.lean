-- Prove2me | solution 1 for PositivityTheory.RgHe3.InverseCommuting.commute_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:01:08.62381+00:00
-- url     : https://prove2.me/submissions/23c813a9-07d2-4c67-a4fe-36254d99c888

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_84.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_ProjectionCommutation_InverseHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open PositivityTheory.RgHe3.InverseCommuting
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace PositivityTheory.RgHe3.InverseCommuting
theorem _root_.solution (K : Submodule ℂ H) [K.HasOrthogonalProjection] (A : H →L[ℂ] H)
    (hA : ∀ x ∈ K, A x ∈ K) (hA' : ∀ x ∈ K, ContinuousLinearMap.adjoint A x ∈ K) :
    Commute K.starProjection A := by
  have hPmem : ∀ v : H, K.starProjection v ∈ K := by
    intro v
    rw [Submodule.starProjection_apply]
    exact Submodule.coe_mem _
  have hzero : ∀ v ∈ Kᗮ, K.starProjection v = 0 := by
    intro v hv
    rw [Submodule.starProjection_apply, Submodule.coe_eq_zero]
    exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hv
  show K.starProjection * A = A * K.starProjection
  ext x
  simp only [ContinuousLinearMap.mul_apply]
  have hw : x - K.starProjection x ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
  have hAw : A (x - K.starProjection x) ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro k hk
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact (Submodule.mem_orthogonal _ _).1 hw _ (hA' k hk)
  have e1 : K.starProjection (A (K.starProjection x)) = A (K.starProjection x) :=
    Submodule.starProjection_eq_self_iff.2 (hA _ (hPmem x))
  have e2 := hzero _ hAw
  have hx : x = K.starProjection x + (x - K.starProjection x) := by abel
  calc K.starProjection (A x)
      = K.starProjection (A (K.starProjection x)) + K.starProjection (A (x - K.starProjection x)) := by
        conv_lhs => rw [hx]
        rw [map_add, map_add]
    _ = A (K.starProjection x) := by rw [e1, e2, add_zero]
end PositivityTheory.RgHe3.InverseCommuting
