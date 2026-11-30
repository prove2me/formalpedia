-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_isAdic_eeae974d2976
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:42:36.20451+00:00
-- url     : https://prove2.me/submissions/7a23cc5a-92a0-430e-bdb1-0ac996e04376

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing
import Theorems.hex_38.hex_29.Thm_P2M_Formalism_BasicNotions_Examples__Ur_max_eq_3d9af3868f7f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
variable {M} {π : C} (hπ : π ∈ M) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hD : Disc M π)
include hπ h0 h1 hD
namespace Formalism.BasicNotions.Examples₂.Ur
theorem _root_.solution : IsAdic (maximalIdeal (ball M)) := by
  have hp : 0 < ‖π‖ := norm_pos_iff.mpr h0
  have key : ∀ n : ℕ, ((maximalIdeal (ball M) ^ n : Ideal (ball M)) : Set (ball M)) =
      Metric.closedBall 0 (‖π‖ ^ n) := fun n => by
    ext a
    rw [max_eq hπ h0 h1 hD, Ideal.span_singleton_pow, SetLike.mem_coe, Ideal.mem_span_singleton, dvd_iff,
      Metric.mem_closedBall, Subtype.dist_eq, ZeroMemClass.coe_zero, dist_zero_right, ← norm_pow]
    rfl
  refine isAdic_iff.mpr ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [key]; exact IsUltrametricDist.isOpen_closedBall _ (pow_pos hp n).ne'
  · obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h1
    exact ⟨n, by rw [key]; exact (Metric.closedBall_subset_ball hn).trans h⟩
end Formalism.BasicNotions.Examples₂.Ur
