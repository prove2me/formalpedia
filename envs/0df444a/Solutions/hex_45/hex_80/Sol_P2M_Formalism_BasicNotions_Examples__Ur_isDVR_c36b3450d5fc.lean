-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_isDVR_c36b3450d5fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:42:40.982966+00:00
-- url     : https://prove2.me/submissions/5c96f309-d9b1-436c-a68d-b115d66f34cb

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
theorem _root_.solution : IsDiscreteValuationRing (ball M) := by
  have hp : 0 < ‖π‖ := norm_pos_iff.mpr h0
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨⟨π, hπ, h1.le⟩,
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _ (fun h => h0 (congrArg Subtype.val h))
      (max_eq hπ h0 h1 hD), fun {x} hx => ?_⟩
  obtain ⟨n, hn⟩ := hD x x.2.1 (fun h => hx (Subtype.ext h))
  have : 0 ≤ n := (zpow_le_one_iff_right_of_lt_one₀ hp h1).mp (hn ▸ x.2.2)
  lift n to ℕ using this
  rw [zpow_natCast, ← norm_pow] at hn
  exact ⟨n, associated_of_dvd_dvd ((dvd_iff M _ _).mpr hn.le) ((dvd_iff M _ _).mpr hn.ge)⟩
end Formalism.BasicNotions.Examples₂.Ur
