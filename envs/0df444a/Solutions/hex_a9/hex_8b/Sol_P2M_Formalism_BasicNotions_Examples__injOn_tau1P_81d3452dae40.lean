-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__injOn_tau1P_81d3452dae40
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:39:24.964356+00:00
-- url     : https://prove2.me/submissions/d4280af9-d254-4d66-8ef7-f5f54ebfa161

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Theorems.hex_ca.hex_ad.Thm_P2M_Formalism_BasicNotions_Examples__tau1P_injective_dd0f72dc6a59
import Theorems.hex_2a.hex_9e.Thm_P2M_Formalism_BasicNotions_Examples__tau1P_mul_gPsi_pow_00b9b5d9f15c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
variable (D : D7) {p : ℕ}
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (S : Served D.host p) (B : Set (HH D))
    (hB : ∀ t ∈ B, ∀ t' ∈ B, ∀ i : ℕ, t' = t + i • hP D p → t' = t) :
    Set.InjOn (fun x => (QuotientGroup.mk x : Quo (gPsi S))) (tau1P D.R.toFrame '' B) := by
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ h
  have h1 : (tau1P D.R.toFrame t)⁻¹ * tau1P D.R.toFrame t' ∈ Subgroup.zpowers (gPsi S) := QuotientGroup.eq.mp h
  rw [← mem_powers_iff_mem_zpowers] at h1
  obtain ⟨i, hi⟩ := h1
  have h2 : tau1P D.R.toFrame t' = tau1P D.R.toFrame t * gPsi S ^ i := by
    have hi' : gPsi S ^ i = (tau1P D.R.toFrame t)⁻¹ * tau1P D.R.toFrame t' := hi
    rw [hi', mul_inv_cancel_left]
  rw [tau1P_mul_gPsi_pow] at h2
  rw [hB t ht t' ht' i (tau1P_injective _ h2)]
end Formalism.BasicNotions.Examples₂
