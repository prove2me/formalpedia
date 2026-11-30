-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vpK_inv_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:06:48.392141+00:00
-- url     : https://prove2.me/submissions/2182fb5a-1de5-469f-a68a-301b8a0f6936

import Definitions.hex_16.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PlaceB
import Definitions.hex_cb.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DescentCore
import Definitions.hex_cb.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (h0 : vpK X ≠ 0) : (vpK X)⁻¹ ∉ RK X := by
  intro h
  obtain ⟨o, ho⟩ := RingHom.mem_range.mp (show (vpK X)⁻¹ ∈ (algebraMap X.G.O X.G.Kf).range from h)
  have hu : IsUnit (1 - X.vp * o) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      (mem_nonunits_iff.mpr fun h' => X.unif.1 (isUnit_of_mul_isUnit_left h'))
  have h1 : algebraMap X.G.O X.G.Kf (1 - X.vp * o) = 0 := by
    rw [map_sub, map_one, map_mul, ho, mul_inv_cancel₀ h0, sub_self]
  exact (hu.map (algebraMap X.G.O X.G.Kf)).ne_zero h1
end Formalism.MainNotions.FormalGroupSystem.Pf
