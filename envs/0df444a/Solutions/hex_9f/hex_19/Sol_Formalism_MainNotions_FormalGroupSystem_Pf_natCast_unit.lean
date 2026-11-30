-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.natCast_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:29:06.350068+00:00
-- url     : https://prove2.me/submissions/eb507674-acca-4757-b278-2113a0aef6bf

import Definitions.hex_a8.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InClassOfExp
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (m : ℕ) (hm : ¬ p ∣ m) :
    ∃ w : WW p, (m : K') * algebraMap (K0 p) K' (algebraMap (WW p) (K0 p) w) = 1 := by
  have h := map_natCast (WittVector.constantCoeff (p := p) (R := kb p)) m
  have h' : ((m : WW p)).coeff 0 = (m : kb p) := h
  have hc : ((m : WW p)).coeff 0 ≠ 0 := by
    rw [h']
    exact (CharP.cast_eq_zero_iff (kb p) p m).not.mpr hm
  have hu : IsUnit (m : WW p) := WittVector.isUnit_of_coeff_zero_ne_zero (p := p) _ hc
  refine ⟨↑hu.unit⁻¹, ?_⟩
  rw [← map_natCast (algebraMap (K0 p) K') m, ← map_natCast (algebraMap (WW p) (K0 p)) m, ← map_mul,
    ← map_mul, hu.mul_val_inv, map_one, map_one]
end Formalism.MainNotions.FormalGroupSystem.Pf
