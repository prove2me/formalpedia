-- Prove2me | solution 1 for UnitaryThetaMoves.norm_chi_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:45:27.514478+00:00
-- url     : https://prove2.me/submissions/bee15b48-1e53-45e7-99be-b4d2ab16378a

import Mathlib
import Definitions.hex_61.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_IdxSmith
import Definitions.hex_40.hex_76.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_ThirdMomentLaw
import Theorems.hex_2c.hex_41.Thm_UnitaryThetaMoves_norm_units_zpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UnitaryThetaMoves
variable {C : Type*} [NormedField C] {Γ : Type*} [CommGroup Γ]
variable {V : Type*} [Fintype V]
namespace UnitaryThetaMoves
theorem _root_.solution (χ : Γ →* Cˣ) (t : V → Γ) (Q : V → ℕ) (a : V → ℤ)
    (ht : ∀ v, ‖((χ (t v) : Cˣ) : C)‖ = ‖(Q v : C)‖) :
    ‖((χ (∏ v, t v ^ a v) : Cˣ) : C)‖ = ∏ v, ‖(Q v : C)‖ ^ a v := by
  first
  | (rw [map_prod, Units.coe_prod, norm_prod]
     refine Finset.prod_congr rfl fun v _ => ?_
     rw [map_zpow, norm_units_zpow, ht v])
  | (simp [map_prod, norm_prod, norm_units_zpow, ht])
end UnitaryThetaMoves
