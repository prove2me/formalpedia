-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal_orderOf__E_e3a4d84f17c3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:06:07.255701+00:00
-- url     : https://prove2.me/submissions/2d5aef03-51af-4583-acc5-b1fc7a0b6bb8

import Mathlib
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
import Theorems.hex_cc.hex_0e.Thm_P2M_Formalism_L2_LocGap_Gal__E_pow_eq_one_iff_af9fc7dc500d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution (K : FinExt l) : orderOf (σE K) = Module.finrank ℚ_[l] ↥(K0 K) := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one ((σE_pow_eq_one_iff K _).2 dvd_rfl)
  · exact (σE_pow_eq_one_iff K _).1 (pow_orderOf_eq_one _)
end Formalism.L2.LocGap.Gal
