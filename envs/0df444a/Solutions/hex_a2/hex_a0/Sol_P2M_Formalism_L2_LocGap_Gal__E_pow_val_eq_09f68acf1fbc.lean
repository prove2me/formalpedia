-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal__E_pow_val_eq_09f68acf1fbc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:12:13.070603+00:00
-- url     : https://prove2.me/submissions/8cb88ba8-d05d-4447-8f90-c443fc4a9a3e

import Mathlib
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
import Theorems.hex_57.hex_0e.Thm_P2M_Formalism_L2_LocGap_Gal_orderOf__E_e3a4d84f17c3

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
theorem _root_.solution {K : FinExt l} {a b : ℕ}
    (h : (a : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) = (b : ZMod _)) : σE K ^ a = σE K ^ b := by
  rw [pow_eq_pow_iff_modEq, orderOf_σE]
  exact (ZMod.natCast_eq_natCast_iff a b _).1 h
end Formalism.L2.LocGap.Gal
