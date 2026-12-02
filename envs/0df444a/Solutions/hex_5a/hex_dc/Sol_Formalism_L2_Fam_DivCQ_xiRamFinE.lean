-- Prove2me | solution 1 for Formalism.L2.Fam.DivCQ.xiRamFinE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:05:50.97526+00:00
-- url     : https://prove2.me/submissions/c3b6d203-4900-47b9-abb4-924455ac32c0

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
import Theorems.hex_54.hex_cf.Thm_Formalism_L2_Host_HChar_unr_ae
import Theorems.hex_01.hex_9b.Thm_Formalism_L2_Host_unrAE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.Fam.DivCQ
theorem _root_.solution (Tp : TupTied D C nch) : XiRamFinE Tp := fun μ =>
  Filter.eventually_cofinite.1 (HChar.unr_ae (unrAE D.host.E) (Tp.xi μ))
end Formalism.L2.Fam.DivCQ
