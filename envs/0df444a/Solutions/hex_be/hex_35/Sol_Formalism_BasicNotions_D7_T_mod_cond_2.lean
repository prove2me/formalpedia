-- Prove2me | solution 2 for Formalism.BasicNotions.D7.T_mod_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:20:50.539914+00:00
-- url     : https://prove2.me/submissions/ae1f5ba6-717f-4c76-8c91-1251776578c7

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Theorems.hex_78.hex_ed.Thm_Formalism_BasicNotions_D7_T_mod_of_dvd
import Theorems.hex_2a.hex_31.Thm_Formalism_BasicNotions_D7_cond_dvd_modT
import Theorems.hex_db.hex_6f.Thm_Formalism_BasicNotions_D7_one_lt_cond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField
open Formalism.BasicNotions.D7
variable (D : D7)
namespace Formalism.BasicNotions.D7
theorem _root_.solution (u : D.what₂.Word) : (D.mem u).A.T % (D.host.QS * D.host.q * D.host.d) = 1 :=
  D.T_mod_of_dvd u D.cond_dvd_modT D.one_lt_cond
end Formalism.BasicNotions.D7
