-- Prove2me | solution 2 for Formalism.BasicNotions.D7.T_ne_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:22:53.35107+00:00
-- url     : https://prove2.me/submissions/b7a953ed-f168-4ee9-a0a1-91e7182d0570

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Theorems.hex_30.hex_5c.Thm_Formalism_BasicNotions_D7_T_mod_g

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
theorem _root_.solution (u : D.what₂.Word) (i : Fin 2) : (D.mem u).A.T ≠ D.host.g i := by
  intro h
  have h1 := D.T_mod_g u i
  rw [h, Nat.mod_self] at h1
  exact zero_ne_one h1
end Formalism.BasicNotions.D7
