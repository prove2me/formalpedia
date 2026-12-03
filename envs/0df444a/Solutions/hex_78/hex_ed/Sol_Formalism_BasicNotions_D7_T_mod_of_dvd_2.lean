-- Prove2me | solution 2 for Formalism.BasicNotions.D7.T_mod_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:11:24.886526+00:00
-- url     : https://prove2.me/submissions/c667f291-c1ee-4584-8b77-d897760442b9

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Theorems.hex_af.hex_f0.Thm_Formalism_BasicNotions_D7_T_modEq_of_dvd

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
theorem _root_.solution (u : D.what₂.Word) {a : ℕ} (ha : a ∣ D.modT) (h1 : 1 < a) : (D.mem u).A.T % a = 1 := by
  have h := D.T_modEq_of_dvd u ha
  rwa [Nat.ModEq, Nat.mod_eq_of_lt h1] at h
end Formalism.BasicNotions.D7
