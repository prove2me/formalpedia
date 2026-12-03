-- Prove2me | solution 1 for Formalism.BasicNotions.D7.T_mod_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:55:51.290846+00:00
-- url     : https://prove2.me/submissions/1f74f689-f2ba-48e2-8873-284d087325e9

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Theorems.hex_e7.hex_23.Thm_Formalism_BasicNotions_D7_T_modEq
import Mathlib.Data.Nat.ModEq

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option relaxedAutoImplicit false

noncomputable section
open Formalism Formalism.BasicNotions
open NumberField
open Formalism.BasicNotions.D7

theorem solution (D : D7) (u : D.what₂.Word) {a : ℕ}
    (ha : a ∣ D.modT) (h1 : 1 < a) : (D.mem u).A.T % a = 1 := by
  calc
    (D.mem u).A.T % a = 1 % a :=
      Nat.ModEq.of_dvd ha (Formalism.BasicNotions.D7.T_modEq D u)
    _ = 1 := Nat.mod_eq_of_lt h1

end
