-- Prove2me | solution 1 for Scott1980.Neighborhood.primrec_splitVLeft
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:20:04.023151+00:00
-- url     : https://prove2.me/submissions/c2f745ee-92cf-4a2c-acd8-fd29bd4b766b

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
import Theorems.hex_d1.hex_d6.Thm_Scott1980_Neighborhood_primrec_splitVMinLevel
import Theorems.hex_39.hex_e9.Thm_Scott1980_Neighborhood_primrec_splitVBit
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_ac.hex_1c.Thm_Domain_Recursive_primrec_two_pow


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution : Nat.Primrec splitVLeft := by
  have hk1 : Nat.Primrec (fun n : ℕ => splitVMinLevel n + 1) :=
    Nat.Primrec.succ.comp primrec_splitVMinLevel
  have hpow : Nat.Primrec (fun n : ℕ => (2 : ℕ) ^ splitVBit n) := primrec_two_pow primrec_splitVBit
  exact (Nat.Primrec.pair hk1 hpow).of_eq fun n => rfl
end Scott1980.Neighborhood
