-- Prove2me | solution 1 for Erdos274.Step4Criterion.step4Crit_of_le_thirtyone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:09.607989+00:00
-- url     : https://prove2.me/submissions/10821d1b-f5ff-469e-8618-bfd393167091

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Theorems.hex_cf.hex_55.Thm_Erdos274_Step4Criterion_step4Crit_of_bounds
public import Theorems.hex_38.hex_db.Thm_Erdos274_PrimeOrder_piBelow_eleven
public import Theorems.hex_cf.hex_20.Thm_Erdos274_PrimeOrder_piBelow_five
public import Theorems.hex_f2.hex_73.Thm_Erdos274_PrimeOrder_piBelow_nineteen_le
public import Theorems.hex_3d.hex_61.Thm_Erdos274_PrimeOrder_piBelow_seventeen_le
public import Theorems.hex_ca.hex_96.Thm_Erdos274_PrimeOrder_piBelow_thirteen
public import Theorems.hex_eb.hex_42.Thm_Erdos274_PrimeOrder_piBelow_thirtyone_le
public import Theorems.hex_0f.hex_53.Thm_Erdos274_PrimeOrder_piBelow_twentynine_le
public import Theorems.hex_74.hex_cc.Thm_Erdos274_PrimeOrder_piBelow_twentythree_le
public import Theorems.hex_ae.hex_80.Thm_Erdos274_PrimeOrder_sOrd_eleven_le
public import Theorems.hex_e6.hex_c9.Thm_Erdos274_PrimeOrder_sOrd_five
public import Theorems.hex_6d.hex_10.Thm_Erdos274_PrimeOrder_sOrd_nineteen_le
public import Theorems.hex_ae.hex_83.Thm_Erdos274_PrimeOrder_sOrd_seventeen_le
public import Theorems.hex_46.hex_b6.Thm_Erdos274_PrimeOrder_sOrd_thirteen_le
public import Theorems.hex_af.hex_69.Thm_Erdos274_PrimeOrder_sOrd_thirtyone_le
public import Theorems.hex_46.hex_b7.Thm_Erdos274_PrimeOrder_sOrd_twentynine_le
public import Theorems.hex_58.hex_5e.Thm_Erdos274_PrimeOrder_sOrd_twentythree_le


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder
namespace Erdos274.Step4Criterion
theorem _root_.solution {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (h31 : p ≤ 31)
    (h7 : p ≠ 7) : step4Crit p := by
  /- Prime endpoints and their certificates:
     5 → `piBelow_five`, `sOrd_five`; 11, 13, 17, 19, 23, 29, 31 →
     the correspondingly named `piBelow_*` and `sOrd_*` bounds below.
     Every other interval case is composite; 7 is excluded by `h7`. -/
  interval_cases p
  · exact step4Crit_of_bounds (by norm_num) piBelow_five.le sOrd_five.le (by norm_num)
  · norm_num at hp
  · exact absurd rfl h7
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact step4Crit_of_bounds (by norm_num) piBelow_eleven.le sOrd_eleven_le (by norm_num)
  · norm_num at hp
  · exact step4Crit_of_bounds (by norm_num) piBelow_thirteen.le sOrd_thirteen_le (by norm_num)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact step4Crit_of_bounds (by norm_num) piBelow_seventeen_le sOrd_seventeen_le
      (by norm_num)
  · norm_num at hp
  · exact step4Crit_of_bounds (by norm_num) piBelow_nineteen_le sOrd_nineteen_le (by norm_num)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact step4Crit_of_bounds (by norm_num) piBelow_twentythree_le sOrd_twentythree_le
      (by norm_num)
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact step4Crit_of_bounds (by norm_num) piBelow_twentynine_le sOrd_twentynine_le
      (by norm_num)
  · norm_num at hp
  · exact step4Crit_of_bounds (by norm_num) piBelow_thirtyone_le sOrd_thirtyone_le
      (by norm_num)
end Erdos274.Step4Criterion
