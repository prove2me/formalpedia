-- Prove2me | solution 1 for RamanujanNested.targetCoeffN_rpow_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:59:42.985127+00:00
-- url     : https://prove2.me/submissions/eb413641-f1a2-469d-ab07-a4f043a1843b

module
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot
public import Theorems.hex_f8.hex_b9.Thm_RamanujanNested_targetCoeffN_key

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 1 ≤ t) :
    (1 + targetCoeffN n t * t) ^ (1 / (n : ℝ)) = t := by
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  have hn_ne : (n : ℝ) ≠ 0 := by
    have hpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith
  rw [targetCoeffN_key (ne_of_gt htpos), ← Real.rpow_natCast t n, ← Real.rpow_mul htpos.le,
    mul_one_div, div_self hn_ne, Real.rpow_one]
end RamanujanNested
