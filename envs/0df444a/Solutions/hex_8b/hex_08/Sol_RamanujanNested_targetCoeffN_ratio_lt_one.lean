-- Prove2me | solution 1 for RamanujanNested.targetCoeffN_ratio_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:59:50.103845+00:00
-- url     : https://prove2.me/submissions/ba2a2f6e-bb51-4ff8-a2b4-bd16fdf0b4f7

module
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 1 ≤ t) :
    targetCoeffN n t / t ^ (n - 1) < 1 := by
  have htpos : 0 < t := lt_of_lt_of_le one_pos ht
  have hn1 : n - 1 + 1 = n := by omega
  have htpow1_pos : 0 < t ^ (n - 1) := pow_pos htpos (n - 1)
  rw [div_lt_one htpow1_pos]
  unfold targetCoeffN
  have hexp : t ^ n = t ^ (n - 1) * t := by
    conv_lhs => rw [← hn1]
    rw [pow_succ]
  rw [hexp, div_lt_iff₀ htpos]
  nlinarith [htpow1_pos]
end RamanujanNested
