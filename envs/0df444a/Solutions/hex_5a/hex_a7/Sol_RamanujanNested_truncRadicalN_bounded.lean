-- Prove2me | solution 1 for RamanujanNested.truncRadicalN_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:02:11.873225+00:00
-- url     : https://prove2.me/submissions/a9e9f8c1-e4ee-4462-9e53-1f50a27ad018

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Theorems.hex_96.hex_8b.Thm_RamanujanNested_rollUpN_bounded
public import Theorems.hex_d7.hex_db.Thm_RamanujanNested_exists_ceiling_rpow

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {A : ℝ} (hA : 0 ≤ A)
    (a : ℕ → ℝ) (ha_nonneg : ∀ k, 0 ≤ a k) (ha_le : ∀ k, a k ≤ A) (d : ℕ) :
    ∃ r : ℝ, 0 ≤ rollUpN n a 1 d ∧ rollUpN n a 1 d ≤ r := by
  obtain ⟨r, _, hr1, hceil⟩ := exists_ceiling_rpow hn hA
  exact ⟨r, rollUpN_bounded hA hceil d 1 a (by norm_num) hr1 ha_nonneg ha_le⟩
end RamanujanNested
