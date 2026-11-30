-- Prove2me | solution 1 for RamanujanNested.targetRadicalN_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:00:50.410698+00:00
-- url     : https://prove2.me/submissions/2b748250-8048-4bd8-8f48-04af6c4763eb

module
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot
public import Theorems.hex_df.hex_a8.Thm_RamanujanNested_targetCoeffN_nonneg
public import Theorems.hex_47.hex_85.Thm_RamanujanNested_targetCoeffN_rpow_fixed
public import Theorems.hex_96.hex_8b.Thm_RamanujanNested_rollUpN_bounded


set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T)
    (hTt : T ≤ t) (d : ℕ) :
    0 ≤ rollUpN n (fun _ => targetCoeffN n t) T d ∧
      rollUpN n (fun _ => targetCoeffN n t) T d ≤ t := by
  have hA : 0 ≤ targetCoeffN n t := targetCoeffN_nonneg ht
  have hceil : (1 + targetCoeffN n t * t) ^ (1 / (n : ℝ)) ≤ t :=
    le_of_eq (targetCoeffN_rpow_fixed hn ht)
  exact rollUpN_bounded hA hceil d T (fun _ => targetCoeffN n t) hT0 hTt (fun _ => hA)
    (fun _ => le_refl _)
end RamanujanNested
