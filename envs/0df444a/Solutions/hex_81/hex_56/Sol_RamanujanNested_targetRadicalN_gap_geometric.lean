-- Prove2me | solution 1 for RamanujanNested.targetRadicalN_gap_geometric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:05:17.208225+00:00
-- url     : https://prove2.me/submissions/2654add4-215e-4261-b354-93ec80366a3d

module
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_db.hex_11.Def_RamanujanNested_TargetRadicalNthRoot
public import Theorems.hex_df.hex_a8.Thm_RamanujanNested_targetCoeffN_nonneg
public import Theorems.hex_1f.hex_f7.Thm_RamanujanNested_targetRadicalN_gap_step

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T)
    (hTt : T ≤ t) :
    ∀ d : ℕ, t - rollUpN n (fun _ => targetCoeffN n t) T d ≤
      (targetCoeffN n t / t ^ (n - 1)) ^ d * (t - T) := by
  intro d
  induction d with
  | zero =>
    have h0 : rollUpN n (fun _ => targetCoeffN n t) T 0 = T := rfl
    simp [h0]
  | succ k ih =>
    have hstep := targetRadicalN_gap_step hn ht hT0 hTt k
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht
    have hratio_nonneg : 0 ≤ targetCoeffN n t / t ^ (n - 1) :=
      div_nonneg (targetCoeffN_nonneg ht) (le_of_lt (pow_pos htpos (n - 1)))
    calc t - rollUpN n (fun _ => targetCoeffN n t) T (k + 1)
        ≤ (targetCoeffN n t / t ^ (n - 1)) *
            (t - rollUpN n (fun _ => targetCoeffN n t) T k) := hstep
      _ ≤ (targetCoeffN n t / t ^ (n - 1)) *
            ((targetCoeffN n t / t ^ (n - 1)) ^ k * (t - T)) :=
          mul_le_mul_of_nonneg_left ih hratio_nonneg
      _ = (targetCoeffN n t / t ^ (n - 1)) ^ (k + 1) * (t - T) := by ring
end RamanujanNested
