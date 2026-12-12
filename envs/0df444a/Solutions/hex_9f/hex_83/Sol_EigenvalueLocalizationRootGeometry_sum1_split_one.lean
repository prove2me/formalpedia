-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.sum1_split_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:05:51.565078+00:00
-- url     : https://prove2.me/submissions/501266e3-614e-4da8-b541-3623ee727e0c

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_38.hex_b5.Thm_EigenvalueLocalizationRootGeometry_sum1_congr

open EigenvalueLocalizationRootGeometry

theorem solution (f : Nat → Int) (idx : Nat) :
    ∀ n : Nat, 1 ≤ idx → idx ≤ n →
      sum1 f n = f idx + sum1 (fun i => if i = idx then 0 else f i) n
  | 0, _, h => by omega
  | r + 1, h1, hle => by
    rw [sum1, sum1]
    by_cases heq : r + 1 = idx
    · subst heq
      have hrest : sum1 (fun i => if i = r + 1 then 0 else f i) r = sum1 f r :=
        sum1_congr r (fun k _ hkr => by simp [show k ≠ r + 1 by omega])
      simp only [↓reduceIte, hrest]; omega
    · simp only [heq, ↓reduceIte]
      rw [solution f idx r h1 (by omega)]; omega
