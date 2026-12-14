-- Prove2me | solution 1 for Esgk.distinctDistances_shell_bounds
-- status  : ACCEPTED   (prove)
-- author  : @mysticflounder
-- created : 2026-12-14T06:53:02.979758+00:00
-- url     : https://prove2.me/submissions/558f8423-ff43-430b-b36a-72f7e2dee8e0

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Theorems.hex_11.hex_24.Thm_Esgk_ShellBalance_covers_0
import Theorems.hex_3b.hex_49.Thm_Esgk_ShellBalance_covers_1
import Theorems.hex_c3.hex_0d.Thm_Esgk_ShellBalance_covers_2
import Theorems.hex_35.hex_55.Thm_Esgk_ShellBalance_covers_3
import Theorems.hex_c2.hex_44.Thm_Esgk_ShellBalance_covers_4
import Theorems.hex_b7.hex_e1.Thm_Esgk_ShellBalance_covers_5
import Theorems.hex_62.hex_2a.Thm_Esgk_ShellBalance_covers_6
import Theorems.hex_07.hex_5f.Thm_Esgk_ShellBalance_covers_7
import Theorems.hex_27.hex_97.Thm_Esgk_ShellBalance_covers_8
import Theorems.hex_96.hex_92.Thm_Esgk_ShellBalance_Valid_distance_bound

namespace Esgk.ShellBalance
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
theorem shellWeights_checked : weightsOK shellWeights = true := by decide +kernel

theorem shellWeights_valid : Valid shellWeights := by
  refine ⟨shellWeights_checked, ?_⟩
  intro j hj i hi
  interval_cases j
  · exact covers_0 i (Nat.zero_le _) hi
  · exact covers_1 i (Nat.zero_le _) hi
  · exact covers_2 i (Nat.zero_le _) hi
  · exact covers_3 i (Nat.zero_le _) hi
  · exact covers_4 i (Nat.zero_le _) hi
  · exact covers_5 i (Nat.zero_le _) hi
  · exact covers_6 i (Nat.zero_le _) hi
  · exact covers_7 i (Nat.zero_le _) hi
  · exact covers_8 i (Nat.zero_le _) hi

theorem three_eighths {n D : ℕ} (hn : 600 < n)
    (h : 37542601 / 100000000 * (n : ℝ) - 1 / 3 < (D : ℝ) ∧
      (608 ≤ (n : ℝ) → 3 / 8 * (n : ℝ) + (n - 608 : ℝ) / 2350 < (D : ℝ))) :
    3 * n < 8 * D := by
  by_cases hlarge : 608 ≤ n
  · have hm : (608 : ℝ) ≤ n := by exact_mod_cast hlarge
    have hr : 3 * (n : ℝ) < 8 * (D : ℝ) := by linarith [h.2 hm]
    exact_mod_cast hr
  · have hm : (600 : ℝ) < n := by exact_mod_cast hn
    have hr : 3 * (n : ℝ) < 8 * (D : ℝ) + 1 := by linarith [h.1]
    have hj : 3 * n < 8 * D + 1 := by exact_mod_cast hr
    omega

end Esgk.ShellBalance
namespace Esgk
open EuclideanGeometry ShellBalance
variable {n : ℕ} {p : Config n}

/-- Both real estimates, including the additional margin needed at 608. -/
theorem numDistances_shell_bounds (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (hn : 2 ≤ n) :
    37542601 / 100000000 * (n : ℝ) - 1 / 3 < (NumDistances p : ℝ) ∧
    (608 ≤ (n : ℝ) → 3 / 8 * (n : ℝ) + (n - 608 : ℝ) / 2350 < (NumDistances p : ℝ)) :=
  shellWeights_valid.distance_bound hp hgp hn

/-- The strict all-size estimate for an indexed configuration. -/
theorem numDistances_gt_shell_bound (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (hn : 2 ≤ n) :
    37542601 / 100000000 * (n : ℝ) - 1 / 3 < (NumDistances p : ℝ) :=
  (numDistances_shell_bounds hp hgp hn).1

/-- Strict gain above three eighths for every size greater than 600. -/
theorem numDistances_gt_three_eighths (hp : Function.Injective p)
    (hgp : InGeneralPosition (Config.toFinset p)) (hn : 600 < n) :
    3 / 8 * (n : ℝ) < (NumDistances p : ℝ) := by
  have h := three_eighths hn (numDistances_shell_bounds hp hgp (by omega))
  have h' : 3 * (n : ℝ) < 8 * (NumDistances p : ℝ) := by exact_mod_cast h
  linarith

end Esgk

open Esgk EuclideanGeometry
theorem solution (S : Finset Point) (hgp : InGeneralPosition S)
    (hn : 2 ≤ S.card) :
    37542601 / 100000000 * (S.card : ℝ) - 1 / 3 < (distinctDistances S : ℝ) ∧
    (600 < S.card → 3 / 8 * (S.card : ℝ) < (distinctDistances S : ℝ)) ∧
    (608 ≤ S.card → 3 / 8 * (S.card : ℝ) + (S.card - 608 : ℝ) / 2350 <
      (distinctDistances S : ℝ)) := by
  let p : Config S.card := fun i => (S.equivFin.symm i).val
  have hp : Function.Injective p := Subtype.val_injective.comp S.equivFin.symm.injective
  have he : Config.toFinset p = S := by
    ext x
    rw [Config.toFinset, Finset.mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact (S.equivFin.symm i).property
    · intro hx
      exact ⟨S.equivFin ⟨x, hx⟩, Finset.mem_univ _, by simp [p]⟩
  have hg : InGeneralPosition (Config.toFinset p) := he.symm ▸ hgp
  have h := numDistances_shell_bounds hp hg hn
  have h3 := numDistances_gt_three_eighths hp hg
  rw [NumDistances, he] at h h3
  exact ⟨h.1, h3, fun h608 => h.2 (by exact_mod_cast h608)⟩

