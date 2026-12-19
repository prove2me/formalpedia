-- Prove2me | solution 1 for AutobidInapprox.sbe_small_cap_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:30:09.819897+00:00
-- url     : https://prove2.me/submissions/2b1deaf8-490d-40b1-93e5-613a03984e1d

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

namespace SBSA

def PI (ε M : ℝ) : Instance (Fin 2) (Fin 2) :=
  { val := ![![1, ε], ![0, 1]], M := M, reserve := fun _ => 0, signal := fun _ _ => 0 }

end SBSA

open SBSA

theorem solution (ε M β : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hMε : M * ε < 1 - β) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := M, reserve := fun _ => 0, signal := fun _ _ => 0 }
    ∀ m x, I.IsApproxEquilibrium β m x → I.welfare x = 2 := by
  intro I m x h
  change (PI ε M).IsApproxEquilibrium β m x at h
  show (PI ε M).welfare x = 2
  obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
  have h1β : 0 < 1 - β := by linarith
  have x10 : x 1 0 = 0 := by
    by_contra hne
    have hpos : 0 < x 1 0 := lt_of_le_of_ne (hx 1 0).1 (Ne.symm hne)
    have := htop 1 0 hpos 0
    simp [Instance.bid, PI] at this
    nlinarith [(hm 0).1]
  have x01 : x 0 1 = 0 := by
    by_contra hne
    have hpos : 0 < x 0 1 := lt_of_le_of_ne (hx 0 1).1 (Ne.symm hne)
    have t := htop 0 1 hpos 1
    simp [Instance.bid, PI] at t
    have hm0 : m 0 ≤ M := (hm 0).2
    have hm1 : 1 ≤ m 1 := (hm 1).1
    nlinarith
  have hs0 := hsum 0
  have hs1 := hsum 1
  simp only [Fin.sum_univ_two] at hs0 hs1
  have x00 : x 0 0 = 1 := by linarith
  have x11 : x 1 1 = 1 := by linarith
  simp [Instance.welfare, Fin.sum_univ_two, PI, x00, x01, x10, x11]
  norm_num
