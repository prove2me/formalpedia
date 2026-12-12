-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm1_pky_bridge_nonrealizable
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:57:03.955299+00:00
-- url     : https://prove2.me/submissions/735818fa-d4f7-4609-93b9-d98bbf314a08

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution {d : Nat}
    (a b c : Fin d → Int)
    (horth : dotFin (fun r => a r + c r) b = 0)
    (hcomm : ∀ r s : Fin d, (a r - c r) * b s = (a s - c s) * b r)
    (hpos_a : 0 < normSqFin a) (hzero_c : normSqFin c = 0) (hpos_b : 0 < normSqFin b) :
    False := by
  have transfer (u v : Int) {n : Nat} (x y z : Fin n → Int)
      (h : ∀ r, (x r - z r) * v = u * y r) :
      (dotFin x x - dotFin z z) * v = dotFin (fun r => x r + z r) y * u := by
    induction n with
    | zero => simp [dotFin]
    | succ n ih =>
      have ht := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ)
        (fun i => h i.succ)
      have h0 := congrArg (fun t => (x 0 + z 0) * t) (h 0)
      simp only [dotFin]
      grind
  have leak (s : Fin d) : (normSqFin a - normSqFin c) * b s = 0 := by
    have h := transfer (a s - c s) (b s) a b c (fun r => hcomm r s)
    rw [horth, Int.zero_mul] at h
    exact h
  have annihilate (t : Int) {n : Nat} (y : Fin n → Int) (h : ∀ i, t * y i = 0) :
      t * dotFin y y = 0 := by
    induction n with
    | zero => simp [dotFin]
    | succ n ih =>
      have ht := ih (fun i => y i.succ) (fun i => h i.succ)
      simp only [dotFin, Int.mul_add, ← Int.mul_assoc, h, ht, Int.zero_mul, Int.zero_add]
  have diag : (normSqFin a - normSqFin c) * normSqFin b = 0 := annihilate _ b leak
  rw [hzero_c, Int.sub_zero] at diag
  exact Int.ne_of_gt (Int.mul_pos hpos_a hpos_b) diag
