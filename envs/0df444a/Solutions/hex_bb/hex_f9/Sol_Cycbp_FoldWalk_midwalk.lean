-- Prove2me | solution 1 for Cycbp.FoldWalk.midwalk
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:47:26.216467+00:00
-- url     : https://prove2.me/submissions/fa987405-e094-4d5d-9b35-4b0d1bd784f0

import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath
import Theorems.hex_82.hex_a2.Thm_Cycbp_topath
import Theorems.hex_f3.hex_ed.Thm_Cycbp_inSig_of_even_gt
import Theorems.hex_55.hex_20.Thm_Cycbp_PP_adj_of_inSig_even
import Theorems.hex_43.hex_a8.Thm_Cycbp_FoldWalk_midpath
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

universe u

variable {k : ℕ}

theorem proc_proc {V : Type u} (k : ℕ) (G : SimpleGraph V) (a b : ℕ) :
    proc k (proc k G a) b = proc k G (b + a) := by
  unfold proc; rw [Function.iterate_add_apply]

end Cycbp

namespace Cycbp.FoldWalk
end Cycbp.FoldWalk
open Cycbp
universe u

open Cycbp.FoldWalk in
theorem solution {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) (hodd : Odd L) (hcL : c < L) (hL : L ≤ 2 * c + 1)
    (hne : u 0 ≠ u L) (hlarge : 4 * (k - 1) ^ 2 ≤ L) {i : ℕ} (hi : 2 ≤ i)
    (hmid : L + k ^ 3 ≤ (k - 1) ^ i) :
    (proc k G i).Adj (u 0) (u L) := by
  obtain ⟨m, f, hp, hme, hm2, hmb⟩ := hf.midpath hk heven hodd hcL hL hne hlarge
  have hpos := hp.pos
  -- arithmetic in ℤ
  have hk4 : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by push_cast [show 1 ≤ m by omega]; ring
  have hL1 : 1 ≤ L := by
    have : 1 ≤ 4 * (k - 1) ^ 2 := by
      have : 1 ≤ (k - 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    omega
  have hLm : ((L - 1 : ℕ) : ℤ) = (L : ℤ) - 1 := by push_cast [hL1]; ring
  set P : ℤ := ((k : ℤ) - 1) ^ (i - 1) with hP
  have hpowi : ((k : ℤ) - 1) ^ i = ((k : ℤ) - 1) * P := by
    rw [hP, ← pow_succ']; congr 1; omega
  have hmidZ : (L : ℤ) + (k : ℤ) ^ 3 ≤ ((k : ℤ) - 1) * P := by
    have h' : (((L + k ^ 3 : ℕ)) : ℤ) ≤ (((k - 1) ^ i : ℕ) : ℤ) := by exact_mod_cast hmid
    push_cast [hk1] at h'
    rw [← hpowi]; exact h'
  have hmbZ : ((k : ℤ) - 1) * ((m : ℤ) - 1) ≤ (L : ℤ) - 1 + 2 * ((k : ℤ) - 1) ^ 2 := by
    have h' : (((k - 1) * (m - 1) : ℕ) : ℤ) ≤ ((L - 1 + 2 * (k - 1) ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hmb
    push_cast [hk1, hm1, hLm] at h'
    exact h'
  have hgt : (k : ℤ) ^ 2 - 6 * (k : ℤ) + 4 < 2 * (P - ((m - 1 : ℕ) : ℤ)) := by
    rw [hm1]
    by_contra hc
    push Not at hc
    have hB : (0 : ℤ) ≤ (k : ℤ) - 1 := by linarith
    have h2 := mul_le_mul_of_nonneg_left hc hB
    nlinarith [sq_nonneg ((k : ℤ)), mul_pos (show (0 : ℤ) < k by linarith)
      (show (0 : ℤ) < k by linarith)]
  have hev : Even (P - ((m - 1 : ℕ) : ℤ)) := by
    have hBodd : Odd ((k : ℤ) - 1) := by
      obtain ⟨r, hr⟩ := heven
      exact ⟨(r : ℤ) - 1, by rw [hr]; push_cast; ring⟩
    have hPodd : Odd P := hBodd.pow
    have hModd : Odd (((m - 1 : ℕ) : ℤ)) := by
      obtain ⟨r, hr⟩ := hme
      exact ⟨(r : ℤ) - 1, by rw [hm1, hr]; push_cast; ring⟩
    exact hPodd.sub_odd hModd
  have hsig := inSig_of_even_gt hk heven hev hgt
  have hadj : (PP k m (i - 1)).Adj (⟨0, hpos⟩ : Fin m) ⟨m - 1, by omega⟩ := by
    apply PP_adj_of_inSig_even hk heven hm2 (by omega)
    · show 0 < m - 1; omega
    · show InSig k (((k : ℤ) - 1) ^ (i - 1) - (((m - 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)))
      simpa [hP] using hsig
  have := topath (k := k) hp hadj
  rw [proc_proc, show i - 1 + 1 = i by omega] at this
  exact this
