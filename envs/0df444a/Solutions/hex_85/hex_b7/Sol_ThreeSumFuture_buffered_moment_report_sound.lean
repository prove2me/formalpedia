-- Prove2me | solution 1 for ThreeSumFuture.buffered_moment_report_sound
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T05:26:34.644146+00:00
-- url     : https://prove2.me/submissions/f81042f8-32c5-4503-8e64-644812603837

import Definitions.hex_41.hex_26.Def_ThreeSumFuture_GroupedMomentReport
import Theorems.hex_f3.hex_d0.Thm_ThreeSumFuture_hankel_support_threshold
import Mathlib.Tactic.Ring

open ThreeSumFuture.GroupedMomentReport
open scoped BigOperators

set_option maxHeartbeats 350000

theorem solution (left right targets : List ℤ) (cap base space exceptions : ℕ)
    (mem : ℕ → ℤ) (r : ℤ)
    (cert : Certificate left right targets cap base space exceptions mem r) :
    (r=0 ∨ r=1) ∧ (r=1 ↔ ∃ z ∈ targets, pairHit left right z) := by
  classical
  obtain ⟨rows, S, w, _, _, howner, hsound, hcover, hpos, hmom, _, hbit⟩ := cert
  let own (i : Fin rows) := owner mem base cap i.val
  let read (i : Fin rows) := table mem base cap i.val
  change r=(if reported left right rows cap own read then 1 else 0 : ℤ) at hbit
  have ordinary (i : Fin rows) (d : ℕ) (hd : d ≤ cap+1) : rowDet (read i) d ≠ 0 ↔ d ≤ (S i).card := by
    have eqm : Matrix.of (fun u v : Fin d => read i (u.val+v.val)) =
        (fun u v : Fin d => ∑ s ∈ S i, w i s * s^(u.val+v.val)) := by
      ext u v
      exact hmom i _ (by have := u.isLt; have := v.isLt; omega)
    rw [rowDet, eqm]
    exact (ThreeSumFuture.hankel_support_threshold (S i) (w i) (hpos i) (own i) d).1
  have modified (i : Fin rows) (d : ℕ) (hd : d ≤ cap) :
      rowDet (shifted (read i) (own i)) d ≠ 0 ↔ d ≤ ((S i).erase (own i)).card := by
    have eqm : Matrix.of (fun u v : Fin d => shifted (read i) (own i) (u.val+v.val)) =
        (fun u v : Fin d => ∑ s ∈ S i, (w i s * (s-own i)^2) * s^(u.val+v.val)) := by
      ext u v
      let k := u.val+v.val
      have hk : k+2 ≤ 2*cap := by dsimp [k]; have := u.isLt; have := v.isLt; omega
      change read i (k+2) - 2*own i*read i (k+1) + (own i)^2*read i k = _
      have m0 : read i k = _ := hmom i k (by omega)
      have m1 : read i (k+1) = _ := hmom i (k+1) (by omega)
      have m2 : read i (k+2) = _ := hmom i (k+2) hk
      rw [m0, m1, m2, Finset.mul_sum, Finset.mul_sum, ←Finset.sum_sub_distrib, ←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      change w i s*s^(k+2) - 2*own i*(w i s*s^(k+1)) + (own i)^2*(w i s*s^k) = (w i s*(s-own i)^2)*s^k
      rw [pow_add s k 2, pow_add s k 1, pow_one]
      ring
    rw [rowDet, eqm]
    exact (ThreeSumFuture.hankel_support_threshold (S i) (w i) (hpos i) (own i) d).2
  have correct : reported left right rows cap own read ↔ ∃ z ∈ targets, pairHit left right z := by
    constructor
    · rintro (⟨i,d,hd,hn,hz⟩ | ⟨z,hz,hh⟩)
      · have hs : own i ∈ S i := by
          by_contra h
          have hc := (ordinary i d (by omega)).mp hn
          have her : d ≤ ((S i).erase (own i)).card := by simpa [Finset.erase_eq_of_notMem h] using hc
          exact ((modified i d hd).mpr her) hz
        exact ⟨own i,howner i,hsound i (own i) hs⟩
      · obtain ⟨i,_,he⟩ := Finset.mem_image.mp hz
        exact ⟨z, he ▸ howner i, hh⟩
    · rintro ⟨z,hz,hit⟩
      obtain ⟨i,hi,hs⟩ := hcover z hz hit
      change own i = z at hi
      subst z
      by_cases hbig : cap < (S i).card
      · right
        refine ⟨own i, Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩,rfl⟩,hit⟩
        exact (ordinary i (cap+1) le_rfl).mpr hbig
      · left
        have hsml : (S i).card ≤ cap := by omega
        refine ⟨i,(S i).card,hsml,(ordinary i _ (by omega)).mpr le_rfl,?_⟩
        by_contra hn
        have hc := (modified i _ hsml).mp hn
        have he := Finset.card_erase_add_one hs
        omega
  rw [hbit]
  by_cases hy : reported left right rows cap own read
  · simp [hy, correct.mp hy]
  · have hn : ¬∃ z ∈ targets, pairHit left right z := fun h => hy (correct.mpr h)
    simp [hy, hn]
