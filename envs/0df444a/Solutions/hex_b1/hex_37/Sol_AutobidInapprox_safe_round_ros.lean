-- Prove2me | solution 1 for AutobidInapprox.safe_round_ros
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:34:42.511461+00:00
-- url     : https://prove2.me/submissions/d1b28b29-efed-4874-89bf-d774bc0b826a

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (μ : ℝ) (hμ : 0 < μ) (hv : ∀ i j, 0 ≤ I.val i j)
    (hne : ∃ mi, 1 ≤ mi ∧ I.PacingDominated i mi)
    (hm1 : 1 ≤ m i) (hmsafe : m i ≤ I.msafe μ i)
    (hothers : ∀ i', i' ≠ i → 1 ≤ m i' ∧ m i' ≤ I.M) :
    (∀ j, I.IsTopBid m i j → I.highestOther m i j ≤ I.val i j) ∧
      (∀ x : S → ℝ, (∀ j, 0 ≤ x j) → (∀ j, 0 < x j → I.IsTopBid m i j) →
        ∑ j, x j * I.highestOther m i j ≤ ∑ j, x j * I.val i j) := by
  set A := {mi | 1 ≤ mi ∧ I.PacingDominated i mi} with hA
  have hAne : A.Nonempty := hne
  have hAbdd : BddAbove A := ⟨I.M, fun mi hmi => by
    obtain ⟨m', hlt, hle, -⟩ := hmi.2; linarith⟩
  have hsup1 : 1 ≤ sSup A := by
    obtain ⟨mi, hmi⟩ := hne
    exact hmi.1.trans (le_csSup hAbdd hmi)
  -- some pacing dominated threshold exceeds m_i
  have hlt : m i < sSup A := by
    have : I.msafe μ i < sSup A := by
      unfold Instance.msafe; rw [← hA]; nlinarith
    linarith
  obtain ⟨mi, hmiA, hmimi⟩ := exists_lt_of_lt_csSup hAne hlt
  obtain ⟨m', hm'gt, hm'M, hdom⟩ := hmiA.2
  have hcore : ∀ j, I.IsTopBid m i j → I.highestOther m i j ≤ I.val i j := by
    intro j htop
    -- with multiplier m' > m_i, item j is still obtained, so it is obtained under 1
    have hwin : ∀ i', i' ≠ i → m i' * I.val i' j ≤ m' * I.val i j := by
      intro i' hi'
      have h1 := htop i'
      unfold Instance.bid at h1
      have : m i * I.val i j ≤ m' * I.val i j :=
        mul_le_mul_of_nonneg_right (by linarith) (hv i j)
      linarith
    have hstrict := hdom m hothers j hwin
    exact (Finset.fold_max_le _).2 ⟨hv i j, fun i' hi' => by
      have := hstrict i' (Finset.ne_of_mem_erase hi')
      unfold Instance.bid; linarith⟩
  refine ⟨hcore, fun x hx hxtop => Finset.sum_le_sum fun j _ => ?_⟩
  rcases (hx j).lt_or_eq with hpos | h0
  · exact mul_le_mul_of_nonneg_left (hcore j (hxtop j hpos)) (hx j)
  · rw [← h0]; simp
