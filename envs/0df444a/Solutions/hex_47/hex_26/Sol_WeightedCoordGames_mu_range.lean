-- Prove2me | solution 1 for WeightedCoordGames.mu_range
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:53:22.150971+00:00
-- url     : https://prove2.me/submissions/024afeb6-a25d-4786-8513-9287401a2a9a

import Mathlib
import Definitions.hex_86.hex_e7.Def_WeightedCoordGames_Model
import Definitions.hex_b1.hex_5d.Def_WeightedCoordGames_Algorithm

open WeightedCoordGames

theorem WeightedCoordGames.mu_range_grade_good {V M : Type*} [Fintype V] [DecidableEq V]
    [Fintype M] [DecidableEq M] {m v : ℕ} (O : OpenChain V m v) (C : V → Finset M)
    (s : V → M) (j : Fin m) :
    (O.grade C s j).good = true ↔ ∀ i, (chainGame O C).toGame.PlaysBR (O.node j i) s := by
  unfold OpenChain.grade
  split_ifs with h1 h2 h3 h4 <;> simp_all [Grade.good]

theorem solution {V M : Type*} [Fintype V] [DecidableEq V] [Fintype M] [DecidableEq M]
    {m v : ℕ} (O : OpenChain V m v) (C : V → Finset M) (hC : ∀ u, (C u).Nonempty)
    (s : V → M) (hs : (chainGame O C).toGame.IsJoint s)
    (hne : ¬ (chainGame O C).toGame.IsNash s) :
    O.guard C s ≤ m - 1 ∧ O.guard C s + 1 ≤ O.nbr C s ∧
      O.nbr C s ≤ O.prefixLen C s ∧ O.prefixLen C s ≤ m := by
  classical
  have hgood := WeightedCoordGames.mu_range_grade_good O C s
  have hbadex : ∃ j : Fin m, ∃ i, ¬ (chainGame O C).toGame.PlaysBR (O.node j i) s := by
    by_contra h
    push Not at h
    apply hne
    refine ⟨hs, fun u => ?_⟩
    obtain ⟨j, i, rfl⟩ := O.node_surj u
    exact h j i
  set bad := Finset.univ.filter
    (fun j : Fin m => ∃ i, ¬ (chainGame O C).toGame.PlaysBR (O.node j i) s) with hbad
  have hbadne : bad.Nonempty := by
    obtain ⟨j, hj⟩ := hbadex
    exact ⟨j, by simp [hbad, hj]⟩
  set b := bad.min' hbadne with hb
  have hbmem : b ∈ bad := Finset.min'_mem _ _
  have hbmin : ∀ j : Fin m, j < b → (O.grade C s j).good = true := by
    intro j hj
    rw [hgood]
    by_contra h
    push Not at h
    have : j ∈ bad := by simp [hbad, h]
    exact absurd (Finset.min'_le _ _ this) (not_le.mpr hj)
  have hbbad : (O.grade C s b).good = false := by
    have : ¬ (O.grade C s b).good = true := by
      rw [hgood]
      simp only [hbad, Finset.mem_filter] at hbmem
      push Not
      exact hbmem.2
    simpa using this
  have hnbr : O.nbr C s = b.val + 1 := by
    unfold OpenChain.nbr
    simp only
    rw [dif_pos hbadne]
  have hguard : O.guard C s ≤ b.val := by
    unfold OpenChain.guard
    apply Finset.sup_le
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    show j.val + 1 ≤ b.val
    by_contra hlt
    push Not at hlt
    have hbj : b ≤ j := by
      rw [Fin.le_def]; omega
    rcases lt_or_eq_of_le hbj with h | h
    · have := hj.2 b h
      rw [hbbad] at this
      exact absurd this (by simp)
    · have := hj.1
      rw [← h] at this
      rw [this] at hbbad
      exact absurd hbbad (by simp [Grade.good])
  have hbm : b.val < m := b.isLt
  have hpre_le : O.prefixLen C s ≤ m := by
    unfold OpenChain.prefixLen
    apply Finset.sup_le
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    simp only [id]
    omega
  have hnbr_pre : b.val + 1 ≤ O.prefixLen C s := by
    unfold OpenChain.prefixLen
    have hmem : b.val + 1 ∈ (Finset.range (m + 1)).filter (fun p =>
        (Finset.univ.filter (fun j : Fin m => j.val < p ∧
          (O.grade C s j).good = false)).card ≤ 1 ∧
          ∀ j : Fin m, j.val + 1 < p → O.grade C s j ≠ .ques) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_, ?_⟩
      · apply Finset.card_le_one.mpr
        intro x hx y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have hx' : x = b := by
          by_contra hne'
          have : x < b := by
            rw [Fin.lt_def]
            have : x.val ≠ b.val := fun h => hne' (Fin.ext h)
            omega
          have := hbmin x this
          rw [hx.2] at this
          exact absurd this (by simp)
        have hy' : y = b := by
          by_contra hne'
          have : y < b := by
            rw [Fin.lt_def]
            have : y.val ≠ b.val := fun h => hne' (Fin.ext h)
            omega
          have := hbmin y this
          rw [hy.2] at this
          exact absurd this (by simp)
        rw [hx', hy']
      · intro j hj hq
        have hjb : j < b := by rw [Fin.lt_def]; omega
        have := hbmin j hjb
        rw [hq] at this
        exact absurd this (by simp [Grade.good])
    exact Finset.le_sup (f := id) hmem
  refine ⟨?_, ?_, ?_, hpre_le⟩
  · omega
  · omega
  · omega
