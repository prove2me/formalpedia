-- Prove2me | solution 1 for FrieszDUE.FIFO.intervals_cover_Rplus
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:01.97587+00:00
-- url     : https://prove2.me/submissions/852acb77-2446-436f-90fe-cfa895996f84

import Mathlib
import Definitions.hex_76.hex_91.Def_FrieszDUE_FIFO_Setting

open FrieszDUE.FIFO MeasureTheory

theorem solution (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (u : ℝ → ℝ)
    (hu_nonneg : ∀ t, 0 ≤ t → 0 ≤ u t) (hu_cont : ContinuousOn u (Set.Ici 0))
    (τ : ℝ → ℝ) (hτ : IsLinearExitTime α β u τ) :
    (∀ n : ℕ, β ≤ tSeq τ (n + 1) - tSeq τ n) ∧
      (⋃ n : ℕ, Set.Icc (tSeq τ n) (tSeq τ (n + 1))) = Set.Ici 0 := by
  have step (t : ℝ) (ht : 0 ≤ t) : t + β ≤ τ t := by
    have hx : 0 ≤ arcVolume u τ t := by
      unfold arcVolume
      apply setIntegral_nonneg_of_ae_restrict
      apply ae_restrict_of_ae_restrict_of_subset (t := Set.Ici (0 : ℝ))
      · exact fun s hs => hs.1.1
      · exact ae_restrict_of_forall_mem measurableSet_Ici hu_nonneg
    rw [hτ t ht, linearDelay]
    exact add_le_add le_rfl (le_add_of_nonneg_left (mul_nonneg hα.le hx))
  have lower (n : ℕ) : n • β ≤ tSeq τ n := by
    induction n with
    | zero => simp [tSeq]
    | succ n ih =>
      rw [succ_nsmul, tSeq]
      exact (add_le_add ih le_rfl).trans (step _ ((nsmul_nonneg hβ.le n).trans ih))
  have nonneg (n : ℕ) : 0 ≤ tSeq τ n := (nsmul_nonneg hβ.le n).trans (lower n)
  refine ⟨fun n => ?_, Set.Subset.antisymm ?_ ?_⟩
  · exact le_sub_iff_add_le'.mpr (step _ (nonneg n))
  · intro t ht
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
    exact (nonneg n).trans hn.1
  · intro t ht
    obtain ⟨N, hN⟩ := exists_lt_nsmul hβ t
    have hmem : t ∈ Set.Ico (tSeq τ 0) (tSeq τ N) := ⟨ht, hN.trans_le (lower N)⟩
    obtain ⟨n, _, hn⟩ := Set.mem_iUnion₂.mp (Ico_subset_biUnion_Ico N (tSeq τ) hmem)
    exact Set.mem_iUnion.mpr ⟨n, hn.1, hn.2.le⟩
