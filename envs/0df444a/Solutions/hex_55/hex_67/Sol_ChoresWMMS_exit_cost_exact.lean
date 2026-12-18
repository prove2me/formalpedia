-- Prove2me | solution 1 for ChoresWMMS.exit_cost_exact
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:50:33.720481+00:00
-- url     : https://prove2.me/submissions/6383478f-01d7-4717-80f3-8257340a53bc

import Theorems.hex_93.hex_89.Thm_ChoresWMMS_claim_2

open ChoresWMMS Finset in
theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own) (a : Fin n)
    (hex : ∃ h ≤ m, 3 * I.w a ≤ I.cost a (bundleAfter own h a)) :
    exitRound I own a ≤ m ∧
    I.cost a (bundleAfter own (exitRound I own a) a) = 3 * I.w a ∧
    ∀ h, exitRound I own a ≤ h → bundleAfter own h a = bundleAfter own (exitRound I own a) a := by
  have hv : ∀ i e, 0 ≤ I.v i e := hI.1.2
  have mono : ∀ h h', h ≤ h' → bundleAfter own h a ⊆ bundleAfter own h' a := by
    intro h h' hh e he
    simp only [bundleAfter, mem_filter, mem_univ, true_and] at he ⊢
    exact ⟨le_trans he.1 hh, he.2⟩
  have costmono : ∀ h h', h ≤ h' → I.cost a (bundleAfter own h a) ≤ I.cost a (bundleAfter own h' a) :=
    fun h h' hh => Finset.sum_le_sum_of_subset_of_nonneg (mono h h' hh) (fun e _ _ => hv a e)
  set S := (range (m + 1)).filter fun h => 3 * I.w a ≤ I.cost a (bundleAfter own h a) with hS
  have hne : S.Nonempty := by
    obtain ⟨h, hm, hh⟩ := hex
    exact ⟨h, by simp [S, mem_range]; exact ⟨by omega, hh⟩⟩
  have hexit : exitRound I own a = S.min' hne := by
    unfold exitRound; simp only [← hS]; rw [dif_pos hne]
  have hmem := Finset.min'_mem S hne
  rw [← hexit] at hmem
  simp only [S, mem_filter, mem_range] at hmem
  refine ⟨by omega, le_antisymm ?_ hmem.2, ?_⟩
  · exact le_trans (costmono _ m (by omega)) (claim_2 I hI own hrun a)
  · intro h hh
    apply le_antisymm _ (mono _ _ hh)
    intro e he
    simp only [bundleAfter, mem_filter, mem_univ, true_and] at he ⊢
    refine ⟨?_, he.2⟩
    by_contra hlt
    push Not at hlt
    rcases hrun e with ⟨-, hnone⟩ | ⟨b, hb, hown, -, -⟩
    · rw [hnone] at he; exact absurd he.2 (by simp)
    · rw [hown] at he
      have hba : b = a := Option.some_injective _ he.2
      subst hba
      simp only [activeSet, mem_filter, mem_univ, true_and] at hb
      have := costmono (exitRound I own b) e.val (by omega)
      linarith [hb.1]
