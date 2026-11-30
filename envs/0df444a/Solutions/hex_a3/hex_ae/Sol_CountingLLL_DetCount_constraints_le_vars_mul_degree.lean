-- Prove2me | solution 1 for CountingLLL.DetCount.constraints_le_vars_mul_degree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:24:03.316498+00:00
-- url     : https://prove2.me/submissions/be819ad5-4051-4ce8-b9ed-81eafe7b6f86

import Definitions.hex_09.hex_97.Def_CountingLLL_DetCount_CSP

set_option autoImplicit false

open CountingLLL.DetCount

theorem solution (Φ : CSP) : Φ.m ≤ Φ.n * (Φ.Dmax + 1) := by
  classical
  let f : Fin Φ.m → Fin Φ.n := fun c => (Φ.scope_nonempty c).choose
  have hf : ∀ c, f c ∈ Φ.scope c := fun c => (Φ.scope_nonempty c).choose_spec
  have h := Finset.card_le_mul_card_image (s := (Finset.univ : Finset (Fin Φ.m))) (f := f)
    (Φ.Dmax + 1) ?_
  · simp only [Finset.card_univ, Fintype.card_fin] at h
    calc Φ.m ≤ _ := h
      _ ≤ (Φ.Dmax + 1) * Φ.n :=
          Nat.mul_le_mul_left _ (by simpa using Finset.card_le_univ (Finset.univ.image f))
      _ = _ := Nat.mul_comm _ _
  · intro a ha
    obtain ⟨c0, -, rfl⟩ := Finset.mem_image.1 ha
    have hsub : Finset.univ.filter (fun x => f x = f c0) ⊆ insert c0 (Φ.nbr Finset.univ c0) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      by_cases hcc : c = c0
      · simp [hcc]
      · apply Finset.mem_insert_of_mem
        simp only [CSP.nbr, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hcc, ?_⟩
        unfold CSP.Overlap
        rw [Finset.not_disjoint_iff]
        exact ⟨f c0, hf c0, by rw [← hc]; exact hf c⟩
    calc _ ≤ (insert c0 (Φ.nbr Finset.univ c0)).card := Finset.card_le_card hsub
      _ ≤ (Φ.nbr Finset.univ c0).card + 1 := Finset.card_insert_le _ _
      _ ≤ Φ.Dmax + 1 := by
        have : (Φ.nbr Finset.univ c0).card ≤ Φ.Dmax :=
          Finset.le_sup (f := fun c => (Φ.nbr Finset.univ c).card) (Finset.mem_univ c0)
        omega
