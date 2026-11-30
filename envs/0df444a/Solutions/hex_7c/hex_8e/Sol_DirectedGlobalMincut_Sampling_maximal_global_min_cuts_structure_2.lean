-- Prove2me | solution 2 for DirectedGlobalMincut.Sampling.maximal_global_min_cuts_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:19:57.473804+00:00
-- url     : https://prove2.me/submissions/77a421ad-0e70-48c6-af86-b0a2b771442f

import Mathlib
import Theorems.hex_4d.hex_33.Thm_DirectedGlobalMincut_Sampling_global_min_cuts_uncross

open Classical
open DirectedGlobalMincut.Sampling

theorem solution {n m : ℕ} (G : Graph n m) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e) :
    let M := Finset.univ.filter (fun S : Finset (Fin n) => IsMinimumCut G w S ∧
      ∀ S', IsMinimumCut G w S' → S ⊆ S' → S' = S)
    (∀ S₁ ∈ M, ∀ S₂ ∈ M, S₁ ≠ S₂ → (S₁ ∩ S₂).Nonempty → S₁ ∪ S₂ = Finset.univ) ∧
    ∀ v : Fin n, (M.filter (fun S => v ∈ S)).card ≤ n - 1 := by
  intro M
  have hcov : ∀ S₁ ∈ M, ∀ S₂ ∈ M, S₁ ≠ S₂ → (S₁ ∩ S₂).Nonempty → S₁ ∪ S₂ = Finset.univ := by
    intro S₁ h1 S₂ h2 hne hI
    obtain ⟨m1, max1⟩ := (Finset.mem_filter.1 h1).2
    obtain ⟨m2, max2⟩ := (Finset.mem_filter.1 h2).2
    by_contra hU
    have hmax := (global_min_cuts_uncross G w hw S₁ S₂ m1 m2 hI hU).2
    have e1 := max1 _ hmax Finset.subset_union_left
    have e2 := max2 _ hmax Finset.subset_union_right
    exact hne (e1.symm.trans e2)
  refine ⟨hcov, fun v => ?_⟩
  set N := M.filter (fun S => v ∈ S) with hN
  set C := N.image (fun S => Finset.univ \ S) with hC
  have hinj : Set.InjOn (fun S : Finset (Fin n) => Finset.univ \ S) (N : Set (Finset (Fin n))) := by
    intro a _ b _ h
    have := congrArg (fun X => Finset.univ \ X) h
    simpa using this
  have hCc : C.card = N.card := Finset.card_image_of_injOn hinj
  have hdisj : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint A B := by
    intro A hA B hB hAB
    obtain ⟨S₁, h1, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨S₂, h2, rfl⟩ := Finset.mem_image.1 hB
    have hne : S₁ ≠ S₂ := fun h => hAB (h ▸ rfl)
    have hI : (S₁ ∩ S₂).Nonempty :=
      ⟨v, Finset.mem_inter.2 ⟨(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2⟩⟩
    have hU := hcov S₁ (Finset.mem_filter.1 h1).1 S₂ (Finset.mem_filter.1 h2).1 hne hI
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    have : u ∈ S₁ ∪ S₂ := hU ▸ Finset.mem_univ u
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu1 hu2
    rcases Finset.mem_union.1 this with h | h
    · exact hu1 h
    · exact hu2 h
  have hpd : (C : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro a ha b hb hab
    exact hdisj a ha b hb hab
  have hcard : (C.biUnion id).card = ∑ A ∈ C, A.card := Finset.card_biUnion hpd
  have hsub : C.biUnion id ⊆ Finset.univ.erase v := by
    intro u hu
    obtain ⟨A, hA, huA⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hA
    have hvS := (Finset.mem_filter.1 hS).2
    refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩
    subst h
    simp [hvS] at huA
  have h1 : C.card ≤ ∑ A ∈ C, A.card := by
    calc C.card = ∑ A ∈ C, 1 := by simp
      _ ≤ ∑ A ∈ C, A.card := Finset.sum_le_sum fun A hA => by
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hA
          have hcut := (Finset.mem_filter.1 (Finset.mem_filter.1 hS).1).2.1.1
          apply Finset.card_pos.2
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
          exact hcut.2 (Finset.eq_univ_of_forall fun x => h (Finset.mem_univ x))
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
  omega
