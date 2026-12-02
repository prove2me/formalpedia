-- Prove2me | solution 1 for GreedNorm.coverage_monotone_submodular
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:57:25.762036+00:00
-- url     : https://prove2.me/submissions/a3bc59cb-2fb0-4096-bdea-3f7bfc8e5b1e

import Mathlib
import Definitions.hex_4a.hex_2c.Def_NonmonotoneSubmod_Shared_Submodular
import Definitions.hex_c8.hex_1d.Def_SubsamplingSM_Offline_IsMonotoneSetFn
import Definitions.hex_0f.hex_08.Def_GreedNorm_cov

open GreedNorm

theorem solution {U : Type} [Fintype U] [DecidableEq U] (m : ℕ) :
    ((cov (∅ : Finset (Fin m × Finset U))).card : ℝ) = 0 ∧
      SubsamplingSM.Offline.IsMonotoneSetFn (fun A : Finset (Fin m × Finset U) => ((cov A).card : ℝ)) ∧
      NonmonotoneSubmod.Shared.Submodular
        (fun A : Finset (Fin m × Finset U) => ((cov A).card : ℝ)) ∧
      ∀ (A : Finset (Fin m × Finset U)) (c : Fin m × Finset U),
        ((cov (insert c A)).card : ℝ) - ((cov A).card : ℝ) = ((c.2 \ cov A).card : ℝ) := by
  classical
  have hmono : ∀ {A B : Finset (Fin m × Finset U)}, A ⊆ B → cov A ⊆ cov B := by
    intro A B hAB
    exact Finset.biUnion_subset_biUnion_of_subset_left Prod.snd hAB
  refine ⟨by simp [cov], ?_, ?_, ?_⟩
  · intro A B hAB
    change ((cov A).card : ℝ) ≤ ((cov B).card : ℝ)
    exact_mod_cast Finset.card_le_card (hmono hAB)
  · intro A B
    have hu : cov (A ∪ B) = cov A ∪ cov B := by
      ext e
      simp only [cov, Finset.mem_biUnion, Finset.mem_union]
      constructor
      · rintro ⟨c, hcA | hcB, he⟩
        · exact Or.inl ⟨c,hcA,he⟩
        · exact Or.inr ⟨c,hcB,he⟩
      · rintro (⟨c,hc,he⟩ | ⟨c,hc,he⟩)
        · exact ⟨c,Or.inl hc,he⟩
        · exact ⟨c,Or.inr hc,he⟩
    have hi : cov (A ∩ B) ⊆ cov A ∩ cov B :=
      Finset.subset_inter (hmono Finset.inter_subset_left) (hmono Finset.inter_subset_right)
    have hcard : (cov (A ∪ B)).card + (cov (A ∩ B)).card ≤ (cov A).card + (cov B).card := by
      calc
        _ ≤ (cov A ∪ cov B).card + (cov A ∩ cov B).card := by
          rw [hu]
          exact Nat.add_le_add_left (Finset.card_le_card hi) _
        _ = _ := Finset.card_union_add_card_inter _ _
    change ((cov (A ∪ B)).card : ℝ) + ((cov (A ∩ B)).card : ℝ) ≤
      ((cov A).card : ℝ) + ((cov B).card : ℝ)
    exact_mod_cast hcard
  · intro A c
    have h := Finset.card_sdiff_add_card c.2 (cov A)
    have hcast : ((c.2 \ cov A).card : ℝ) + ((cov A).card : ℝ) = ((c.2 ∪ cov A).card : ℝ) := by
      exact_mod_cast h
    simp only [cov, Finset.biUnion_insert]
    change ((c.2 ∪ cov A).card : ℝ) - ((cov A).card : ℝ) = ((c.2 \ cov A).card : ℝ)
    linarith
