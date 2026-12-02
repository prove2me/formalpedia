-- Prove2me | solution 1 for SeqPostedPricing.MatroidSPM.span_isGreatest
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:37:51.215685+00:00
-- url     : https://prove2.me/submissions/1fd78f64-9785-446c-b119-310da746d14f

import Definitions.hex_12.hex_ad.Def_SeqPostedPricing_MatroidSPM_IsMatroid
import Definitions.hex_23.hex_88.Def_SeqPostedPricing_MatroidSPM_rank
import Definitions.hex_7e.hex_6d.Def_SeqPostedPricing_MatroidSPM_span

open SeqPostedPricing.MatroidSPM

private theorem rank_maximal {n : ℕ} (Feas : Finset (Fin n) → Prop) (hmat : IsMatroid Feas)
    (S B : Finset (Fin n)) (hBS : B ⊆ S) (hB : Feas B)
    (hmax : ∀ e ∈ S, e ∉ B → ¬ Feas (insert e B)) :
    B.card = rank Feas S := by
  classical
  apply Nat.le_antisymm
  · exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBS, hB⟩)
  · apply Finset.sup_le
    intro A hA
    obtain ⟨hAS, hA⟩ := Finset.mem_filter.mp hA
    have hAS := Finset.mem_powerset.mp hAS
    by_contra h
    obtain ⟨e, he, hnew⟩ := hmat.2 A B hA hB (Nat.lt_of_not_ge h)
    obtain ⟨heA, heB⟩ := Finset.mem_sdiff.mp he
    exact hmax e (hAS heA) heB hnew


private theorem rank_mono_local {n : ℕ} (Feas : Finset (Fin n) → Prop)
    {S T : Finset (Fin n)} (hST : S ⊆ T) : rank Feas S ≤ rank Feas T := by
  classical
  apply Finset.sup_le
  intro A hA
  obtain ⟨hAS,hA⟩ := Finset.mem_filter.mp hA
  exact Finset.le_sup (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hAS).trans hST),hA⟩)

theorem solution {n : ℕ} (Feas : Finset (Fin n) → Prop) (hmat : IsMatroid Feas)
    (S : Finset (Fin n)) :
    S ⊆ span Feas S ∧ rank Feas (span Feas S) = rank Feas S ∧
      ∀ T : Finset (Fin n), S ⊆ T → rank Feas T = rank Feas S → T ⊆ span Feas S := by
  classical
  have hSspan : S ⊆ span Feas S := by
    intro e he
    simp [span, Finset.insert_eq_of_mem he]
  refine ⟨hSspan, ?_, ?_⟩
  · by_cases hnil : Feas ∅
    · obtain ⟨B,hB,hrank⟩ := Finset.exists_mem_eq_sup (S.powerset.filter Feas)
        ⟨∅, by simp [hnil]⟩ Finset.card
      obtain ⟨hBS,hB⟩ := Finset.mem_filter.mp hB
      have hBS := Finset.mem_powerset.mp hBS
      change rank Feas S = B.card at hrank
      have hmax : ∀ e ∈ span Feas S, e ∉ B → ¬ Feas (insert e B) := by
        intro e he heB hinsert
        have heq := (Finset.mem_filter.mp he).2
        have hi : (insert e B).card ≤ rank Feas (insert e S) :=
          Finset.le_sup (Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.insert_subset_insert e hBS),hinsert⟩)
        rw [heq, hrank, Finset.card_insert_of_notMem heB] at hi
        omega
      exact (rank_maximal Feas hmat (span Feas S) B (hBS.trans hSspan) hB hmax).symm.trans hrank.symm
    · have hnone : ∀ A, ¬ Feas A := fun A hA => hnil (hmat.1 A ∅ hA (Finset.empty_subset A))
      have hz : ∀ T, rank Feas T = 0 := by
        intro T
        simp [rank, Finset.filter_eq_empty_iff.mpr (fun A _ => hnone A)]
      rw [hz, hz]
  · intro T hST hrank e he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, le_antisymm ?_ ?_⟩
    · exact (rank_mono_local Feas (Finset.insert_subset he hST)).trans_eq hrank
    · exact rank_mono_local Feas (Finset.subset_insert e S)
