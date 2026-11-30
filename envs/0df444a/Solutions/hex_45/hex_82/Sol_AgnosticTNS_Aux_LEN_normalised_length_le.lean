-- Prove2me | solution 1 for AgnosticTNS.Aux.LEN.normalised_length_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:46:19.206129+00:00
-- url     : https://prove2.me/submissions/9fb2f628-6506-4053-8c32-c75c5b795ceb

import Mathlib
import Definitions.hex_01.hex_71.Def_AgnosticTNS_Supplement_IsNormalised

namespace AgnosticTNS.Aux.LENpf
open AgnosticTNS

/-- Σ_i |I_i| = L − 1: every non-root step has exactly one parent, the root has none. -/
lemma sum_card_I {n : ℕ} (Ls : LearningSequence n) :
    ∑ i, (Ls.I i).card + 1 = Ls.L := by
  classical
  have hL := Ls.L_pos
  have h1 : ∑ i, (Ls.I i).card = ∑ j : Fin Ls.L, (Finset.univ.filter fun i => j ∈ Ls.I i).card := by
    rw [← Finset.card_sigma, ← Finset.card_sigma]
    refine Finset.card_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢; exact hp
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢; exact hp
    · intro p _; rfl
    · intro p _; rfl
  have h2 : ∀ j : Fin Ls.L, (Finset.univ.filter fun i => j ∈ Ls.I i).card =
      if j.val = Ls.L - 1 then 0 else 1 := by
    intro j
    split_ifs with hj
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      have : j = (⟨Ls.L - 1, by omega⟩ : Fin Ls.L) := Fin.ext hj
      exact Ls.root_no_parent i (this ▸ hi)
    · obtain ⟨i, hi, hu⟩ := Ls.parent_unique j hj
      rw [Finset.card_eq_one]
      refine ⟨i, ?_⟩
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hk => hu k hk, fun hk => hk ▸ hi⟩
  rw [h1, Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_ite, Finset.sum_const_zero,
    Finset.sum_const, smul_eq_mul, mul_one, zero_add]
  have hcard : (Finset.univ.filter fun j : Fin Ls.L => ¬ j.val = Ls.L - 1).card = Ls.L - 1 := by
    have : (Finset.univ.filter fun j : Fin Ls.L => ¬ j.val = Ls.L - 1) =
        Finset.univ.erase (⟨Ls.L - 1, by omega⟩ : Fin Ls.L) := by
      ext j; simp [Fin.ext_iff]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hcard]; omega

lemma card_fresh_le {n : ℕ} (Ls : LearningSequence n) :
    (Finset.univ.filter fun i => (Ls.F i).Nonempty).card ≤ n := by
  classical
  have : ((Finset.univ.filter fun i => (Ls.F i).Nonempty).biUnion Ls.F).card =
      ∑ i ∈ Finset.univ.filter fun i => (Ls.F i).Nonempty, (Ls.F i).card := by
    apply Finset.card_biUnion
    intro i _ j _ hij; exact Ls.F_disjoint i j hij
  have h1 : (Finset.univ.filter fun i => (Ls.F i).Nonempty).card ≤
      ∑ i ∈ Finset.univ.filter fun i => (Ls.F i).Nonempty, (Ls.F i).card := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro i hi
    simp only [Finset.mem_filter] at hi
    exact Finset.card_pos.2 hi.2
  have h2 := Finset.card_le_univ ((Finset.univ.filter fun i => (Ls.F i).Nonempty).biUnion Ls.F)
  rw [Fintype.card_fin] at h2
  omega

end AgnosticTNS.Aux.LENpf

open AgnosticTNS AgnosticTNS.Supplement AgnosticTNS.Aux.LENpf in
theorem solution {n : ℕ} (Ls : LearningSequence n) (hN : IsNormalised Ls) :
    Ls.L ≤ 2 * n - 1 := by
  classical
  have hsum := sum_card_I Ls
  have hA := card_fresh_le Ls
  set A := Finset.univ.filter fun i => (Ls.F i).Nonempty with hAdef
  set B := Finset.univ.filter fun i => ¬ (Ls.F i).Nonempty with hBdef
  have hAB : A.card + B.card = Ls.L := by
    rw [hAdef, hBdef, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fin]
  -- steps in B have at least two children
  have hB2 : ∀ i ∈ B, 2 ≤ (Ls.I i).card := by
    intro i hi
    simp only [hBdef, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.not_nonempty_iff_eq_empty] at hi
    have h1 : (Ls.I i).card ≠ 1 := fun h => hN i ⟨hi, h⟩
    have h0 : (Ls.I i).card ≠ 0 := by
      intro h
      rw [Finset.card_eq_zero] at h
      have := Ls.S_eq i
      rw [hi, h, Finset.biUnion_empty, Finset.empty_union] at this
      exact (Finset.not_nonempty_empty) (this ▸ Ls.S_nonempty i)
    omega
  have hBsum : 2 * B.card ≤ ∑ i, (Ls.I i).card := by
    calc 2 * B.card = ∑ _i ∈ B, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ B, (Ls.I i).card := Finset.sum_le_sum hB2
      _ ≤ ∑ i, (Ls.I i).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega
