-- Prove2me | solution 1 for SchmidtNonAdd.eq_16
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T16:17:58.677017+00:00
-- url     : https://prove2.me/submissions/1c1920aa-6467-4b83-a1f7-f906a209ad89

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

open SchmidtNonAdd

theorem solution (d : ℕ) (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) :
    (coherenceRankVec ψ : ℝ) ≥ l1Norm (proj ψ) + 1 ∧
      ((∀ i j, ψ i ≠ 0 → ψ j ≠ 0 → ‖ψ i‖ = ‖ψ j‖) →
        (coherenceRankVec ψ : ℝ) = l1Norm (proj ψ) + 1) := by
  let S : Finset (Fin d) := Finset.univ.filter (fun i => ψ i ≠ 0)
  have hS_supp : Function.support ψ = (S : Set (Fin d)) := by
    ext i
    simp [S, Function.mem_support]
  have hcard : coherenceRankVec ψ = S.card := by
    rw [coherenceRankVec, hS_supp, Set.ncard_coe_finset]
  have hsum_norm : ∑ i : Fin d, ‖ψ i‖ = ∑ i ∈ S, ‖ψ i‖ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  have hsum_sq : ∑ i ∈ S, ‖ψ i‖ ^ 2 = 1 := by
    rw [← hψ]
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  have hl1 : l1Norm (proj ψ) + 1 = (∑ i ∈ S, ‖ψ i‖) ^ 2 := by
    rw [← hsum_norm, sq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hunion : (Finset.univ : Finset (Fin d)).offDiag ∪ (Finset.univ : Finset (Fin d)).diag =
        Finset.univ ×ˢ Finset.univ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_offDiag, Finset.mem_diag, Finset.mem_product,
        Finset.mem_univ, true_and, iff_true]
      exact ne_or_eq i j
    have hdisj : Disjoint (Finset.univ : Finset (Fin d)).offDiag
        (Finset.univ : Finset (Fin d)).diag := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_offDiag] at hp1
      simp only [Finset.mem_diag] at hp2
      exact hp1.2.2 hp2.2
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_diag]
    rw [l1Norm, ← hψ]
    congr 1
    · apply Finset.sum_congr rfl
      intro p _
      simp [proj]
    · apply Finset.sum_congr rfl
      intro i _
      ring
  rw [hcard, hl1]
  refine ⟨?_, ?_⟩
  · have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => ‖ψ i‖)
    rw [hsum_sq, mul_one] at hcs
    exact hcs
  · intro heq
    have hSne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hsum_sq
      norm_num at hsum_sq
    obtain ⟨i₀, hi₀⟩ := hSne
    have hi₀_ne : ψ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
    have hconst : ∀ i ∈ S, ‖ψ i‖ = ‖ψ i₀‖ := fun i hi =>
      heq i i₀ (Finset.mem_filter.mp hi).2 hi₀_ne
    have h1 : ∑ i ∈ S, ‖ψ i‖ = (S.card : ℝ) * ‖ψ i₀‖ := by
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ S, ‖ψ i‖ ^ 2 = (S.card : ℝ) * ‖ψ i₀‖ ^ 2 := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [hconst i hi]), Finset.sum_const, nsmul_eq_mul]
    rw [hsum_sq] at h2
    rw [h1]
    calc (S.card : ℝ) = (S.card : ℝ) * 1 := (mul_one _).symm
      _ = (S.card : ℝ) * ((S.card : ℝ) * ‖ψ i₀‖ ^ 2) := by rw [h2]
      _ = ((S.card : ℝ) * ‖ψ i₀‖) ^ 2 := by ring
