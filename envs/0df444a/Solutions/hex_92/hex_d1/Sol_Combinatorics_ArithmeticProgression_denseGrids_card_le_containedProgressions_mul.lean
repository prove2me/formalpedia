-- Prove2me | solution 1 for Combinatorics.ArithmeticProgression.denseGrids_card_le_containedProgressions_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:01.898674+00:00
-- url     : https://prove2.me/submissions/4df43137-9d66-4080-986d-7b96ed972ee7

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_c0.hex_3f.Def_DensityHalesJewett_Varnavides
public import Theorems.hex_d6.hex_fe.Thm_Combinatorics_ArithmeticProgression_exists_containedProgression_of_dense_indices
public import Theorems.hex_c5.hex_0e.Thm_DensityHalesJewett_Subspace_mapLine_apply
public import Theorems.hex_f7.hex_d1.Thm_DensityHalesJewett_mem_fiber
public import Theorems.hex_78.hex_a8.Thm_DensityHalesJewett_prefixCoordinateSubspace_apply
attribute [local simp] DensityHalesJewett.Subspace.mapLine_apply
attribute [local simp] DensityHalesJewett.mem_fiber
attribute [local simp] DensityHalesJewett.prefixCoordinateSubspace_apply



set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics Combinatorics.ArithmeticProgression
namespace Combinatorics.ArithmeticProgression
theorem _root_.solution (k : ℕ) (hk : 3 ≤ k)
    (δ : ℝ) (hδ : 0 < δ) (m n D : ℕ) (hm : densityTheoremBound k δ ≤ m)
    (A : Finset ℕ) (hAn : A ⊆ range n) :
    #(denseGrids δ m n D A) ≤ #(containedProgressions k n A) * m ^ 2 := by
  classical
  let S := denseGrids δ m n D A
  have hex (p : ↥S) :
      ∃ q ∈ containedProgressions k n A,
        ∃ P : ArithmeticProgression ℕ k,
          P.start < m ∧ P.diff < m ∧
          q = (p.1.1 + P.start * p.1.2, P.diff * p.1.2) := by
    have hp := p.2
    dsimp only [S] at hp
    change p.1 ∈ (grids m n D).filter
      (fun r ↦ δ * m ≤ #(indicesIn m A r)) at hp
    rw [Finset.mem_filter] at hp
    refine exists_containedProgression_of_dense_indices k hk δ hδ m n hm A hAn p.1 ?_ hp.2
    rw [grids, Finset.mem_filter, Finset.mem_product] at hp
    exact ne_of_gt (Finset.mem_Icc.mp hp.1.1.2).1
  choose q hq P hP using hex
  have hfiber (y : ℕ × ℕ) :
      #{p ∈ (Finset.univ : Finset ↥S) | q p = y} ≤ m ^ 2 := by
    rw [pow_two, ← Finset.card_range (n := m), ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun p ↦ ((P p).start, (P p).diff))
    · intro p hp
      change ((P p).start, (P p).diff) ∈ range m ×ˢ range m
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      exact ⟨(hP p).1, (hP p).2.1⟩
    · intro p hp r hr hpr
      change p ∈ (Finset.univ : Finset ↥S).filter (fun p ↦ q p = y) at hp
      change r ∈ (Finset.univ : Finset ↥S).filter (fun p ↦ q p = y) at hr
      rw [Finset.mem_filter] at hp hr
      have hprstart : (P p).start = (P r).start := by simpa using congrArg Prod.fst hpr
      have hprdiff : (P p).diff = (P r).diff := by simpa using congrArg Prod.snd hpr
      have hqeq : q p = q r := hp.2.trans hr.2.symm
      rw [(hP p).2.2, (hP r).2.2, hprstart, hprdiff] at hqeq
      have hdiff : p.1.2 = r.1.2 :=
        Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (P r).diff_ne_zero) (congrArg Prod.snd hqeq)
      refine Subtype.ext (Prod.ext ?_ hdiff)
      have hqstart := congrArg Prod.fst hqeq
      rw [hdiff] at hqstart
      exact Nat.add_right_cancel hqstart
  calc
    #S = ∑ y ∈ (Finset.univ.image q),
        #{p ∈ (Finset.univ : Finset ↥S) | q p = y} := by
      rw [← Finset.card_eq_sum_card_image]
      simp
    _ ≤ ∑ _y ∈ (Finset.univ.image q), m ^ 2 := Finset.sum_le_sum fun y _ ↦ hfiber y
    _ = #(Finset.univ.image q) * m ^ 2 := by simp
    _ ≤ #(containedProgressions k n A) * m ^ 2 := by
      refine Nat.mul_le_mul_right _ (Finset.card_le_card ?_)
      intro y hy
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
      exact hq p
end Combinatorics.ArithmeticProgression
