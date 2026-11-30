-- Prove2me | solution 1 for SATotalCoeffLB.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:45:16.660744+00:00
-- url     : https://prove2.me/submissions/9df59941-c603-4c7e-a6a6-65974575cce0

import Mathlib
import Definitions.hex_e4.hex_c7.Def_SATotalCoeffLB_qrank
import Definitions.hex_b7.hex_a2.Def_SATotalCoeffLB_formOf

open SATotalCoeffLB

namespace SolCL16

open Classical in
/-- row support of the polar matrix has at most 8 elements -/
theorem row_supp_le (n : ℕ) (E : Finset (Pair n))
    (hdeg : ∀ v : Fin n, (E.filter fun e => e.1.1 = v ∨ e.1.2 = v).card ≤ 8)
    (z : E → ZMod 2) (i : Fin n) :
    (Finset.univ.filter fun j => polar (formOf E z) i j ≠ 0).card ≤ 8 := by
  let g : Pair n → Fin n := fun e => if e.1.1 = i then e.1.2 else e.1.1
  have hsub : (Finset.univ.filter fun j => polar (formOf E z) i j ≠ 0) ⊆
      (E.filter fun e => e.1.1 = i ∨ e.1.2 = i).image g := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_image, Finset.mem_filter]
    unfold polar at hj
    by_cases h1 : i < j
    · rw [dif_pos h1] at hj
      refine ⟨⟨(i, j), h1⟩, ⟨?_, Or.inl rfl⟩, by simp [g]⟩
      by_contra hE; exact hj (by simp [formOf, dif_neg hE])
    · rw [dif_neg h1] at hj
      by_cases h2 : j < i
      · rw [dif_pos h2] at hj
        refine ⟨⟨(j, i), h2⟩, ⟨?_, Or.inr rfl⟩, ?_⟩
        · by_contra hE; exact hj (by simp [formOf, dif_neg hE])
        · simp only [g]; rw [if_neg (ne_of_lt h2)]
      · rw [dif_neg h2] at hj; exact absurd rfl hj
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hdeg i))

open Classical in
theorem nz_le_rank (n : ℕ) (E : Finset (Pair n))
    (hdeg : ∀ v : Fin n, (E.filter fun e => e.1.1 = v ∨ e.1.2 = v).card ≤ 8)
    (z : E → ZMod 2) :
    (Finset.univ.filter fun j => ∃ i, polar (formOf E z) i j ≠ 0).card ≤ 8 * qrank (formOf E z) := by
  set B := polar (formOf E z)
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent (ZMod 2) (Set.range B.row)
  have hrank : qrank (formOf E z) = b.toFinset.card := by
    unfold qrank
    rw [Matrix.rank_eq_finrank_span_row, ← hbspan]
    exact finrank_span_set_eq_card hbli
  have hcov : (Finset.univ.filter fun j => ∃ i, B i j ≠ 0) ⊆
      b.toFinset.biUnion (fun u => Finset.univ.filter fun j => u j ≠ 0) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨i, hi⟩ := hj
    by_contra hcon
    simp only [Finset.mem_biUnion, Set.mem_toFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, not_exists, not_and, not_not] at hcon
    have hle : Submodule.span (ZMod 2) b ≤ LinearMap.ker (LinearMap.proj j : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
      rw [Submodule.span_le]
      intro u hu
      simp [hcon u hu]
    have hmem : B.row i ∈ Submodule.span (ZMod 2) b := by
      rw [hbspan]; exact Submodule.subset_span ⟨i, rfl⟩
    have := hle hmem
    simp only [LinearMap.mem_ker, LinearMap.proj_apply] at this
    exact hi this
  calc _ ≤ _ := Finset.card_le_card hcov
    _ ≤ ∑ u ∈ b.toFinset, (Finset.univ.filter fun j => u j ≠ 0).card := Finset.card_biUnion_le
    _ ≤ ∑ u ∈ b.toFinset, 8 := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        rw [Set.mem_toFinset] at hu
        obtain ⟨i, rfl⟩ := hbsub hu
        exact row_supp_le n E hdeg z i
    _ = 8 * qrank (formOf E z) := by rw [Finset.sum_const, smul_eq_mul, hrank, mul_comm]

open Classical in
theorem wt_le_nz (n : ℕ) (E : Finset (Pair n))
    (hdeg : ∀ v : Fin n, (E.filter fun e => e.1.1 = v ∨ e.1.2 = v).card ≤ 8)
    (z : E → ZMod 2) :
    2 * hammingNorm z ≤ 8 * (Finset.univ.filter fun j => ∃ i, polar (formOf E z) i j ≠ 0).card := by
  set NZ := (Finset.univ.filter fun j => ∃ i, polar (formOf E z) i j ≠ 0)
  set Supp : Finset E := Finset.univ.filter fun e => z e ≠ 0
  have hw : hammingNorm z = Supp.card := rfl
  have hval : ∀ e ∈ Supp, formOf E z e.1 ≠ 0 := by
    intro e he
    simp only [Supp, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simpa [formOf, dif_pos e.2] using he
  have h1 : ∀ e ∈ Supp, e.1.1.1 ∈ NZ := by
    intro e he
    simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨e.1.1.2, ?_⟩
    unfold polar
    rw [dif_neg (not_lt.2 (le_of_lt e.1.2)), dif_pos e.1.2]
    exact hval e he
  have h2 : ∀ e ∈ Supp, e.1.1.2 ∈ NZ := by
    intro e he
    simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨e.1.1.1, ?_⟩
    unfold polar
    rw [dif_pos e.1.2]
    exact hval e he
  have c1 := Finset.card_eq_sum_card_fiberwise (f := fun e : E => e.1.1.1) (s := Supp) (t := NZ) h1
  have c2 := Finset.card_eq_sum_card_fiberwise (f := fun e : E => e.1.1.2) (s := Supp) (t := NZ) h2
  have hfib : ∀ v ∈ NZ, (Supp.filter fun e : E => e.1.1.1 = v).card +
      (Supp.filter fun e : E => e.1.1.2 = v).card ≤ 8 := by
    intro v _
    rw [← Finset.card_union_of_disjoint]
    · rw [← Finset.filter_or]
      refine le_trans ?_ (hdeg v)
      refine Finset.card_le_card_of_injOn (fun e : E => e.1) ?_ ?_
      · intro e he
        simp only [Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq, Finset.mem_coe] at he ⊢
        exact ⟨e.2, he.2⟩
      · intro e _ e' _ h; exact Subtype.ext h
    · rw [Finset.disjoint_filter]
      intro e _ h h'
      have := e.1.2
      rw [h, h'] at this
      exact lt_irrefl _ this
  have : Supp.card + Supp.card ≤ ∑ v ∈ NZ, 8 := by
    calc Supp.card + Supp.card = ∑ v ∈ NZ, ((Supp.filter fun e : E => e.1.1.1 = v).card +
        (Supp.filter fun e : E => e.1.1.2 = v).card) := by
          rw [Finset.sum_add_distrib, ← c1, ← c2]
      _ ≤ _ := ?_
    exact Finset.sum_le_sum hfib
  rw [Finset.sum_const, smul_eq_mul] at this
  rw [hw]; linarith

end SolCL16

open SolCL16 in
theorem solution (n : ℕ) (E : Finset (Pair n))
    (hdeg : ∀ v : Fin n, (E.filter fun e => e.1.1 = v ∨ e.1.2 = v).card ≤ 8) (hm : 2 * n ≤ E.card)
    (δ : ℝ) (hδ : 0 < δ) (C : Submodule (ZMod 2) (E → ZMod 2))
    (hdist : ∀ z ∈ C, z ≠ 0 → δ * E.card ≤ (hammingNorm z : ℝ)) :
    ∀ z ∈ C, z ≠ 0 → δ * n / 16 ≤ (qrank (formOf E z) : ℝ) := by
  intro z hz hz0
  have a := hdist z hz hz0
  have b := wt_le_nz n E hdeg z
  have c := nz_le_rank n E hdeg z
  have b' : (2 * hammingNorm z : ℝ) ≤ 8 * (Finset.univ.filter fun j => ∃ i, polar (formOf E z) i j ≠ 0).card := by
    exact_mod_cast b
  have c' : ((Finset.univ.filter fun j => ∃ i, polar (formOf E z) i j ≠ 0).card : ℝ) ≤ 8 * qrank (formOf E z) := by
    exact_mod_cast c
  have hm' : (2 * n : ℝ) ≤ E.card := by exact_mod_cast hm
  have : δ * (2 * n) ≤ δ * E.card := mul_le_mul_of_nonneg_left hm' hδ.le
  nlinarith
