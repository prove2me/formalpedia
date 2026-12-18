-- Prove2me | solution 1 for MixedTomoReduction.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:08:27.426484+00:00
-- url     : https://prove2.me/submissions/183a5862-b1c7-4b30-ad68-5751f4ba4148

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur
import Theorems.hex_75.hex_22.Thm_MixedTomoReduction_lemma_3_6
import Theorems.hex_c4.hex_5f.Thm_MixedTomoReduction_lemma_3_7

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder
open Classical

namespace MixedTomoReduction

/-- Cells of a diagram in `partitions n d` lie in the box `[0, d) × [0, n)`. -/
lemma l62_cells_box {n d : ℕ} (L : YoungDiagram) (hL : L ∈ partitions n d) :
    ∀ c ∈ L.cells, c.1 < d ∧ c.2 < n := by
  unfold partitions at hL
  rw [Finset.mem_filter] at hL
  have h1 := hL.1
  unfold diagramsInBox at h1
  obtain ⟨S, hS, hLS⟩ := Finset.mem_biUnion.mp h1
  by_cases hs : IsLowerSet (S : Set (ℕ × ℕ))
  · rw [dif_pos hs, Finset.mem_singleton] at hLS
    intro c hc
    have hc' : c ∈ S := by rw [hLS] at hc; exact hc
    have := Finset.mem_powerset.mp hS hc'
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at this
    exact this
  · rw [dif_neg hs] at hLS
    exact absurd hLS (Finset.notMem_empty _)

lemma l62_height_le {n d : ℕ} (L : YoungDiagram) (hL : L ∈ partitions n d) : height L ≤ d := by
  unfold height
  by_contra h
  push Not at h
  have hmem : (d, 0) ∈ L := YoungDiagram.mem_iff_lt_colLen.mpr h
  exact absurd (l62_cells_box L hL (d, 0) hmem).1 (lt_irrefl d)

lemma l62_height_pos {n d : ℕ} (hn : 1 ≤ n) (L : YoungDiagram) (hL : L ∈ partitions n d) :
    1 ≤ height L := by
  unfold partitions at hL
  rw [Finset.mem_filter] at hL
  have hcard : L.cells.card = n := hL.2
  have hne : L.cells.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨c, hc⟩ := hne
  have h00 : (0, 0) ∈ L := L.isLowerSet (show (0, 0) ≤ c from ⟨Nat.zero_le _, Nat.zero_le _⟩) hc
  have := YoungDiagram.mem_iff_lt_colLen.mp h00
  unfold height
  omega

/-- Tracing out the `B` registers after `(U₁ ⊗ U₂)† · X · (U₁ ⊗ U₂)` is `U₁† tr_B(X) U₁`. -/
lemma l62_partialTrace_conj {d ℓ n : ℕ} (T₁ : SchurTransform d n) (T₂ : SchurTransform ℓ n)
    (X : Op (SchurIdx d n × SchurIdx ℓ n)) :
    partialTrace n ((doubleU T₁ T₂).conjTranspose * X * doubleU T₁ T₂) =
      T₁.U.conjTranspose * traceB1 X * T₁.U := by
  have hco : ∀ b b' : SchurIdx ℓ n,
      ∑ z : Word (Fin ℓ) n, star (T₂.U b z) * T₂.U b' z = if b' = b then 1 else 0 := by
    intro b b'
    have h := congrFun (congrFun T₂.coisometry b') b
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.conjTranspose_apply, mul_comm]
  ext i j
  rw [partialTrace]
  have hentry : ∀ z : Word (Fin ℓ) n,
      ((doubleU T₁ T₂).conjTranspose * X * doubleU T₁ T₂) (fun t => (i t, z t))
        (fun t => (j t, z t)) =
      ∑ p : SchurIdx d n × SchurIdx ℓ n, ∑ q : SchurIdx d n × SchurIdx ℓ n,
        (star (T₁.U q.1 i) * X q p * T₁.U p.1 j) * (star (T₂.U q.2 z) * T₂.U p.2 z) := by
    intro z
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.conjTranspose_apply]
    show star (T₁.U q.1 i * T₂.U q.2 z) * X q p * (T₁.U p.1 j * T₂.U p.2 z) = _
    rw [star_mul']
    ring
  rw [Finset.sum_congr rfl fun z _ => hentry z]
  rw [Finset.sum_comm]
  have h3 : (∑ p : SchurIdx d n × SchurIdx ℓ n, ∑ z : Word (Fin ℓ) n,
      ∑ q : SchurIdx d n × SchurIdx ℓ n,
        (star (T₁.U q.1 i) * X q p * T₁.U p.1 j) * (star (T₂.U q.2 z) * T₂.U p.2 z)) =
      ∑ p : SchurIdx d n × SchurIdx ℓ n, ∑ q : SchurIdx d n × SchurIdx ℓ n,
        (star (T₁.U q.1 i) * X q p * T₁.U p.1 j) * (if p.2 = q.2 then 1 else 0) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.mul_sum, hco]
  rw [h3]
  -- RHS
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, traceB1]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single y]
  · rw [if_pos rfl, mul_one]
  · intro c _ hc
    rw [if_neg (Ne.symm hc), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma l62_conj_sum {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β] (A : Matrix β α ℂ)
    (B : Matrix α β ℂ) (c : ι → ℝ) (X : ι → Matrix α α ℂ) :
    A * (∑ L, c L • X L) * B = ∑ L, c L • (A * X L * B) := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

lemma l62_marginal_sum {ι a : Type} [Fintype ι] [Fintype a] {n : ℕ} (k : ℕ) (c : ι → ℝ)
    (X : ι → Op (Word a n)) :
    marginal k (∑ L, c L • X L) = ∑ L, c L • marginal k (X L) := by
  ext i j
  simp only [marginal, Matrix.sum_apply, Matrix.smul_apply]
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum]

/-- `tr_{k+1 … n} ρ^{⊗n} = ρ^{⊗k}` for a trace-one `ρ`. -/
lemma l62_marginal_tensorPower {d n k : ℕ} (hkn : k ≤ n) (ρ : Op (Fin d)) (htr : ρ.trace = 1) :
    marginal k (tensorPower n ρ) = tensorPower k ρ := by
  ext i j
  simp only [marginal, tensorPower]
  have hsplit : ∀ z : Word (Fin d) (n - k),
      (∏ t : Fin n, ρ (joinAt k i z t) (joinAt k j z t)) =
        (∏ t : Fin k, ρ (i t) (j t)) * ∏ s : Fin (n - k), ρ (z s) (z s) := by
    intro z
    let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hkn))
    rw [← e.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      have ha : (e (Sum.inl a)).val = a.val := rfl
      have hlt : (e (Sum.inl a)).val < k := by rw [ha]; exact a.isLt
      simp only [joinAt, dif_pos hlt]
      rfl
    · refine Finset.prod_congr rfl fun b _ => ?_
      have hb : (e (Sum.inr b)).val = k + b.val := rfl
      have hnlt : ¬ (e (Sum.inr b)).val < k := by rw [hb]; omega
      simp only [joinAt, dif_neg hnlt]
      have : (⟨(e (Sum.inr b)).val - k, by have := (e (Sum.inr b)).isLt; omega⟩ : Fin (n - k)) = b := by
        apply Fin.ext
        simp only [hb]
        omega
      rw [this]
  simp_rw [hsplit]
  rw [← Finset.mul_sum]
  have hsum : (∑ z : Word (Fin d) (n - k), ∏ s : Fin (n - k), ρ (z s) (z s)) = 1 := by
    have := Fintype.sum_pow (fun a : Fin d => ρ a a) (n - k)
    rw [← this]
    have htr' : (∑ a : Fin d, ρ a a) = 1 := by rw [← htr]; rfl
    rw [htr', one_pow]
  rw [hsum, mul_one]

end MixedTomoReduction

open MixedTomoReduction

/-- Lemma 6.2 (p. 38): `E_λ[tr_{A_{k+1}…Aₙ, B₁…Bₙ}(τ_λ(ρ))] = ρ^{⊗k}` for `1 ≤ k ≤ n`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem solution (d n : ℕ) (T : SchurTransform d n) (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n)
    (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    wssMean T ρ (fun L => marginal k (partialTrace n (tauState T Tℓ ρ L))) =
      tensorPower k ρ := by
  -- each quasi-purified state has the right reduced state on the `A` registers
  have h1 : ∀ L : PartIdx n d,
      partialTrace n (tauState T Tℓ ρ L) = T.U.conjTranspose * postWSS T ρ L * T.U := by
    intro L
    unfold tauState
    simp only
    rw [l62_partialTrace_conj]
    rw [lemma_3_6 d (height L.val) n (l62_height_pos (by omega) L.val L.property)
      (l62_height_le L.val L.property) T ρ hρ L le_rfl]
  simp_rw [h1]
  -- linearity of `marginal` and of the conjugation
  have h2 : wssMean T ρ (fun L => marginal k (T.U.conjTranspose * postWSS T ρ L * T.U)) =
      marginal k (T.U.conjTranspose * wssMean T ρ (fun L => postWSS T ρ L) * T.U) := by
    unfold wssMean
    rw [l62_conj_sum, l62_marginal_sum]
  rw [h2, lemma_3_7 d n T ρ hρ]
  rw [show T.U.conjTranspose * (T.U * tensorPower n ρ * T.U.conjTranspose) * T.U =
      (T.U.conjTranspose * T.U) * tensorPower n ρ * (T.U.conjTranspose * T.U) by
      simp only [Matrix.mul_assoc]]
  rw [T.isometry, Matrix.one_mul, Matrix.mul_one]
  exact l62_marginal_tensorPower hkn ρ hρ.2
