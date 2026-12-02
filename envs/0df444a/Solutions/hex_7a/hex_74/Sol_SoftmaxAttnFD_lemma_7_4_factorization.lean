-- Prove2me | solution 1 for SoftmaxAttnFD.lemma_7_4_factorization
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:29:18.830971+00:00
-- url     : https://prove2.me/submissions/de5345b9-376b-47ae-8ada-675ef94430fb

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace SoftmaxAttnFD

/-- **Proof of Lemma 7.4, p.28** (arXiv:2611.06055, sha256 a60f7609…): the column-anchor and row-anchor
factorizations of a block, with the bounds on their diagonal factors.

**Formalization Note** This item is the mathematics inside the proof, and not Lemma 7.4 itself: the
lemma's expected-time clause and its algorithm are carried by Proposition 5.6. The data are real. The
hypotheses are the block (`I`, `J` nonempty), nonpositive scores on the block, and the anchor
condition. -/
theorem _root_.solution {ι κ : Type*} (e : ℕ) (I : Finset ι) (J : Finset κ)
    (hI : I.Nonempty) (hJ : J.Nonempty) (u : ι → Fin e → ℝ) (p : κ → Fin e → ℝ)
    (bi : ι → ℝ) (c : κ → ℝ) (x : ι → κ → ℝ) (hx : ∀ i j, x i j = u i ⬝ᵥ p j + bi i + c j)
    (hneg : ∀ i ∈ I, ∀ j ∈ J, x i j ≤ 0) (Lanc : ℝ) (w : κ → ℝ) :
    (∀ j₀ ∈ J, (∀ i ∈ I, -Lanc ≤ x i j₀) →
      let p' : κ → Fin e → ℝ := fun j => p j - p j₀
      let c' : κ → ℝ := fun j => c j - c j₀
      let M' : κ → ℝ := fun j => I.sup' hI fun i => p' j ⬝ᵥ u i
      let T : κ → ι → ℝ := fun j i => Real.exp (p' j ⬝ᵥ u i - M' j)
      let drow : ι → ℝ := fun i => Real.exp (Lanc + x i j₀)
      let dcol : κ → ℝ := fun j => Real.exp (c' j + M' j - Lanc)
      (∀ i ∈ I, ∀ j ∈ J, x i j - x i j₀ = u i ⬝ᵥ p' j + c' j) ∧
      (∀ i ∈ I, ∀ j ∈ J, Real.exp (x i j) = drow i * T j i * dcol j) ∧
      (∀ i ∈ I, ∑ j ∈ J, Real.exp (x i j) * w j = drow i * ∑ j ∈ J, T j i * (dcol j * w j)) ∧
      (∀ i ∈ I, 1 ≤ drow i ∧ drow i ≤ Real.exp Lanc) ∧
      (∀ j ∈ J, 0 < dcol j ∧ dcol j ≤ 1)) ∧
    (∀ i₀ ∈ I, (∀ j ∈ J, -Lanc ≤ x i₀ j) →
      let u' : ι → Fin e → ℝ := fun i => u i - u i₀
      let M' : ι → ℝ := fun i => J.sup' hJ fun j => u' i ⬝ᵥ p j
      let T : ι → κ → ℝ := fun i j => Real.exp (u' i ⬝ᵥ p j - M' i)
      let drow : ι → ℝ := fun i => Real.exp (bi i - bi i₀ + M' i)
      let dcol : κ → ℝ := fun j => Real.exp (x i₀ j)
      (∀ i ∈ I, ∀ j ∈ J, Real.exp (x i j) = drow i * T i j * dcol j) ∧
      (∀ i ∈ I, ∑ j ∈ J, Real.exp (x i j) * w j = drow i * ∑ j ∈ J, T i j * (dcol j * w j)) ∧
      (∀ i ∈ I, 0 < drow i ∧ drow i ≤ Real.exp Lanc) ∧
      (∀ j ∈ J, Real.exp (-Lanc) ≤ dcol j ∧ dcol j ≤ 1))  := by
  classical
  constructor
  · intro j₀ hj₀ hlow p' c' M' T drow dcol
    have hd1 : ∀ i ∈ I, ∀ j ∈ J, x i j - x i j₀ = u i ⬝ᵥ p' j + c' j := by
      intro i hi j hj
      simp only [p', c', hx, dotProduct_sub]
      ring
    have hMle : ∀ j ∈ J, ∀ i ∈ I, p' j ⬝ᵥ u i ≤ M' j := fun j hj i hi =>
      Finset.le_sup' (fun i => p' j ⬝ᵥ u i) hi
    refine ⟨hd1, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj
      simp only [T, drow, dcol]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have := hd1 i hi j hj
      rw [dotProduct_comm] at this
      linarith
    · intro i hi
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have : Real.exp (x i j) = drow i * T j i * dcol j := by
        simp only [T, drow, dcol]
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        have := hd1 i hi j hj
        rw [dotProduct_comm] at this
        linarith
      rw [this]; ring
    · intro i hi
      constructor
      · simp only [drow]
        rw [Real.one_le_exp_iff]
        linarith [hlow i hi]
      · simp only [drow]
        apply Real.exp_le_exp.2
        linarith [hneg i hi j₀ hj₀]
    · intro j hj
      refine ⟨Real.exp_pos _, ?_⟩
      simp only [dcol]
      rw [Real.exp_le_one_iff]
      have hI' := hI
      obtain ⟨i1, hi1⟩ := hI'
      have : M' j + c' j ≤ Lanc := by
        have h1 : M' j ≤ Lanc - c' j := by
          refine Finset.sup'_le hI _ (fun i hi => ?_)
          have := hd1 i hi j hj
          rw [dotProduct_comm] at this
          linarith [hneg i hi j hj, hlow i hi]
        linarith
      linarith
  · intro i₀ hi₀ hlow u' M' T drow dcol
    have hd1 : ∀ i ∈ I, ∀ j ∈ J, x i j - x i₀ j = u' i ⬝ᵥ p j + (bi i - bi i₀) := by
      intro i hi j hj
      simp only [u', hx, sub_dotProduct]
      ring
    have hMle : ∀ i ∈ I, ∀ j ∈ J, u' i ⬝ᵥ p j ≤ M' i := fun i hi j hj =>
      Finset.le_sup' (fun j => u' i ⬝ᵥ p j) hj
    have hexp : ∀ i ∈ I, ∀ j ∈ J, Real.exp (x i j) = drow i * T i j * dcol j := by
      intro i hi j hj
      simp only [T, drow, dcol]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      have := hd1 i hi j hj
      linarith
    refine ⟨hexp, ?_, ?_, ?_⟩
    · intro i hi
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [hexp i hi j hj]; ring
    · intro i hi
      refine ⟨Real.exp_pos _, ?_⟩
      simp only [drow]
      apply Real.exp_le_exp.2
      have h1 : M' i ≤ Lanc - (bi i - bi i₀) := by
        refine Finset.sup'_le hJ _ (fun j hj => ?_)
        have := hd1 i hi j hj
        linarith [hlow j hj, hneg i hi j hj]
      linarith
    · intro j hj
      constructor
      · simp only [dcol]
        exact Real.exp_le_exp.2 (hlow j hj)
      · simp only [dcol]
        rw [Real.exp_le_one_iff]
        exact hneg i₀ hi₀ j hj


end SoftmaxAttnFD

