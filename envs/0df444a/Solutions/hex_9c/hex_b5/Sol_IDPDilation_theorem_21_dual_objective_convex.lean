-- Prove2me | solution 1 for IDPDilation.theorem_21_dual_objective_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:20:51.295845+00:00
-- url     : https://prove2.me/submissions/b8f26d05-200d-4628-a8b4-af3aa2dbed8b

import Mathlib

lemma doc_bdd {N : ℕ} (w : Fin N → ℝ) (Z : Set (Fin N → ℝ)) (hb : Bornology.IsBounded Z) :
    BddAbove ((fun z => w ⬝ᵥ z) '' Z) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  refine ⟨∑ i, |w i| * R, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hzR := hR hz
  rw [Metric.mem_closedBall, dist_zero_right] at hzR
  unfold dotProduct
  apply Finset.sum_le_sum
  intro i _
  have hzi : |z i| ≤ R := by
    have := norm_le_pi_norm z i
    rw [Real.norm_eq_abs] at this
    linarith
  calc w i * z i ≤ |w i * z i| := le_abs_self _
    _ = |w i| * |z i| := abs_mul _ _
    _ ≤ |w i| * R := mul_le_mul_of_nonneg_left hzi (abs_nonneg _)

lemma doc_convex {N k : ℕ} (v0 : Fin N → ℝ) (L : Matrix (Fin N) (Fin k) ℝ)
    (Z : Set (Fin N → ℝ)) (hne : Z.Nonempty) (hb : Bornology.IsBounded Z) :
    ConvexOn ℝ Set.univ (fun y : Fin k → ℝ => sSup ((fun z => (v0 + L.mulVec y) ⬝ᵥ z) '' Z)) := by
  refine ⟨convex_univ, ?_⟩
  intro y1 _ y2 _ a b ha hb' hab
  apply csSup_le (hne.image _)
  rintro _ ⟨z, hz, rfl⟩
  have e : (v0 + L.mulVec (a • y1 + b • y2)) ⬝ᵥ z =
      a * ((v0 + L.mulVec y1) ⬝ᵥ z) + b * ((v0 + L.mulVec y2) ⬝ᵥ z) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have : v0 ⬝ᵥ z = a * (v0 ⬝ᵥ z) + b * (v0 ⬝ᵥ z) := by rw [← add_mul, hab, one_mul]
    linarith
  show (v0 + L.mulVec (a • y1 + b • y2)) ⬝ᵥ z ≤ _
  rw [e]
  simp only [smul_eq_mul]
  have l1 : (v0 + L.mulVec y1) ⬝ᵥ z ≤ sSup ((fun z => (v0 + L.mulVec y1) ⬝ᵥ z) '' Z) :=
    le_csSup (doc_bdd _ Z hb) ⟨z, hz, rfl⟩
  have l2 : (v0 + L.mulVec y2) ⬝ᵥ z ≤ sSup ((fun z => (v0 + L.mulVec y2) ⬝ᵥ z) '' Z) :=
    le_csSup (doc_bdd _ Z hb) ⟨z, hz, rfl⟩
  have := mul_le_mul_of_nonneg_left l1 ha
  have := mul_le_mul_of_nonneg_left l2 hb'
  linarith

theorem solution {N k : ℕ} (v0 : Fin N → ℝ)
    (L : Matrix (Fin N) (Fin k) ℝ) (Z1 Z2 : Set (Fin N → ℝ)) (h1 : Z1.Nonempty)
    (h1b : Bornology.IsBounded Z1) (h2 : Z2.Nonempty) (h2b : Bornology.IsBounded Z2)
    (β : ℝ) (hβ : 0 ≤ β) :
    (∀ y : Fin k → ℝ, BddAbove ((fun z => (v0 + L.mulVec y) ⬝ᵥ z) '' Z1) ∧
      BddAbove ((fun z => (v0 + L.mulVec y) ⬝ᵥ z) '' Z2)) ∧
    ConvexOn ℝ Set.univ (fun y : Fin k → ℝ =>
      max (sSup ((fun z => (v0 + L.mulVec y) ⬝ᵥ z) '' Z1))
        (β * sSup ((fun z => (v0 + L.mulVec y) ⬝ᵥ z) '' Z2))) := by
  refine ⟨fun y => ⟨doc_bdd _ _ h1b, doc_bdd _ _ h2b⟩, ?_⟩
  have c1 := doc_convex v0 L Z1 h1 h1b
  have c2 := (doc_convex v0 L Z2 h2 h2b).smul hβ
  exact c1.sup c2
