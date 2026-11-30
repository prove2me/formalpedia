-- Prove2me | solution 1 for FourBlockIP.FPT.lemma_1_affine_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:53:24.690901+00:00
-- url     : https://prove2.me/submissions/038353a4-177a-4c83-8a71-aa4f0b4fb7c8

import Mathlib

theorem solution {ι : Type} [Fintype ι] {m : ℕ} (w : ι → Fin m → ℝ)
    (hw : AffineIndependent ℝ w) (φ : ι → ℝ) :
    ∃ h : (Fin m → ℝ) →ᵃ[ℝ] ℝ, ∀ i, h (w i) = φ i := by
  classical
  have hs : AffineIndependent ℝ (fun p => p : Set.range w → (Fin m → ℝ)) := hw.range
  obtain ⟨t, hst, hti, htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis t ℝ (Fin m → ℝ) := ⟨(↑), hti, by rw [Subtype.range_coe, htop]⟩
  have hb : ∀ p : t, b p = (p : Fin m → ℝ) := fun _ => rfl
  let pt : ι → t := fun i => ⟨w i, hst (Set.mem_range_self i)⟩
  refine ⟨∑ i, φ i • b.coord (pt i), fun j => ?_⟩
  have hwj : w j = b (pt j) := rfl
  have hsum : ∀ (S : Finset ι) (x : Fin m → ℝ),
      (∑ i ∈ S, φ i • b.coord (pt i)) x = ∑ i ∈ S, φ i * b.coord (pt i) x := by
    intro S x
    induction S using Finset.induction_on with
    | empty => simp [AffineMap.coe_zero]
    | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AffineMap.coe_add, Pi.add_apply, ih, AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hwj, hsum]
  simp only [AffineBasis.coord_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have : pt i ≠ pt j := by
      intro h
      apply hij
      exact hw.injective (congrArg Subtype.val h)
    simp [this]
  · simp
