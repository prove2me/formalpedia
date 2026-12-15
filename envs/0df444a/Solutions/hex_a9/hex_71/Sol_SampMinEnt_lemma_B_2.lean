-- Prove2me | solution 1 for SampMinEnt.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:35:21.276516+00:00
-- url     : https://prove2.me/submissions/375ce550-211f-425d-acdf-e662fdf60802

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators

open Matrix
open scoped ComplexOrder

open SampMinEnt in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (P P' : Matrix ι ι ℂ) (hP : IsProj P)
    (hP' : IsProj P') :
    (LinearMap.range (Matrix.mulVecLin P) ≤ LinearMap.range (Matrix.mulVecLin P') →
        LoewnerLE P P') ∧
      (LoewnerLE P P' → P * P' = P ∧ P' * P = P) := by
  obtain ⟨hPh, hPi⟩ := hP
  obtain ⟨hP'h, hP'i⟩ := hP'
  -- `P' * P = P` gives `P * P' = P` by taking adjoints
  have adj : P' * P = P → P * P' = P := fun h => by
    have := congrArg conjTranspose h
    rwa [conjTranspose_mul, hPh, hP'h] at this
  refine ⟨fun hr => ?_, fun hle => ?_⟩
  · have h1 : P' * P = P := by
      ext i j
      have hm : P *ᵥ Pi.single j 1 ∈ LinearMap.range (Matrix.mulVecLin P') :=
        hr ⟨Pi.single j 1, rfl⟩
      obtain ⟨w, hw⟩ := hm
      simp only [Matrix.mulVecLin_apply] at hw
      have key : (P' * P) *ᵥ Pi.single j 1 = P *ᵥ Pi.single j 1 := by
        rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, hP'i]
      have := congrFun key i
      simpa [Matrix.mulVec_single] using this
    have h2 := adj h1
    have hsq : (P' - P)ᴴ * (P' - P) = P' - P := by
      rw [conjTranspose_sub, hPh, hP'h, sub_mul, mul_sub, mul_sub, hP'i, hPi, h1, h2]
      abel
    unfold LoewnerLE
    rw [← hsq]
    exact posSemidef_conjTranspose_mul_self _
  · have hQh : (1 - P')ᴴ = 1 - P' := by rw [conjTranspose_sub, conjTranspose_one, hP'h]
    have hA : ((1 - P')ᴴ * (P' - P) * (1 - P')).PosSemidef :=
      hle.conjTranspose_mul_mul_same _
    have hB : ((P * (1 - P'))ᴴ * (P * (1 - P'))).PosSemidef :=
      posSemidef_conjTranspose_mul_self _
    have hrel : (1 - P')ᴴ * (P' - P) * (1 - P') = -((P * (1 - P'))ᴴ * (P * (1 - P'))) := by
      have hPP : ∀ X : Matrix ι ι ℂ, P * (P * X) = P * X := fun X => by
        rw [← Matrix.mul_assoc, hPi]
      rw [conjTranspose_mul, hQh, hPh]
      simp only [sub_mul, mul_sub, one_mul, mul_one, hP'i, Matrix.mul_assoc, hPi, hPP]
      noncomm_ring
    rw [hrel] at hA
    have hz : (P * (1 - P'))ᴴ * (P * (1 - P')) = 0 := by
      have t1 := hB.trace_nonneg
      have t2 := hA.trace_nonneg
      rw [trace_neg, neg_nonneg] at t2
      exact (hB.trace_eq_zero_iff).1 (le_antisymm t2 t1)
    rw [conjTranspose_mul_self_eq_zero, mul_sub, mul_one, sub_eq_zero] at hz
    exact ⟨hz.symm, by
      have := congrArg conjTranspose hz.symm
      rwa [conjTranspose_mul, hPh, hP'h] at this⟩
