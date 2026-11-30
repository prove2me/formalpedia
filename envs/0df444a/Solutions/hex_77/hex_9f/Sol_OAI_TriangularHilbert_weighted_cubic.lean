-- Prove2me | solution 1 for OAI.TriangularHilbert.weighted_cubic
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T03:37:22.985677+00:00
-- url     : https://prove2.me/submissions/e20cbc6b-eb0d-4427-9379-5b85e1af13a0

import Mathlib
import Definitions.hex_7e.hex_52.Def_TriangularHilbert
import Definitions.hex_a9.hex_bb.Def_OAI_Analysis_TriangularHilbert_Gaussian
import Definitions.hex_3c.hex_48.Def_OAI_Analysis_TriangularHilbert_MeshMass
import Definitions.hex_d6.hex_ef.Def_OAI_Analysis_TriangularHilbert_GaussianMoments
import Definitions.hex_36.hex_9d.Def_OAI_Analysis_TriangularHilbert_SignedWindowScalar
import Definitions.hex_4d.hex_c5.Def_OAI_Analysis_TriangularHilbert_MatrixSupport
import Definitions.hex_11.hex_d8.Def_OAI_Analysis_TriangularHilbert_Support
import Definitions.hex_91.hex_b7.Def_OAI_Analysis_TriangularHilbert_WeightedGram
import Definitions.hex_ee.hex_c8.Def_OAI_Analysis_TriangularHilbert_WeightedStar
import Definitions.hex_0e.hex_86.Def_OAI_Analysis_TriangularHilbert_GroupedGaussian
import Definitions.hex_e8.hex_ac.Def_OAI_Analysis_TriangularHilbert_HeatStar
import Definitions.hex_fc.hex_f4.Def_OAI_Analysis_TriangularHilbert_HeatCost
import Definitions.hex_50.hex_0a.Def_OAI_Analysis_TriangularHilbert_NormBounds
import Definitions.hex_fa.hex_50.Def_OAI_Analysis_TriangularHilbert_HeatInsert
import Definitions.hex_fc.hex_fc.Def_OAI_Analysis_TriangularHilbert_GaussianDom
import Definitions.hex_ab.hex_d4.Def_OAI_Analysis_TriangularHilbert_PlaneChart
import Definitions.hex_8d.hex_19.Def_OAI_Analysis_TriangularHilbert_PlaneDom
import Definitions.hex_a0.hex_04.Def_OAI_Analysis_TriangularHilbert_HeatBound
import Definitions.hex_19.hex_7b.Def_OAI_Analysis_TriangularHilbert_GramDeriv
import Definitions.hex_c4.hex_6a.Def_OAI_Analysis_TriangularHilbert_PlaneIntegral
import Definitions.hex_51.hex_1c.Def_OAI_Analysis_TriangularHilbert_PlaneDissipation
import Definitions.hex_6f.hex_e3.Def_OAI_Analysis_TriangularHilbert_SignedTraceOrder
import Definitions.hex_6b.hex_83.Def_OAI_Analysis_TriangularHilbert_MassPlane
import Definitions.hex_22.hex_0b.Def_OAI_Analysis_TriangularHilbert_SignedConvolution
import Definitions.hex_04.hex_e1.Def_OAI_Analysis_TriangularHilbert_RankJump
import Definitions.hex_47.hex_92.Def_OAI_Analysis_TriangularHilbert_ZeroStar
import Definitions.hex_dc.hex_55.Def_OAI_Analysis_TriangularHilbert_StarJump

open OAI OAI.TriangularHilbert
universe uι
open scoped BigOperators
theorem h43_wcs {κ : Type*} (s : Finset κ) (w x y : κ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * x i * y i) ^ 2 ≤ (∑ i ∈ s, w i * x i ^ 2) * (∑ i ∈ s, w i * y i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i) * x i) (fun i => Real.sqrt (w i) * y i)
  have e1 : ∀ i ∈ s, Real.sqrt (w i) * x i * (Real.sqrt (w i) * y i) = w i * x i * y i := by
    intro i hi; rw [show Real.sqrt (w i) * x i * (Real.sqrt (w i) * y i) = Real.sqrt (w i) ^ 2 * x i * y i by ring,
      Real.sq_sqrt (hw i hi)]
  have e2 : ∀ z : κ → ℝ, ∀ i ∈ s, (Real.sqrt (w i) * z i) ^ 2 = w i * z i ^ 2 := by
    intro z i hi; rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl (e2 x), Finset.sum_congr rfl (e2 y)] at h
  exact h

theorem solution {ι : Type uι} (s : Finset ι) (a w : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, a i^2*w i) * Real.sqrt (∑ i ∈ s, a i^2*w i) ≤
      (∑ i ∈ s, a i^3*w i) * Real.sqrt (∑ i ∈ s, w i) := by
  set X := ∑ i ∈ s, a i^2*w i with hXd
  set Y := ∑ i ∈ s, a i^3*w i with hYd
  set Z := ∑ i ∈ s, a i*w i with hZd
  set W := ∑ i ∈ s, w i with hWd
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun i hi => mul_nonneg (sq_nonneg _) (hw i hi)
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun i hi => mul_nonneg (pow_nonneg (ha i hi) _) (hw i hi)
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (hw i hi)
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i hi => hw i hi
  have h1 : X ^ 2 ≤ Y * Z := by
    have h := h43_wcs s w (fun i => a i * Real.sqrt (a i)) (fun i => Real.sqrt (a i)) hw
    have q := fun i (hi : i ∈ s) => Real.sq_sqrt (ha i hi)
    rw [Finset.sum_congr rfl (fun i hi => show w i * (a i * Real.sqrt (a i)) * Real.sqrt (a i) = a i^2*w i by
          rw [show w i * (a i * Real.sqrt (a i)) * Real.sqrt (a i) = w i * a i * Real.sqrt (a i)^2 by ring, q i hi]; ring),
      Finset.sum_congr rfl (fun i hi => show w i * (a i * Real.sqrt (a i))^2 = a i^3*w i by
          rw [mul_pow, q i hi]; ring),
      Finset.sum_congr rfl (fun i hi => show w i * (Real.sqrt (a i))^2 = a i*w i by rw [q i hi]; ring)] at h
    exact h
  have h2 : Z ^ 2 ≤ X * W := by
    have h := h43_wcs s w a (fun _ => 1) hw
    simp only [mul_one, one_pow] at h
    rw [Finset.sum_congr rfl (fun i _ => show w i * a i ^ 2 = a i^2*w i by ring),
      Finset.sum_congr rfl (fun i _ => show w i * a i = a i*w i by ring)] at h
    exact h
  have h3 : X ^ 3 ≤ Y ^ 2 * W := by
    rcases hX0.eq_or_lt with h0 | h0
    · rw [← h0]; simp; positivity
    · have h4 : X ^ 4 ≤ Y ^ 2 * Z ^ 2 := by
        have := pow_le_pow_left₀ (sq_nonneg X) h1 2
        nlinarith [this]
      have h5 : Y ^ 2 * Z ^ 2 ≤ Y ^ 2 * (X * W) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      have h6 : X * X ^ 3 ≤ X * (Y ^ 2 * W) := by nlinarith [h4, h5]
      exact le_of_mul_le_mul_left h6 h0
  have hl : X * Real.sqrt X = Real.sqrt (X ^ 3) := by
    rw [show X ^ 3 = X ^ 2 * X by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hX0]
  have hr : Y * Real.sqrt W = Real.sqrt (Y ^ 2 * W) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hY0]
  rw [hl, hr]; exact Real.sqrt_le_sqrt h3

