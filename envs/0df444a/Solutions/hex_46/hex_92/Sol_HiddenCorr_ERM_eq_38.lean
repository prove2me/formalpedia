-- Prove2me | solution 1 for HiddenCorr.ERM.eq_38
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:30:07.756005+00:00
-- url     : https://prove2.me/submissions/35c1f7de-b9a0-4a51-8a82-8bbce2908dfb

import Mathlib
import Definitions.hex_53.hex_96.Def_IncrementalER_energy
import Definitions.hex_1a.hex_1b.Def_HiddenCorr_ERM_CandidateGraph
import Definitions.hex_4c.hex_81.Def_HiddenCorr_ERM_Complexity
import Definitions.hex_f8.hex_0c.Def_HiddenCorr_ERM_PseudoLabel

open Matrix HiddenCorr.ERM

section

universe u

theorem hc38_avg {n : ℕ} (Y : Fin n → ℝ) (i : Fin n) :
    (avgMat n *ᵥ Y) i = sampleMean Y := by
  simp [avgMat, sampleMean, mulVec, dotProduct, Finset.mul_sum]

theorem hc38_center {n : ℕ} (Y : Fin n → ℝ) (j : Fin n) :
    (centerMat n *ᵥ Y) j = Y j - sampleMean Y := by
  simp [centerMat, sub_mulVec, hc38_avg]

theorem hc38_center_vec {n : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    (a ᵥ* centerMat n) j = a j - sampleMean a := by
  rw [centerMat, vecMul_sub, vecMul_one]
  simp [avgMat, sampleMean, vecMul, dotProduct, ← Finset.sum_mul, mul_comm]

theorem hc38_cov {n : ℕ} (E : Finset (Fin n × Fin n)) (w : E → ℝ) (a Y : Fin n → ℝ) :
    (fun j => a j - sampleMean a) ⬝ᵥ
        (weightMatrix E w *ᵥ fun j => Y j - sampleMean Y) = covEst E w a Y := by
  classical
  simp only [dotProduct, mulVec, weightMatrix, of_apply, covEst, Finset.mul_sum]
  rw [← Finset.sum_product' (s := Finset.univ) (t := Finset.univ)
    (f := fun i j => (a i - sampleMean a) *
      ((if h : (i, j) ∈ E then w ⟨(i, j), h⟩ else 0) * (Y j - sampleMean Y)))]
  rw [Finset.univ_product_univ]
  set F : Fin n × Fin n → ℝ := fun x => (a x.1 - sampleMean a) *
      ((if h : (x.1, x.2) ∈ E then w ⟨(x.1, x.2), h⟩ else 0) * (Y x.2 - sampleMean Y)) with hF
  calc ∑ x, F x = ∑ x ∈ E, F x :=
        (Finset.sum_subset (Finset.subset_univ E) (fun x _ hx => by simp [hF, hx])).symm
    _ = ∑ e : E, F e := (Finset.sum_coe_sort E F).symm
    _ = _ := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [hF, Prod.mk.eta, dif_pos e.2]
        ring

theorem hc38_main {n : ℕ} (E : Finset (Fin n × Fin n)) (w : E → ℝ) (a Y : Fin n → ℝ) :
    (1 / (n : ℝ)) * ∑ i, a i *
        ((avgMat n + (n : ℝ) • (centerMat n * weightMatrix E w * centerMat n)) *ᵥ Y) i =
      sampleMean a * sampleMean Y + covEst E w a Y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sampleMean, covEst]
  have h1 : ∑ i, a i *
        ((avgMat n + (n : ℝ) • (centerMat n * weightMatrix E w * centerMat n)) *ᵥ Y) i =
      a ⬝ᵥ (avgMat n *ᵥ Y) + (n : ℝ) * ((a ᵥ* centerMat n) ⬝ᵥ
        (weightMatrix E w *ᵥ (centerMat n *ᵥ Y))) := by
    rw [← dotProduct.eq_1 a, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a (centerMat n), smul_eq_mul]
  have hJ : avgMat n *ᵥ Y = fun _ => sampleMean Y := funext (hc38_avg Y)
  have hCY : centerMat n *ᵥ Y = fun j => Y j - sampleMean Y := funext (hc38_center Y)
  have hCa : a ᵥ* centerMat n = fun j => a j - sampleMean a := funext (hc38_center_vec a)
  rw [h1, hJ, hCY, hCa, hc38_cov]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [dotProduct, sampleMean, ← Finset.sum_mul]
  field_simp

theorem solution {𝒳 : Type u} (n : ℕ) (E : Finset (Fin n × Fin n)) :
    (∀ a Y : Fin n → ℝ,
        (1 / (n : ℝ)) * ∑ i, a i * pseudoLabels E Y i =
          sampleMean a * sampleMean Y + covEst E (wStar E) a Y) ∧
      ∀ (f₁ f₂ : ℝ → ℝ) (h : 𝒳 → ℝ) (X : Fin n → 𝒳) (Y : Fin n → ℝ),
        pseudoRisk E f₁ f₂ h X Y =
          sampleMean (fun i => f₁ (h (X i))) + sampleMean (fun i => f₂ (h (X i))) * sampleMean Y +
            covEst E (wStar E) (fun i => f₂ (h (X i))) Y := by
  have key : ∀ a Y : Fin n → ℝ,
      (1 / (n : ℝ)) * ∑ i, a i * pseudoLabels E Y i =
        sampleMean a * sampleMean Y + covEst E (wStar E) a Y :=
    fun a Y => hc38_main E (wStar E) a Y
  refine ⟨key, fun f₁ f₂ h X Y => ?_⟩
  have := key (fun i => f₂ (h (X i))) Y
  rw [add_assoc, ← this]
  simp only [pseudoRisk, sampleMean, Finset.sum_add_distrib, mul_add]
  simp [mul_comm]

end
