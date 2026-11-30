-- Prove2me | solution 1 for DSReg.dependency_bridge
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:04:43.113756+00:00
-- url     : https://prove2.me/submissions/295275d9-4eee-40b9-a73d-8f8fb48dee49

import Mathlib
import Definitions.hex_c7.hex_ab.Def_DSReg_Basic

open MeasureTheory

namespace DSReg

theorem _root_.solution {d p : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (g : (Fin d → ℝ) → Fin p → ℝ) (hdiff : ∀ᵐ z ∂μ, DifferentiableAt ℝ g z)
    (hmeas : ∀ r i, Measurable fun z => depJac g z r i)
    (h : (Fin d → ℝ) → Fin d → ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hh : ∀ᵐ z ∂μ, h z = Q.mulVec z)
    (R : Matrix (Fin d) (Fin d) ℝ) (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    ∀ᵐ z ∂μ, candJac g Q R z = depJac g z * Q.transpose * R.transpose := by
  classical
  let M := Q.transpose * R.transpose
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := (Matrix.toLin' M).toContinuousLinearMap
  have qinv : Q.transpose * Q = 1 := by simpa [Matrix.star_eq_conjTranspose] using hQ.1
  have rinv : R.transpose * R = 1 := by simpa [Matrix.star_eq_conjTranspose] using hR.1
  have canc : M * (R * Q) = 1 := by
    change Q.transpose * R.transpose * (R * Q) = 1
    calc
      _ = Q.transpose * (R.transpose * R) * Q := by noncomm_ring
      _ = _ := by simp [rinv, qinv]
  filter_upwards [hdiff] with z hz
  let x := (R * Q).mulVec z
  have lx : L x = z := by
    change M.mulVec ((R * Q).mulVec z) = z
    rw [Matrix.mulVec_mulVec, canc, Matrix.one_mulVec]
  rw [← lx] at hz
  have hchain := hz.hasFDerivAt.comp x L.hasFDerivAt
  rw [lx] at hchain
  rw [Matrix.mul_assoc]
  ext r i
  change (fderiv ℝ (g ∘ L) x (Pi.single i 1)) r = ((depJac g z) * M) r i
  rw [hchain.fderiv, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  have exp : L (Pi.single i 1) = ∑ j, (M j i) • (Pi.single j (1 : ℝ) : Fin d → ℝ) := by
    change M.mulVec (Pi.single i 1) = _
    ext k
    simp [Matrix.mulVec_single_one, Finset.sum_apply, Pi.single_apply]
  rw [exp, map_sum]
  simp [depJac, Finset.sum_apply, mul_comm]

end DSReg
