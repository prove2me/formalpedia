-- Prove2me | solution 1 for CtxSearchTSR.eq_31
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-29T05:04:52.088132+00:00
-- url     : https://prove2.me/submissions/46820ef8-10cd-4240-a980-d5b1dd599535

import Mathlib
import Definitions.hex_9f.hex_92.Def_CtxSearchTSR_Algorithm2
import Definitions.hex_1c.hex_66.Def_CtxSearchTSR_Potentials

open Matrix

open CtxSearchTSR

namespace P2MHole01_369ef7d2
/-- Cauchy–Schwarz in squared form, via Lagrange's identity:
    `(x·x)(u·u) − (x·u)² = (1/2)·∑ᵢ∑ⱼ (xᵢuⱼ − xⱼuᵢ)² ≥ 0`. -/
theorem dotProd_cs_sq {d : ℕ} (x u : Fin d → ℝ) :
    (x ⬝ᵥ u) ^ 2 ≤ (x ⬝ᵥ x) * (u ⬝ᵥ u) := by
  change (∑ i : Fin d, x i * u i) ^ 2 ≤ (∑ i : Fin d, x i * x i) * (∑ i : Fin d, u i * u i)
  have hT1 : ∑ i : Fin d, ∑ j : Fin d, (x i * u j) ^ 2 =
      (∑ i : Fin d, x i * x i) * (∑ i : Fin d, u i * u i) := by
    calc
      _ = ∑ i : Fin d, ∑ j : Fin d, (x i * x i) * (u j * u j) := by
          apply Finset.sum_congr rfl
          intros i _
          apply Finset.sum_congr rfl
          intros j _
          ring
      _ = (∑ i : Fin d, x i * x i) * (∑ i : Fin d, u i * u i) := by
          exact (Fintype.sum_mul_sum (fun i : Fin d => x i * x i) (fun i : Fin d => u i * u i)).symm
  have hT2 : ∑ i : Fin d, ∑ j : Fin d, (x j * u i) ^ 2 =
      (∑ i : Fin d, u i * u i) * (∑ i : Fin d, x i * x i) := by
    calc
      _ = ∑ i : Fin d, ∑ j : Fin d, (u i * u i) * (x j * x j) := by
          apply Finset.sum_congr rfl
          intros i _
          apply Finset.sum_congr rfl
          intros j _
          ring
      _ = (∑ i : Fin d, u i * u i) * (∑ i : Fin d, x i * x i) := by
          exact (Fintype.sum_mul_sum (fun i : Fin d => u i * u i) (fun i : Fin d => x i * x i)).symm
  have hT3 : ∑ i : Fin d, ∑ j : Fin d, (x i * u j) * (x j * u i) =
      (∑ i : Fin d, x i * u i) * (∑ i : Fin d, x i * u i) := by
    calc
      _ = ∑ i : Fin d, ∑ j : Fin d, (x i * u i) * (x j * u j) := by
          apply Finset.sum_congr rfl
          intros i _
          apply Finset.sum_congr rfl
          intros j _
          ring
      _ = (∑ i : Fin d, x i * u i) * (∑ i : Fin d, x i * u i) := by
          exact (Fintype.sum_mul_sum (fun i : Fin d => x i * u i) (fun i : Fin d => x i * u i)).symm
  have hA : 2 * ((∑ i : Fin d, x i * x i) * (∑ i : Fin d, u i * u i) -
          (∑ i : Fin d, x i * u i) ^ 2) =
      ∑ i : Fin d, ∑ j : Fin d, (x i * u j - x j * u i) ^ 2 := by
    calc
      _ = (∑ i : Fin d, x i * x i) * (∑ i : Fin d, u i * u i) +
          (∑ i : Fin d, u i * u i) * (∑ i : Fin d, x i * x i) -
          2 * ((∑ i : Fin d, x i * u i) * (∑ i : Fin d, x i * u i)) := by
          ring
      _ = (∑ i : Fin d, ∑ j : Fin d, (x i * u j) ^ 2) +
          (∑ i : Fin d, ∑ j : Fin d, (x j * u i) ^ 2) -
          2 * (∑ i : Fin d, ∑ j : Fin d, (x i * u j) * (x j * u i)) := by
          rw [← hT1, ← hT2, ← hT3]
      _ = ∑ i : Fin d, ∑ j : Fin d, (x i * u j - x j * u i) ^ 2 := by
          have hexpand : ∑ i : Fin d, ∑ j : Fin d, (x i * u j - x j * u i) ^ 2 =
              (∑ i : Fin d, ∑ j : Fin d, (x i * u j) ^ 2) +
              (∑ i : Fin d, ∑ j : Fin d, (x j * u i) ^ 2) -
              2 * (∑ i : Fin d, ∑ j : Fin d, (x i * u j) * (x j * u i)) := by
            calc
              _ = ∑ i : Fin d, ∑ j : Fin d,
                    ((x i * u j) ^ 2 + (x j * u i) ^ 2 - 2 * ((x i * u j) * (x j * u i))) := by
                  apply Finset.sum_congr rfl
                  intros i _
                  apply Finset.sum_congr rfl
                  intros j _
                  ring
              _ = (∑ i : Fin d, ∑ j : Fin d, (x i * u j) ^ 2) +
                  (∑ i : Fin d, ∑ j : Fin d, (x j * u i) ^ 2) -
                  (∑ i : Fin d, ∑ j : Fin d, 2 * ((x i * u j) * (x j * u i))) := by
                  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
              _ = (∑ i : Fin d, ∑ j : Fin d, (x i * u j) ^ 2) +
                  (∑ i : Fin d, ∑ j : Fin d, (x j * u i) ^ 2) -
                  2 * (∑ i : Fin d, ∑ j : Fin d, (x i * u j) * (x j * u i)) := by
                  simp only [← Finset.mul_sum]
          rw [hexpand]
  have hB : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (x i * u j - x j * u i) ^ 2 := by
    positivity
  linarith

theorem solution {d : ℕ} (x u : Fin d → ℝ) : x ⬝ᵥ u ≤ eucNorm x * eucNorm u := by
  have hx : 0 ≤ x ⬝ᵥ x := by
    change 0 ≤ ∑ i : Fin d, x i * x i
    apply Finset.sum_nonneg
    intros i _
    rw [← pow_two]
    nlinarith
  have hu : 0 ≤ u ⬝ᵥ u := by
    change 0 ≤ ∑ i : Fin d, u i * u i
    apply Finset.sum_nonneg
    intros i _
    rw [← pow_two]
    nlinarith
  calc
    x ⬝ᵥ u ≤ |x ⬝ᵥ u| := le_abs_self (x ⬝ᵥ u)
    _ ≤ Real.sqrt ((x ⬝ᵥ u) ^ 2) := Real.abs_le_sqrt (le_rfl)
    _ ≤ Real.sqrt ((x ⬝ᵥ x) * (u ⬝ᵥ u)) := Real.sqrt_le_sqrt (dotProd_cs_sq x u)
    _ = Real.sqrt (x ⬝ᵥ x) * Real.sqrt (u ⬝ᵥ u) := Real.sqrt_mul hx (u ⬝ᵥ u)
    _ = eucNorm x * eucNorm u := rfl
end P2MHole01_369ef7d2

/-- Cauchy–Schwarz for the dot product ‖x‖₂‖u‖₂ ≥ xᵀu, over `eucNorm` (§1.4, p.7), for plain
vectors (no `R`): the only real step of (31); the instance is `u = dirU R x`. -/
-- riskiest
lemma dot_le_eucnorm {d : ℕ} (x u : Fin d → ℝ) :
    x ⬝ᵥ u ≤ eucNorm x * eucNorm u := by
  (first | exact P2MHole01_369ef7d2.solution x u | (apply P2MHole01_369ef7d2.solution <;> assumption))

/-- **Inequality (31).** Cosson et al., *Contextual Search and Bilateral Trade with a Trace-Square-Root Potential*, STOC 2027
submission (manuscript sha256 70eeb0d1…), App. C.3, proof of Lemma 2.5, p.22.

"Since R ≻ 0 and ‖x‖₂ ≤ 1, we have 0 < a = xᵀu ≤ ‖x‖₂‖u‖₂ ≤ r." (31)

**Formalization Note.** u = R x (`dirU`), a = xᵀu (`quadA`, definitionally xᵀR x), r = ‖u‖₂
(`radius`), all Euclidean. x ≠ 0 is the case the proof is in ("For x_t = 0 … Otherwise", p.21). -/
theorem solution {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ) (hR : R.PosDef) (x : Fin d → ℝ)
    (hx : x ≠ 0) (hx1 : eucNorm x ≤ 1) :
    0 < quadA R x ∧ quadA R x ≤ eucNorm x * eucNorm (dirU R x) ∧
      eucNorm x * eucNorm (dirU R x) ≤ radius R x := by
  refine ⟨?_, ?_, ?_⟩
  · -- 0 < xᵀR x: R ≻ 0 is positive on every non-zero quadratic form
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hR).2 hx
  · -- a = xᵀu = x ⬝ᵥ (dirU R x) definitionally, then Cauchy–Schwarz
    exact dot_le_eucnorm x (dirU R x)
  · -- ‖x‖₂ ≤ 1 and ‖u‖₂ = eucNorm (dirU R x) ≥ 0, r = ‖u‖₂
    simpa [radius, eucNorm] using mul_le_mul_of_nonneg_right hx1 (Real.sqrt_nonneg _)
