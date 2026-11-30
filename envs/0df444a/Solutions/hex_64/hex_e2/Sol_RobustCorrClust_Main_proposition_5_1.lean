-- Prove2me | solution 1 for RobustCorrClust.Main.proposition_5_1
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-28T16:54:32.880332+00:00
-- url     : https://prove2.me/submissions/c9454602-8998-4261-98f4-40ef935cf312

import Mathlib
import Definitions.hex_c7.hex_57.Def_RobustCorrClust_Main_Sparsifier

open RobustCorrClust RobustCorrClust.Main

namespace P2MHole01_68b93e60
open Finset Matrix

theorem diagFrob {n : ℕ} (C X : Matrix (Fin n) (Fin n) ℝ) (u : Fin n) :
    ∑ v, (if u = v then ∑ w, C u w else 0) * X u v = (∑ w, C u w) * X u u := by
  have hsummand : ∀ v, (if u = v then ∑ w, C u w else 0) * X u v =
      (if u = v then (∑ w, C u w) * X u u else 0) := by
    intro v
    by_cases hu : u = v
    · simp [hu]
    · simp [hu]
  rw [Finset.sum_congr rfl (fun v _ => hsummand v)]
  exact Fintype.sum_ite_eq u (fun v => (∑ w, C u w) * X u u)

theorem solution {n : ℕ} (C X : Matrix (Fin n) (Fin n) ℝ) :
  frobInner (lap C) X = ∑ u : Fin n, (∑ v : Fin n, C u v) * X u u - frobInner C X := by
  have hL : frobInner (lap C) X =
      ∑ u, ∑ v, ((if u = v then ∑ w, C u w else 0) - C u v) * X u v := by
    simp [frobInner, lap, Matrix.diagonal_apply]
  have hSplit : (∑ u, ∑ v, ((if u = v then ∑ w, C u w else 0) - C u v) * X u v : ℝ) =
      ∑ u, (∑ v, (if u = v then ∑ w, C u w else 0) * X u v) -
          ∑ u, (∑ v, C u v * X u v) := by
    rw [Finset.sum_congr rfl (fun u _ =>
          Finset.sum_congr rfl (fun v _ => by rw [sub_mul]))]
    rw [Finset.sum_congr rfl (fun u _ => by rw [Finset.sum_sub_distrib])]
    rw [Finset.sum_sub_distrib]
  have hC : (∑ u, ∑ v, C u v * X u v : ℝ) = frobInner C X := by
    rw [frobInner]
  have hFirst : ∑ u, (∑ v, (if u = v then ∑ w, C u w else 0) * X u v) =
      ∑ u, (∑ v, C u v) * X u u := by
    congr 1; funext u; exact diagFrob C X u
  calc
    frobInner (lap C) X = ∑ u, ∑ v, ((if u = v then ∑ w, C u w else 0) - C u v) * X u v := hL
    _ = ∑ u, (∑ v, (if u = v then ∑ w, C u w else 0) * X u v) -
        ∑ u, (∑ v, C u v * X u v) := hSplit
    _ = ∑ u, (∑ v, C u v) * X u u - ∑ u, (∑ v, C u v * X u v) := by rw [hFirst]
    _ = ∑ u, (∑ v, C u v) * X u u - frobInner C X := by rw [hC]
end P2MHole01_68b93e60

/-- Step 1: expand the Laplacian inner product: the diagonal part picks out `X u u`, the off-diagonal
part is the Frobenius inner product. -/
-- riskiest
lemma frobInner_lap_sum {n : ℕ} (C X : Matrix (Fin n) (Fin n) ℝ) :
    frobInner (lap C) X = ∑ u, (∑ v, C u v) * X u u - frobInner C X := by
  (first | exact P2MHole01_68b93e60.solution C X | (apply P2MHole01_68b93e60.solution <;> assumption))

/-- Step 2: with unit diagonal, the diagonal sum collapses to the full weight sum. -/
lemma diagSum_to_totalSum {n : ℕ} (C X : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ u, X u u = 1) :
    ∑ u, (∑ v, C u v) * X u u = ∑ u, ∑ v, C u v := by
  apply Finset.sum_congr rfl
  intro u _
  rw [hdiag u, mul_one]

/-- Step 3: the full weight sum is twice the total weight. -/
lemma double_totalWeight {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    ∑ u : Fin n, ∑ v : Fin n, C u v = 2 * totalWeight C := by
  simp [totalWeight]

namespace P2MHole02_c16e01e9
theorem solution {n : ℕ} (X C : Matrix (Fin n) (Fin n) ℝ) :
  frobSq (X - C) = frobSq X - (2 : ℝ) * frobInner C X + frobSq C := by
  simp only [frobSq, frobInner, Matrix.sub_apply]
  have h1 : ∑ u : Fin n, ∑ v : Fin n, (X u v - C u v) * (X u v - C u v) =
      ∑ u : Fin n, ∑ v : Fin n, (X u v * X u v - 2 * C u v * X u v + C u v * C u v) := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring
  rw [h1]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hinner (u : Fin n) : ∑ v : Fin n, 2 * C u v * X u v = 2 * ∑ v : Fin n, C u v * X u v := by
    rw [Finset.sum_congr rfl (fun v _ => by rw [mul_assoc])]
    rw [← Finset.mul_sum]
  have hm : ∑ u : Fin n, ∑ v : Fin n, 2 * C u v * X u v =
      (2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, C u v * X u v := by
    rw [Finset.sum_congr rfl (fun u _ => hinner u)]
    rw [← Finset.mul_sum]
  rw [hm]
end P2MHole02_c16e01e9

/-- Step 4: Frobenius polarization: the squared distance expands as
`‖X − C‖² = ‖X‖² − 2⟨X, C⟩ + ‖C‖²`. -/
lemma frobSq_sub_dist {n : ℕ} (X C : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (X - C) = frobSq X - 2 * frobInner C X + frobSq C := by
  (first | exact P2MHole02_c16e01e9.solution X C | (apply P2MHole02_c16e01e9.solution <;> assumption))

/-- Proposition 5.1 (p. 23): with `C` the weighted adjacency matrix of `H̃`, for every symmetric `X`
with unit diagonal (in particular every `X ∈ Eₙ`),
`Ψ_H̃(X) = ½‖X − C‖²_F + 2W_H̃ − ½‖C‖²_F − n/2 − |E⁺|`. -/
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (C X : Matrix (Fin n) (Fin n) ℝ)
    (hC : IsWeightedGraph C) (hX : X.IsSymm) (hdiag : ∀ u, X u u = 1) :
    PsiTilde G C X = frobSq (X - C) / 2 + 2 * totalWeight C - frobSq C / 2 - (n : ℝ) / 2 -
      (numPos G : ℝ) := by
  rw [PsiTilde, frobInner_lap_sum C X, diagSum_to_totalSum C X hdiag, double_totalWeight C,
      frobSq_sub_dist X C]
  ring
