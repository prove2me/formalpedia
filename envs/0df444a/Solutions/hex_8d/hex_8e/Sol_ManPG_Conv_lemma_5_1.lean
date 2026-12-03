-- Prove2me | solution 1 for ManPG.Conv.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:21:26.250428+00:00
-- url     : https://prove2.me/submissions/15b9ba7e-1377-4d2d-a1ad-246772816e25

import Mathlib
import Definitions.hex_75.hex_7d.Def_ProjLikeRetr_Stiefel_stiefel
import Definitions.hex_68.hex_1d.Def_ManPG_Conv_Basic
import Definitions.hex_08.hex_7a.Def_ManPG_Conv_Setting

open scoped Matrix
open Filter Topology ProjLikeRetr.Stiefel

open ManPG.Conv

private lemma frob_self_nonneg {n r : ℕ} (V : Mat n r) :
    0 ≤ frobInner V V := by
  simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

private lemma frob_norm_sq {n r : ℕ} (V : Mat n r) :
    frobNorm V ^ 2 = frobInner V V := by
  exact Real.sq_sqrt (frob_self_nonneg V)

private lemma frob_inner_smul_right {n r : ℕ} (A V : Mat n r) (a : ℝ) :
    frobInner A (a • V) = a * frobInner A V := by
  simp only [frobInner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma frob_norm_smul_sq {n r : ℕ} (V : Mat n r) (a : ℝ) :
    frobNorm (a • V) ^ 2 = a ^ 2 * frobNorm V ^ 2 := by
  rw [frob_norm_sq, frob_norm_sq]
  simp only [frobInner, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  ring

private lemma tangent_smul {n r : ℕ} (X V : Mat n r) (hV : V ∈ tangent X) (a : ℝ) :
    a • V ∈ tangent X := by
  change Vᵀ * X + Xᵀ * V = 0 at hV
  change (a • V)ᵀ * X + Xᵀ * (a • V) = 0
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hV, smul_zero]

/-- The endpoint optimality of a quadratic upper bound gives its left derivative sign.
This algebraic proof avoids assuming differentiability of the convex nonsmooth term. -/
private lemma quadratic_endpoint_bound (l q h0 h1 : ℝ) (hq : 0 ≤ q)
    (hmin : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      l + q + h1 ≤ a * l + a ^ 2 * q + (1 - a) * h0 + a * h1) :
    l + h1 - h0 + 2 * q ≤ 0 := by
  by_contra hnot
  have hb : 0 < l + h1 - h0 + 2 * q := lt_of_not_ge hnot
  let b := l + h1 - h0 + 2 * q
  have hbpos : 0 < b := hb
  have hden : 0 < q + b := add_pos_of_nonneg_of_pos hq hbpos
  let a := q / (q + b)
  have ha0 : 0 ≤ a := div_nonneg hq hden.le
  have ha1 : a < 1 := (div_lt_one hden).2 (by linarith)
  have heq : a * (q + b) = q := div_mul_cancel₀ q hden.ne'
  have hm := hmin a ha0 ha1.le
  have hmul := congrArg (fun z : ℝ => (1 - a) * z) heq
  have hpos : 0 < b * (1 - a) ^ 2 := mul_pos hbpos (sq_pos_of_pos (by linarith))
  dsimp [b] at heq hmul hpos
  nlinarith only [hm, hmul, hpos]

theorem solution {n r : ℕ} (f : Mat n r → ℝ) (gradf : Mat n r → Mat n r) (h : Mat n r → ℝ)
    (L Lh : ℝ) (hA : StandingAssumptions f gradf h L Lh)
    (t : ℝ) (ht : 0 < t) (X V : Mat n r) (hX : X ∈ stiefel n r)
    (hV : IsSubSol gradf h X t V) (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    subObj gradf h X t (α • V) - subObj gradf h X t 0 ≤
      (α - 2) * α / (2 * t) * frobNorm V ^ 2 := by
  have hquad (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
      subObj gradf h X t (a • V) ≤
        a * frobInner (gradf X) V + a ^ 2 * (frobNorm V ^ 2 / (2 * t)) +
          (1 - a) * h X + a * h (X + V) := by
    have hcomb : (1 - a) • X + a • (X + V) = X + a • V := by
      rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
    have hc := hA.h_convex.2 (Set.mem_univ X) (Set.mem_univ (X + V))
      (sub_nonneg.mpr ha1) ha0 (by ring : (1 - a) + a = 1)
    rw [hcomb] at hc
    simp only [smul_eq_mul] at hc
    calc
      subObj gradf h X t (a • V) =
          a * frobInner (gradf X) V + a ^ 2 * (frobNorm V ^ 2 / (2 * t)) +
            h (X + a • V) := by
        rw [subObj, frob_inner_smul_right, frob_norm_smul_sq]
        ring
      _ ≤ a * frobInner (gradf X) V + a ^ 2 * (frobNorm V ^ 2 / (2 * t)) +
          ((1 - a) * h X + a * h (X + V)) := add_le_add le_rfl hc
      _ = _ := by ring
  have hq : 0 ≤ frobNorm V ^ 2 / (2 * t) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hbound : frobInner (gradf X) V + h (X + V) - h X +
      2 * (frobNorm V ^ 2 / (2 * t)) ≤ 0 := by
    apply quadratic_endpoint_bound _ _ _ _ hq
    intro a ha0 ha1
    exact (hV.2 (a • V) (tangent_smul X V hV.1 a)).trans (hquad a ha0 ha1)
  have hscaled := mul_nonpos_of_nonneg_of_nonpos hα.1 hbound
  have hzero : subObj gradf h X t 0 = h X := by
    simp [subObj, frobInner, frobNorm]
  rw [hzero]
  have ha := hquad α hα.1 hα.2
  calc
    subObj gradf h X t (α • V) - h X ≤
        α * frobInner (gradf X) V + α ^ 2 * (frobNorm V ^ 2 / (2 * t)) +
          (1 - α) * h X + α * h (X + V) - h X := sub_le_sub_right ha _
    _ ≤ (α ^ 2 - 2 * α) * (frobNorm V ^ 2 / (2 * t)) := by nlinarith
    _ = (α - 2) * α / (2 * t) * frobNorm V ^ 2 := by ring


