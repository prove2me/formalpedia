-- Prove2me | solution 1 for GeneralRelativity.adaptedRiemann_0_spatial_spatial_spatial
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-05T20:27:15.143011+00:00
-- url     : https://prove2.me/submissions/9b4a2ebc-e3ae-4779-914d-6700995ff4f5

/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

import Mathlib
import Definitions.hex_72.hex_bb.Def_AdaptedSlicing

@[expose] public section

namespace GeneralRelativity

lemma adaptedMetric_inverse (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1)
    (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hinv_inv : IsSpatialInverse h hinv) (y : Fin 4 → ℝ) (μ ρ : Fin 4) :
    ∑ ν, ginv y μ ν * adaptedMetric h y ν ρ = if μ = ρ then 1 else 0 := by
  revert ρ
  refine Fin.cases ?_ ?_ μ
  · intro ρ
    refine Fin.cases ?_ ?_ ρ
    · simp [adaptedMetric, adaptedMetricAt, h00 y, Fin.sum_univ_succ]
    · intro j
      have hne : ¬ (0 : Fin 4) = Fin.succ j := fun h => Fin.succ_ne_zero j h.symm
      simp [adaptedMetric, adaptedMetricAt, h00 y, h0 y, Fin.sum_univ_succ, hne]
  · intro i ρ
    refine Fin.cases ?_ ?_ ρ
    · simp [adaptedMetric, adaptedMetricAt, hcol y, Fin.sum_univ_succ, Fin.succ_ne_zero]
    · intro j
      simp [adaptedMetric, adaptedMetricAt, hcol y, hblk y, Fin.sum_univ_succ,
        Fin.succ_inj, hinv_inv y i j]

lemma withCoord_self (x : Fin 4 → ℝ) (i : Fin 4) : withCoord x i (x i) = x := by
  funext k
  by_cases hk : k = i <;> simp [withCoord, hk]

lemma chartDeriv_const (i : Fin 4) (c : ℝ) (x : Fin 4 → ℝ) :
    chartDeriv i (fun _ => c) x = 0 := by
  simp only [chartDeriv, deriv_const]

lemma adaptedChristoffel_0_0_0 (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    adaptedChristoffel (adaptedMetric h) ginv x 0 0 0
      = 0 := by
  simp [adaptedChristoffel, chartDeriv, adaptedMetric, adaptedMetricAt]

lemma adaptedChristoffel_0_0_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (x : Fin 4 → ℝ) (i : Fin 3) :
    adaptedChristoffel (adaptedMetric h) ginv x
        0 0 (Fin.succ i) = 0 := by
  simp [adaptedChristoffel, chartDeriv, adaptedMetric, adaptedMetricAt,
    Fin.sum_univ_four, h0, deriv_const]

lemma adaptedChristoffel_0_spatial_0 (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (i : Fin 3) :
    adaptedChristoffel (adaptedMetric h) ginv x
        (Fin.succ i) 0 0 = 0 := by
  simp [adaptedChristoffel, chartDeriv, adaptedMetric, adaptedMetricAt]

lemma adaptedChristoffel_0_spatial_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1)
    (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (x : Fin 4 → ℝ) (i j : Fin 3) :
    adaptedChristoffel (adaptedMetric h) ginv x
        0 (Fin.succ i) (Fin.succ j)
      = (1 / 2) * chartDeriv 0 (fun v => h v i j) x := by
  simp only [adaptedChristoffel, chartDeriv, adaptedMetric, adaptedMetricAt,
    Fin.sum_univ_four, Fin.cases_zero, Fin.cases_succ]
  have h1 : ginv x 0 1 = 0 := h0 x 1 (by decide)
  have h2 : ginv x 0 2 = 0 := h0 x 2 (by decide)
  have h3 : ginv x 0 3 = 0 := h0 x 3 (by decide)
  rw [h00 x, h1, h2, h3]
  simp [deriv_const]

/-!

## C. The extrinsic curvature of the slice

-/

lemma extrinsicCurvature_eq (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1)
    (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (x : Fin 4 → ℝ) (i j : Fin 3) :
    extrinsicCurvature h ginv x i j
      = -(1 / 2) * chartDeriv 0 (fun v => h v i j) x := by
  rw [extrinsicCurvature, adaptedChristoffel_0_spatial_spatial h ginv h00 h0]
  ring
/-!

## D. The intrinsic connection of the slice

-/

lemma adaptedChristoffel_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (x : Fin 4 → ℝ) (k i j : Fin 3) :
    adaptedChristoffel (adaptedMetric h) ginv x
        (Fin.succ k) (Fin.succ i) (Fin.succ j)
      = spatialChristoffel h hinv x k i j := by
  simp only [adaptedChristoffel, spatialChristoffel, adaptedMetric,
    adaptedMetricAt, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, hcol, hblk]
  simp

lemma adaptedChristoffel_spatial_0_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (x : Fin 4 → ℝ) (k j : Fin 3) :
    adaptedChristoffel (adaptedMetric h) ginv x (Fin.succ k) 0 (Fin.succ j)
      = (1 / 2) * ∑ m, hinv x k m * chartDeriv 0 (fun y => h y j m) x := by
  simp only [adaptedChristoffel, adaptedMetric, adaptedMetricAt,
    Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ, hcol, hblk]
  simp [chartDeriv, deriv_const]

/-!

### The spatial curvature of a slice

-/

lemma spatialRiemann_antisymm (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ) (x : Fin 4 → ℝ) (k l μ ν : Fin 3) :
    spatialRiemann h hinv x k l μ ν = -spatialRiemann h hinv x k l ν μ := by
  simp only [spatialRiemann]
  ring

/-!

## F. The four-dimensional curvature of the slicing

-/

lemma chartDeriv_adaptedChristoffel_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (x : Fin 4 → ℝ) (dir a b c : Fin 3) :
    chartDeriv (Fin.succ dir)
        (fun y => adaptedChristoffel (adaptedMetric h) ginv y
          (Fin.succ a) (Fin.succ b) (Fin.succ c)) x
      = chartDeriv (Fin.succ dir) (fun y => spatialChristoffel h hinv y a b c) x := by
  simp only [chartDeriv]
  congr 1
  funext s
  exact adaptedChristoffel_spatial h ginv hinv hcol hblk _ a b c

lemma chartDeriv_neg (i : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    chartDeriv i (fun y => -f y) x = -chartDeriv i f x := by
  simp only [chartDeriv]
  exact deriv.neg

lemma sum_univ_four_split {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    ∑ l, f l = f 0 + ∑ m : Fin 3, f (Fin.succ m) :=
  Fin.sum_univ_succ f

lemma extrinsicCurvature_comm (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1)
    (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (x : Fin 4 → ℝ) (i j : Fin 3) :
    extrinsicCurvature h ginv x i j = extrinsicCurvature h ginv x j i := by
  rw [extrinsicCurvature_eq h ginv h00 h0, extrinsicCurvature_eq h ginv h00 h0]
  have hderiv : chartDeriv 0 (fun v => h v i j) x = chartDeriv 0 (fun v => h v j i) x := by
    simp only [chartDeriv]
    congr 1
    funext s
    exact hsymm _ i j
  rw [hderiv]

lemma sum_mul_neg_half {ι : Type*} [Fintype ι] (w f : ι → ℝ) :
    ∑ m, w m * (-(1 / 2) * f m) = -(1 / 2) * ∑ m, w m * f m := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun m _ => by ring)

lemma adaptedChristoffel_spatial_spatial_0 (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (x : Fin 4 → ℝ) (a k : Fin 3) :
    adaptedChristoffel (adaptedMetric h) ginv x
        (Fin.succ a) (Fin.succ k) 0
      = -extrinsicCurvatureMixed h ginv hinv x a k := by
  simp only [adaptedChristoffel, adaptedMetric, adaptedMetricAt,
    chartDeriv, sum_univ_four_split, Fin.cases_zero, Fin.cases_succ, deriv_const,
    extrinsicCurvatureMixed, extrinsicCurvature_eq h ginv h00 h0, hcol, hblk,
    zero_mul, zero_add, sub_zero]
  have hs : ∀ m : Fin 3, hinv x a m * deriv (fun s => h (withCoord x 0 s) k m) (x 0)
      = hinv x a m * deriv (fun s => h (withCoord x 0 s) m k) (x 0) := by
    intro m
    congr 1
    congr 1
    funext s
    exact hsymm _ k m
  rw [Finset.sum_congr rfl (fun m _ => hs m), sum_mul_neg_half]
  ring

lemma adaptedRiemann_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (x : Fin 4 → ℝ) (a b k l : Fin 3) :
    adaptedRiemann (adaptedMetric h) ginv x
        (Fin.succ a) (Fin.succ b) (Fin.succ k) (Fin.succ l)
      = spatialRiemann h hinv x a b k l
        + extrinsicCurvatureMixed h ginv hinv x a k * extrinsicCurvature h ginv x b l
        - extrinsicCurvatureMixed h ginv hinv x a l * extrinsicCurvature h ginv x b k := by
  simp only [adaptedRiemann, spatialRiemann, chartDeriv, sum_univ_four_split,
    adaptedChristoffel_spatial h ginv hinv hcol hblk,
    adaptedChristoffel_0_spatial_spatial h ginv h00 h0,
    adaptedChristoffel_spatial_spatial_0 h ginv hinv hcol hblk h00 h0 hsymm,
    extrinsicCurvatureMixed, extrinsicCurvature_eq h ginv h00 h0, sum_mul_neg_half]
  have hs : deriv (fun s => h (withCoord x 0 s) l b) (x 0)
      = deriv (fun s => h (withCoord x 0 s) b l) (x 0) := by
    congr 1
    funext s
    exact hsymm _ l b
  have hs2 : deriv (fun s => h (withCoord x 0 s) k b) (x 0)
      = deriv (fun s => h (withCoord x 0 s) b k) (x 0) := by
    congr 1
    funext s
    exact hsymm _ k b
  rw [hs, hs2]
  ring

lemma adaptedRiemann_antisymm (g : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (k l μ ν : Fin 4) :
    adaptedRiemann g ginv x k l μ ν = -adaptedRiemann g ginv x k l ν μ := by
  simp only [adaptedRiemann]
  ring

/-!

## G. The Ricci tensor of the slicing and the evolution equations

-/

lemma spatialMetric_evolution (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1)
    (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0) (x : Fin 4 → ℝ) (i j : Fin 3) :
    chartDeriv 0 (fun y => h y i j) x = -2 * extrinsicCurvature h ginv x i j := by
  rw [extrinsicCurvature_eq h ginv h00 h0]
  ring

lemma chartDeriv_adaptedChristoffel_0_spatial_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (dir : Fin 4) (x : Fin 4 → ℝ) (i j : Fin 3) :
    chartDeriv dir
        (fun y => adaptedChristoffel (adaptedMetric h) ginv y
          0 (Fin.succ i) (Fin.succ j)) x
      = -chartDeriv dir (fun y => extrinsicCurvature h ginv y i j) x := by
  have hker : (fun y => extrinsicCurvature h ginv y i j)
      = fun y => -adaptedChristoffel (adaptedMetric h) ginv y
          0 (Fin.succ i) (Fin.succ j) := rfl
  rw [hker, chartDeriv_neg]
  ring

lemma adaptedRiemann_0_spatial_0_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (x : Fin 4 → ℝ) (i j : Fin 3) :
    adaptedRiemann (adaptedMetric h) ginv x 0 (Fin.succ i) 0 (Fin.succ j)
      = -chartDeriv 0 (fun y => extrinsicCurvature h ginv y j i) x
        - ∑ m, extrinsicCurvature h ginv x j m * extrinsicCurvatureMixed h ginv hinv x m i := by
  simp only [adaptedRiemann]
  rw [chartDeriv_adaptedChristoffel_0_spatial_spatial h ginv]
  have h2 : chartDeriv (Fin.succ j)
      (fun y => adaptedChristoffel (adaptedMetric h) ginv y
        0 0 (Fin.succ i)) x = 0 := by
    have hz : (fun y => adaptedChristoffel (adaptedMetric h) ginv y
        0 0 (Fin.succ i)) = fun _ => 0 := by
      funext y
      exact adaptedChristoffel_0_0_spatial h ginv h0 y i
    rw [hz, chartDeriv_const]
  have h3 : ∑ lam : Fin 4,
      adaptedChristoffel (adaptedMetric h) ginv x 0 0 lam
        * adaptedChristoffel (adaptedMetric h) ginv x lam
          (Fin.succ j) (Fin.succ i) = 0 := by
    rw [sum_univ_four_split]
    simp [adaptedChristoffel_0_0_0, adaptedChristoffel_0_0_spatial h ginv h0]
  rw [h2, h3]
  simp only [sub_zero]
  have h4 : ∑ lam : Fin 4,
      adaptedChristoffel (adaptedMetric h) ginv x 0 (Fin.succ j) lam
        * adaptedChristoffel (adaptedMetric h) ginv x lam 0
          (Fin.succ i)
      = ∑ m, extrinsicCurvature h ginv x j m * extrinsicCurvatureMixed h ginv hinv x m i := by
    rw [sum_univ_four_split]
    simp only [adaptedChristoffel_0_0_spatial h ginv h0, mul_zero,
      adaptedChristoffel_0_spatial_spatial h ginv h00 h0,
      adaptedChristoffel_spatial_0_spatial h ginv hinv hcol hblk,
      extrinsicCurvatureMixed, extrinsicCurvature_eq h ginv h00 h0, zero_add]
    have hsym : ∀ k : Fin 3, chartDeriv 0 (fun y => h y i k) x
        = chartDeriv 0 (fun y => h y k i) x := by
      intro k
      simp only [chartDeriv]
      congr 1
      funext s
      exact hsymm _ i k
    rw [Finset.sum_congr rfl (fun m _ => by
      rw [Finset.sum_congr rfl (fun k _ => by rw [hsym k])])]
    apply Finset.sum_congr rfl
    intro m _
    rw [sum_mul_neg_half]
    ring
  rw [h4]
  ring

lemma extrinsicCurvature_contract_swap (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (x : Fin 4 → ℝ) (i j : Fin 3) :
    ∑ m, extrinsicCurvature h ginv x j m * extrinsicCurvatureMixed h ginv hinv x m i
      = ∑ m, extrinsicCurvature h ginv x i m * extrinsicCurvatureMixed h ginv hinv x m j := by
  have hK : ∀ a b : Fin 3, extrinsicCurvature h ginv x a b = extrinsicCurvature h ginv x b a :=
    fun a b => extrinsicCurvature_comm h ginv h00 h0 hsymm x a b
  simp only [extrinsicCurvatureMixed, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro k _
  rw [hinvsymm x k m, hK i k, hK m j]
  ring

lemma adaptedRicci_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (x : Fin 4 → ℝ) (i j : Fin 3) :
    adaptedRicci (adaptedMetric h) ginv x (Fin.succ i) (Fin.succ j)
      = spatialRicci h hinv x i j
        - chartDeriv 0 (fun y => extrinsicCurvature h ginv y i j) x
        + (∑ m, extrinsicCurvatureMixed h ginv hinv x m m)
            * extrinsicCurvature h ginv x i j
        - 2 * ∑ m,
            extrinsicCurvature h ginv x i m * extrinsicCurvatureMixed h ginv hinv x m j := by
  have hdt : chartDeriv 0 (fun y => extrinsicCurvature h ginv y j i) x
      = chartDeriv 0 (fun y => extrinsicCurvature h ginv y i j) x := by
    simp only [chartDeriv]
    congr 1
    funext s
    exact extrinsicCurvature_comm h ginv h00 h0 hsymm _ j i
  simp only [adaptedRicci]
  rw [sum_univ_four_split]
  rw [adaptedRiemann_0_spatial_0_spatial h ginv hinv hcol hblk h00 h0 hsymm]
  simp only [adaptedRiemann_spatial h ginv hinv hcol hblk h00 h0 hsymm]
  rw [hdt, spatialRicci]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
  have hC : ∑ k : Fin 3,
        extrinsicCurvatureMixed h ginv hinv x k j * extrinsicCurvature h ginv x i k
      = ∑ k : Fin 3,
        extrinsicCurvature h ginv x i k * extrinsicCurvatureMixed h ginv hinv x k j := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hC, extrinsicCurvature_contract_swap h ginv hinv h00 h0 hsymm hinvsymm x i j]
  ring

lemma chartDeriv_h_comm (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (dir : Fin 4) (x : Fin 4 → ℝ) (i j : Fin 3) :
    chartDeriv dir (fun y => h y i j) x = chartDeriv dir (fun y => h y j i) x := by
  simp only [chartDeriv]
  congr 1
  funext s
  exact hsymm _ i j

lemma adaptedMetricAt_comm (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (p : Fin 4 → ℝ) (i j : Fin 4) :
    adaptedMetricAt h p i j = adaptedMetricAt h p j i := by
  revert j
  refine Fin.cases ?_ ?_ i
  · intro j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro j'
      simp [adaptedMetricAt]
  · intro i' j
    refine Fin.cases ?_ ?_ j
    · simp [adaptedMetricAt]
    · intro j'
      simp only [adaptedMetricAt, Fin.cases_succ]
      exact hsymm p i' j'

lemma adaptedChristoffel_comm (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (x : Fin 4 → ℝ) (k i j : Fin 4) :
    adaptedChristoffel (adaptedMetric h) ginv x k i j
      = adaptedChristoffel (adaptedMetric h) ginv x k j i := by
  have hsym : ∀ l : Fin 4, chartDeriv l (fun y => adaptedMetric h y i j) x
      = chartDeriv l (fun y => adaptedMetric h y j i) x := by
    intro l
    simp only [chartDeriv]
    congr 1
    funext s
    exact adaptedMetricAt_comm h hsymm _ i j
  simp only [adaptedChristoffel]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [hsym l]
  ring

lemma adaptedChristoffel_0_spatial_time (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0) (x : Fin 4 → ℝ) (i : Fin 3) :
    adaptedChristoffel (adaptedMetric h) ginv x 0 (Fin.succ i) 0 = 0 := by
  rw [adaptedChristoffel_comm h ginv hsymm]
  exact adaptedChristoffel_0_0_spatial h ginv h0 x i

lemma spatialChristoffel_comm (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (x : Fin 4 → ℝ) (k i j : Fin 3) :
    spatialChristoffel h hinv x k i j = spatialChristoffel h hinv x k j i := by
  simp only [spatialChristoffel]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [chartDeriv_h_comm h hsymm (Fin.succ m) x i j]
  ring

lemma adaptedChristoffel_0_spatial_spatial_eq (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) (i j : Fin 3) :
    adaptedChristoffel (adaptedMetric h) ginv x 0 (Fin.succ i) (Fin.succ j)
      = -extrinsicCurvature h ginv x i j := by
  simp only [extrinsicCurvature]
  ring

lemma chartDeriv_extrinsicCurvature_comm (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1)
    (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (dir : Fin 4) (x : Fin 4 → ℝ) (i j : Fin 3) :
    chartDeriv dir (fun y => extrinsicCurvature h ginv y i j) x
      = chartDeriv dir (fun y => extrinsicCurvature h ginv y j i) x := by
  simp only [chartDeriv]
  congr 1
  funext s
  exact extrinsicCurvature_comm h ginv h00 h0 hsymm _ i j

lemma extrinsicCurvature_evolution (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (x : Fin 4 → ℝ) (i j : Fin 3)
    (hvac : adaptedRicci (adaptedMetric h) ginv x
      (Fin.succ i) (Fin.succ j) = 0) :
    chartDeriv 0 (fun y => extrinsicCurvature h ginv y i j) x
      = spatialRicci h hinv x i j
        + (∑ m, extrinsicCurvatureMixed h ginv hinv x m m)
            * extrinsicCurvature h ginv x i j
        - 2 * ∑ m,
            extrinsicCurvature h ginv x i m * extrinsicCurvatureMixed h ginv hinv x m j := by
  have hdec := adaptedRicci_spatial h ginv hinv hcol hblk h00 h0 hsymm hinvsymm x i j
  rw [hvac] at hdec
  linarith

/-!

## H. The mixed and time-time components of the Ricci tensor

-/

lemma adaptedChristoffel_spatial_0_spatial_eq (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (x : Fin 4 → ℝ) (a k : Fin 3) :
    adaptedChristoffel (adaptedMetric h) ginv x (Fin.succ a) 0 (Fin.succ k)
      = -extrinsicCurvatureMixed h ginv hinv x a k := by
  rw [adaptedChristoffel_comm h ginv hsymm]
  exact adaptedChristoffel_spatial_spatial_0 h ginv hinv hcol hblk h00 h0 hsymm x a k

lemma adaptedRicci_0_0 (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (x : Fin 4 → ℝ) :
    adaptedRicci (adaptedMetric h) ginv x 0 0
      = extrinsicCurvatureTraceDeriv h ginv hinv 0 x
        - ∑ k, ∑ m, extrinsicCurvatureMixed h ginv hinv x k m
            * extrinsicCurvatureMixed h ginv hinv x m k := by
  have hz : adaptedRiemann (adaptedMetric h) ginv x 0 0 0 0 = 0 := by
    simp only [adaptedRiemann]
    ring
  simp only [adaptedRicci]
  rw [sum_univ_four_split, hz, zero_add]
  simp only [adaptedRiemann, extrinsicCurvatureTraceDeriv,
    adaptedChristoffel_0_0_0, adaptedChristoffel_0_spatial_0,
    adaptedChristoffel_0_spatial_time h ginv hsymm h0,
    adaptedChristoffel_spatial_0_spatial_eq h ginv hinv hcol hblk h00 h0 hsymm,
    adaptedChristoffel_spatial h ginv hinv hcol hblk,
    adaptedChristoffel_spatial_spatial_0 h ginv hinv hcol hblk h00 h0 hsymm,
    sum_univ_four_split, mul_zero, zero_add,
    Finset.sum_const_zero]
  simp only [chartDeriv_const, chartDeriv_neg, zero_sub, Finset.sum_sub_distrib]
  ring_nf

lemma adaptedRicci_0_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (x : Fin 4 → ℝ) (i : Fin 3) :
    adaptedRicci (adaptedMetric h) ginv x 0 (Fin.succ i)
      = extrinsicCurvatureTraceDeriv h ginv hinv (Fin.succ i) x
        - spatialDivergenceMixedK h ginv hinv x i := by
  have hz0 : adaptedRiemann (adaptedMetric h) ginv x
      0 0 0 (Fin.succ i) = 0 := by
    simp only [adaptedRiemann, adaptedChristoffel_0_0_0,
      adaptedChristoffel_0_spatial_0, adaptedChristoffel_0_0_spatial h ginv h0,
      adaptedChristoffel_0_spatial_time h ginv hsymm h0,
      adaptedChristoffel_0_spatial_spatial_eq h ginv,
      adaptedChristoffel_spatial_spatial_0 h ginv hinv hcol hblk h00 h0 hsymm,
      chartDeriv_const,
      sum_univ_four_split, zero_mul, mul_zero, zero_add, sub_zero,
      Finset.sum_const_zero]
  simp only [adaptedRicci]
  rw [sum_univ_four_split, hz0, zero_add]
  simp only [adaptedRiemann, extrinsicCurvatureTraceDeriv, spatialDivergenceMixedK,
    adaptedChristoffel_0_spatial_time h ginv hsymm h0,
    adaptedChristoffel_spatial_spatial_0 h ginv hinv hcol hblk h00 h0 hsymm,
    adaptedChristoffel_spatial h ginv hinv hcol hblk,
    chartDeriv_neg, sum_univ_four_split, mul_zero, zero_add]
  have hneg1 : ∀ m : Fin 3,
      ∑ x_1, spatialChristoffel h hinv x m m x_1 * -extrinsicCurvatureMixed h ginv hinv x x_1 i
        = -∑ x_1, spatialChristoffel h hinv x m m x_1
            * extrinsicCurvatureMixed h ginv hinv x x_1 i := by
    intro m
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hneg2 : ∀ m : Fin 3,
      ∑ x_1, spatialChristoffel h hinv x m i x_1 * -extrinsicCurvatureMixed h ginv hinv x x_1 m
        = -∑ x_1, spatialChristoffel h hinv x m i x_1
            * extrinsicCurvatureMixed h ginv hinv x x_1 m := by
    intro m
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  simp only [hneg1, hneg2]
  have hswap : ∑ m, ∑ k, spatialChristoffel h hinv x m i k
        * extrinsicCurvatureMixed h ginv hinv x k m
      = ∑ j, ∑ m, spatialChristoffel h hinv x m j i
        * extrinsicCurvatureMixed h ginv hinv x j m := by
    calc ∑ m, ∑ k, spatialChristoffel h hinv x m i k
          * extrinsicCurvatureMixed h ginv hinv x k m
        = ∑ m, ∑ k, spatialChristoffel h hinv x m k i
            * extrinsicCurvatureMixed h ginv hinv x k m := by
          refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun k _ => ?_))
          rw [spatialChristoffel_comm h hinv hsymm]
      _ = ∑ k, ∑ m, spatialChristoffel h hinv x m k i
            * extrinsicCurvatureMixed h ginv hinv x k m := Finset.sum_comm
      _ = ∑ j, ∑ m, spatialChristoffel h hinv x m j i
            * extrinsicCurvatureMixed h ginv hinv x j m := rfl
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hswap]
  ring

lemma momentum_constraint (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (x : Fin 4 → ℝ) (i : Fin 3)
    (hvac : adaptedRicci (adaptedMetric h) ginv x 0 (Fin.succ i) = 0) :
    spatialDivergenceMixedK h ginv hinv x i
      = extrinsicCurvatureTraceDeriv h ginv hinv (Fin.succ i) x := by
  have hcomp := adaptedRicci_0_spatial h ginv hinv hcol hblk h00 h0 hsymm x i
  rw [hvac] at hcomp
  linarith

lemma extrinsicCurvatureTrace_evolution (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (x : Fin 4 → ℝ)
    (hvac : adaptedRicci (adaptedMetric h) ginv x 0 0 = 0) :
    extrinsicCurvatureTraceDeriv h ginv hinv 0 x
      = ∑ k, ∑ m, extrinsicCurvatureMixed h ginv hinv x k m
          * extrinsicCurvatureMixed h ginv hinv x m k := by
  have hcomp := adaptedRicci_0_0 h ginv hinv hcol hblk h00 h0 hsymm x
  rw [hvac] at hcomp
  linarith

/-!

## I. The scalar curvature of the slicing

-/

lemma adaptedScalar_block (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1)
    (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (x : Fin 4 → ℝ) :
    adaptedScalar h ginv x
      = -adaptedRicci (adaptedMetric h) ginv x 0 0
        + ∑ i, ∑ j, hinv x i j
            * adaptedRicci (adaptedMetric h) ginv x (Fin.succ i) (Fin.succ j) := by
  have h0s : ∀ m : Fin 3, ginv x 0 (Fin.succ m) = 0 :=
    fun m => h0 x (Fin.succ m) (Fin.succ_ne_zero m)
  simp only [adaptedScalar, sum_univ_four_split, h00 x, h0s, hcol x, hblk x,
    zero_mul, add_zero, Finset.sum_const_zero]
  ring_nf

lemma sum_hinv_extrinsicCurvature (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (x : Fin 4 → ℝ) :
    ∑ i, ∑ j, hinv x i j * extrinsicCurvature h ginv x i j
      = ∑ m, extrinsicCurvatureMixed h ginv hinv x m m := by
  simp only [extrinsicCurvatureMixed]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hinvsymm x i j]

lemma sum_hinv_extrinsicCurvature_sq (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (x : Fin 4 → ℝ) :
    ∑ i, ∑ j, hinv x i j * (∑ m, extrinsicCurvature h ginv x i m
        * extrinsicCurvatureMixed h ginv hinv x m j)
      = ∑ k, ∑ m, extrinsicCurvatureMixed h ginv hinv x k m
          * extrinsicCurvatureMixed h ginv hinv x m k := by
  have hstep : ∀ j m : Fin 3,
      ∑ i, hinv x i j * extrinsicCurvature h ginv x i m
        = extrinsicCurvatureMixed h ginv hinv x j m := by
    intro j m
    simp only [extrinsicCurvatureMixed]
    apply Finset.sum_congr rfl
    intro i _
    rw [hinvsymm x i j]
  calc ∑ i, ∑ j, hinv x i j * (∑ m, extrinsicCurvature h ginv x i m
          * extrinsicCurvatureMixed h ginv hinv x m j)
      = ∑ j, ∑ m, (∑ i, hinv x i j * extrinsicCurvature h ginv x i m)
          * extrinsicCurvatureMixed h ginv hinv x m j := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs => enter [2, j]; rw [Finset.sum_comm]
        simp only [← mul_assoc, ← Finset.sum_mul]
    _ = ∑ j, ∑ m, extrinsicCurvatureMixed h ginv hinv x j m
          * extrinsicCurvatureMixed h ginv hinv x m j := by
        simp only [hstep]

lemma sum_hinv_extrinsicCurvature_sq_mul (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (x : Fin 4 → ℝ) (c : ℝ) :
    ∑ i, ∑ j, hinv x i j * (c * ∑ m, extrinsicCurvature h ginv x i m
        * extrinsicCurvatureMixed h ginv hinv x m j)
      = c * ∑ k, ∑ m, extrinsicCurvatureMixed h ginv hinv x k m
          * extrinsicCurvatureMixed h ginv hinv x m k := by
  rw [← sum_hinv_extrinsicCurvature_sq h ginv hinv hinvsymm x]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma sum_hinv_adaptedRicci_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1)
    (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (x : Fin 4 → ℝ) :
    ∑ i, ∑ j, hinv x i j
        * adaptedRicci (adaptedMetric h) ginv x (Fin.succ i) (Fin.succ j)
      = spatialScalar h hinv x
        - extrinsicCurvatureTraceDerivSpatial h ginv hinv x
        + (∑ m, extrinsicCurvatureMixed h ginv hinv x m m) ^ 2
        - 2 * ∑ k, ∑ m, extrinsicCurvatureMixed h ginv hinv x k m
            * extrinsicCurvatureMixed h ginv hinv x m k := by
  simp only [adaptedRicci_spatial h ginv hinv hcol hblk h00 h0 hsymm hinvsymm,
    spatialScalar, extrinsicCurvatureTraceDerivSpatial, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, mul_sub, mul_add, pow_two]
  have htr : ∑ i, ∑ j, hinv x i j * ((∑ m, extrinsicCurvatureMixed h ginv hinv x m m)
        * extrinsicCurvature h ginv x i j)
      = (∑ m, extrinsicCurvatureMixed h ginv hinv x m m)
        * ∑ i, ∑ j, hinv x i j * extrinsicCurvature h ginv x i j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [htr, sum_hinv_extrinsicCurvature h ginv hinv hinvsymm x,
    sum_hinv_extrinsicCurvature_sq_mul h ginv hinv hinvsymm x 2]

lemma adaptedScalar_eq (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1)
    (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (x : Fin 4 → ℝ) :
    adaptedScalar h ginv x
      = spatialScalar h hinv x
        + (∑ m, extrinsicCurvatureMixed h ginv hinv x m m) ^ 2
        - ∑ k, ∑ m, extrinsicCurvatureMixed h ginv hinv x k m
            * extrinsicCurvatureMixed h ginv hinv x m k
        - extrinsicCurvatureTraceDeriv h ginv hinv 0 x
        - extrinsicCurvatureTraceDerivSpatial h ginv hinv x := by
  rw [adaptedScalar_block h ginv hinv hcol hblk h00 h0 x,
    sum_hinv_adaptedRicci_spatial h ginv hinv hcol hblk h00 h0 hsymm hinvsymm x,
    adaptedRicci_0_0 h ginv hinv hcol hblk h00 h0 hsymm x]
  ring

lemma chartDeriv_hinv_mul (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1)
    (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hinv_inv : IsSpatialInverse h hinv) (x : Fin 4 → ℝ)
    (hdiff : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun s => h (withCoord x 0 s) i j) (x 0))
    (hinvdiff : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun s => hinv (withCoord x 0 s) i j) (x 0))
    (i j : Fin 3) :
    ∑ m, chartDeriv 0 (fun y => hinv y i m) x * h x m j
      = 2 * extrinsicCurvatureMixed h ginv hinv x i j := by
  have hconst : (fun s : ℝ => ∑ m, hinv (withCoord x 0 s) i m
        * h (withCoord x 0 s) m j) = fun _ => if i = j then 1 else 0 := by
    funext s
    exact hinv_inv (withCoord x 0 s) i j
  have hsum : deriv (fun s => ∑ m, hinv (withCoord x 0 s) i m
        * h (withCoord x 0 s) m j) (x 0)
      = ∑ m, (chartDeriv 0 (fun y => hinv y i m) x * h x m j
          + hinv x i m * chartDeriv 0 (fun y => h y m j) x) := by
    rw [deriv_fun_sum]
    · apply Finset.sum_congr rfl
      intro m _
      change deriv ((fun s => hinv (withCoord x 0 s) i m)
        * (fun s => h (withCoord x 0 s) m j)) (x 0) = _
      rw [deriv_mul (hinvdiff i m) (hdiff m j)]
      simp only [withCoord_self]
      rfl
    · intro m _
      change DifferentiableAt ℝ ((fun s => hinv (withCoord x 0 s) i m)
        * (fun s => h (withCoord x 0 s) m j)) (x 0)
      exact DifferentiableAt.mul (hinvdiff i m) (hdiff m j)
  have hzero : (∑ m, (chartDeriv 0 (fun y => hinv y i m) x * h x m j
        + hinv x i m * chartDeriv 0 (fun y => h y m j) x)) = 0 := by
    rw [← hsum, hconst]
    simp
  have hd : ∀ m : Fin 3,
      chartDeriv 0 (fun y => h y m j) x = -2 * extrinsicCurvature h ginv x m j := by
    intro m
    have heq := extrinsicCurvature_eq h ginv h00 h0 x m j
    linarith
  have hneg : (∑ m, hinv x i m * (-2 * extrinsicCurvature h ginv x m j))
      = -2 * extrinsicCurvatureMixed h ginv hinv x i j := by
    rw [extrinsicCurvatureMixed]
    rw [show (∑ m, hinv x i m * (-2 * extrinsicCurvature h ginv x m j))
        = ∑ m, -2 * (hinv x i m * extrinsicCurvature h ginv x m j) by
      apply Finset.sum_congr rfl
      intro m _
      ring]
    rw [← Finset.mul_sum]
  simp only [hd] at hzero
  rw [Finset.sum_add_distrib, hneg] at hzero
  linarith

lemma extrinsicCurvature_eq_sum_hinv (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (hinv_inv : IsSpatialInverse h hinv)
    (x : Fin 4 → ℝ) (a j : Fin 3) :
    extrinsicCurvature h ginv x a j
      = ∑ b, h x a b * extrinsicCurvatureMixed h ginv hinv x b j := by
  simp only [extrinsicCurvatureMixed]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ c : Fin 3, ∑ b, h x a b * hinv x b c = if a = c then 1 else 0 := by
    intro c
    calc ∑ b, h x a b * hinv x b c
        = ∑ b, hinv x c b * h x b a := by
          apply Finset.sum_congr rfl
          intro b _
          rw [hsymm x a b, hinvsymm x b c]
          ring
      _ = if c = a then 1 else 0 := hinv_inv x c a
      _ = if a = c then 1 else 0 := by
          by_cases hac : a = c <;> simp [hac, eq_comm]
  have hfac : ∀ c : Fin 3,
      ∑ b, h x a b * (hinv x b c * extrinsicCurvature h ginv x c j)
        = (if a = c then 1 else 0) * extrinsicCurvature h ginv x c j := by
    intro c
    rw [← hinner c, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp only [hfac]
  rw [Finset.sum_eq_single a]
  · simp
  · intro c _ hc
    simp [show a ≠ c from fun h => hc h.symm]
  · intro hmem
    exact absurd (Finset.mem_univ a) hmem

lemma traceDeriv_eq_sums (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (x : Fin 4 → ℝ)
    (hinvdiff : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun s => hinv (withCoord x 0 s) i j) (x 0))
    (hKdiff : ∀ a j : Fin 3,
      DifferentiableAt ℝ (fun s => extrinsicCurvature h ginv (withCoord x 0 s) a j) (x 0)) :
    extrinsicCurvatureTraceDeriv h ginv hinv 0 x
      = ∑ j, ∑ a, (chartDeriv 0 (fun y => hinv y j a) x
            * extrinsicCurvature h ginv x a j
          + hinv x j a * chartDeriv 0 (fun y => extrinsicCurvature h ginv y a j) x) := by
  simp only [extrinsicCurvatureTraceDeriv, chartDeriv]
  apply Finset.sum_congr rfl
  intro j _
  have hunfold : (fun s => extrinsicCurvatureMixed h ginv hinv (withCoord x 0 s) j j)
      = fun s => ∑ a, hinv (withCoord x 0 s) j a
          * extrinsicCurvature h ginv (withCoord x 0 s) a j := rfl
  rw [hunfold, deriv_fun_sum]
  · apply Finset.sum_congr rfl
    intro a _
    change deriv ((fun s => hinv (withCoord x 0 s) j a)
      * (fun s => extrinsicCurvature h ginv (withCoord x 0 s) a j)) (x 0) = _
    rw [deriv_mul (hinvdiff j a) (hKdiff a j)]
    simp only [withCoord_self]
  · intro a _
    change DifferentiableAt ℝ ((fun s => hinv (withCoord x 0 s) j a)
      * (fun s => extrinsicCurvature h ginv (withCoord x 0 s) a j)) (x 0)
    exact DifferentiableAt.mul (hinvdiff j a) (hKdiff a j)

lemma sum_chartDeriv_hinv_contract (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1)
    (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (hinv_inv : IsSpatialInverse h hinv) (x : Fin 4 → ℝ)
    (hdiff : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun s => h (withCoord x 0 s) i j) (x 0))
    (hinvdiff : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun s => hinv (withCoord x 0 s) i j) (x 0)) :
    ∑ j, ∑ a, chartDeriv 0 (fun y => hinv y j a) x
        * extrinsicCurvature h ginv x a j
      = 2 * ∑ k, ∑ m, extrinsicCurvatureMixed h ginv hinv x k m
          * extrinsicCurvatureMixed h ginv hinv x m k := by
  calc ∑ j, ∑ a, chartDeriv 0 (fun y => hinv y j a) x
          * extrinsicCurvature h ginv x a j
      = ∑ j, ∑ a, chartDeriv 0 (fun y => hinv y j a) x
          * (∑ b, h x a b * extrinsicCurvatureMixed h ginv hinv x b j) := by
        simp only [extrinsicCurvature_eq_sum_hinv h ginv hinv hsymm hinvsymm hinv_inv x]
    _ = ∑ j, ∑ b, (∑ a, chartDeriv 0 (fun y => hinv y j a) x * h x a b)
          * extrinsicCurvatureMixed h ginv hinv x b j := by
        simp only [Finset.mul_sum]
        conv_lhs => enter [2, j]; rw [Finset.sum_comm]
        simp only [← mul_assoc, ← Finset.sum_mul]
    _ = ∑ j, ∑ b, (2 * extrinsicCurvatureMixed h ginv hinv x j b)
          * extrinsicCurvatureMixed h ginv hinv x b j := by
        simp only [chartDeriv_hinv_mul h ginv hinv h00 h0 hinv_inv x hdiff hinvdiff]
    _ = 2 * ∑ k, ∑ m, extrinsicCurvatureMixed h ginv hinv x k m
          * extrinsicCurvatureMixed h ginv hinv x m k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring

lemma traceDeriv_sub_spatial (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1)
    (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (hinv_inv : IsSpatialInverse h hinv) (x : Fin 4 → ℝ)
    (hdiff : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun s => h (withCoord x 0 s) i j) (x 0))
    (hinvdiff : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun s => hinv (withCoord x 0 s) i j) (x 0))
    (hKdiff : ∀ a j : Fin 3,
      DifferentiableAt ℝ (fun s => extrinsicCurvature h ginv (withCoord x 0 s) a j) (x 0)) :
    extrinsicCurvatureTraceDeriv h ginv hinv 0 x
        - extrinsicCurvatureTraceDerivSpatial h ginv hinv x
      = 2 * ∑ k, ∑ m, extrinsicCurvatureMixed h ginv hinv x k m
          * extrinsicCurvatureMixed h ginv hinv x m k := by
  rw [traceDeriv_eq_sums h ginv hinv x hinvdiff hKdiff]
  have hDD : extrinsicCurvatureTraceDerivSpatial h ginv hinv x
      = ∑ j, ∑ a, hinv x j a
          * chartDeriv 0 (fun y => extrinsicCurvature h ginv y a j) x := by
    rw [extrinsicCurvatureTraceDerivSpatial]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro a _
    rw [chartDeriv_extrinsicCurvature_comm h ginv h00 h0 hsymm 0 x a j]
  rw [hDD]
  simp only [Finset.sum_add_distrib]
  rw [sum_chartDeriv_hinv_contract h ginv hinv h00 h0 hsymm hinvsymm hinv_inv
    x hdiff hinvdiff]
  ring

lemma adaptedScalar_eq_deriv (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1)
    (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (hinvsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), hinv y i j = hinv y j i)
    (hinv_inv : IsSpatialInverse h hinv) (x : Fin 4 → ℝ)
    (hdiff : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun s => h (withCoord x 0 s) i j) (x 0))
    (hinvdiff : ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun s => hinv (withCoord x 0 s) i j) (x 0))
    (hKdiff : ∀ a j : Fin 3,
      DifferentiableAt ℝ (fun s => extrinsicCurvature h ginv (withCoord x 0 s) a j) (x 0)) :
    adaptedScalar h ginv x
      = spatialScalar h hinv x
        + (∑ m, extrinsicCurvatureMixed h ginv hinv x m m) ^ 2
        + ∑ k, ∑ m, extrinsicCurvatureMixed h ginv hinv x k m
            * extrinsicCurvatureMixed h ginv hinv x m k
        - 2 * extrinsicCurvatureTraceDeriv h ginv hinv 0 x := by
  have hcomp := adaptedScalar_eq h ginv hinv hcol hblk h00 h0 hsymm hinvsymm x
  have htr := traceDeriv_sub_spatial h ginv hinv h00 h0 hsymm hinvsymm hinv_inv
    x hdiff hinvdiff hKdiff
  linarith

/-!

## J. Example: a flat FLRW slicing

The flat Friedmann–Lemaître–Robertson–Walker metric in comoving Cartesian
coordinates, `ds² = -dt² + a(t)²(dx² + dy² + dz²)`, is an adapted slicing with
`h_{ij} = a(t)² δ_{ij}`.  Its inverse block and the scalar identity hold whenever
the scale factor does not vanish, so the hypotheses of the decomposition are
together satisfiable and the block form is not vacuous.

-/

lemma flatFLRWSpatial_symm (a : ℝ → ℝ) (x : Fin 4 → ℝ) (i j : Fin 3) :
    flatFLRWSpatial a x i j = flatFLRWSpatial a x j i := by
  by_cases h : i = j
  · simp [flatFLRWSpatial, h]
  · have h' : ¬ j = i := fun hh => h hh.symm
    simp [flatFLRWSpatial, h, h']

lemma flatFLRWInv_symm (a : ℝ → ℝ) (x : Fin 4 → ℝ) (i j : Fin 3) :
    flatFLRWInv a x i j = flatFLRWInv a x j i := by
  by_cases h : i = j
  · simp [flatFLRWInv, h]
  · have h' : ¬ j = i := fun hh => h hh.symm
    simp [flatFLRWInv, h, h']

lemma flatFLRW_isSpatialInverse (a : ℝ → ℝ) (ha : ∀ t : ℝ, a t ≠ 0) :
    IsSpatialInverse (flatFLRWSpatial a) (flatFLRWInv a) := by
  intro x i j
  have hterm : flatFLRWInv a x i i * flatFLRWSpatial a x i j = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [flatFLRWInv, flatFLRWSpatial]
      exact inv_mul_cancel₀ (pow_ne_zero 2 (ha (x 0)))
    · simp [flatFLRWInv, flatFLRWSpatial, hij]
  calc ∑ m, flatFLRWInv a x i m * flatFLRWSpatial a x m j
      = flatFLRWInv a x i i * flatFLRWSpatial a x i j :=
        Finset.sum_eq_single i
          (fun m _ hm => by simp [flatFLRWInv, Ne.symm hm])
          (fun hi => absurd (Finset.mem_univ i) hi)
    _ = if i = j then 1 else 0 := hterm

lemma flatFLRWMetricInv_h00 (a : ℝ → ℝ) (x : Fin 4 → ℝ) :
    flatFLRWMetricInv a x 0 0 = -1 := by
  simp [flatFLRWMetricInv]

lemma flatFLRWMetricInv_h0 (a : ℝ → ℝ) (x : Fin 4 → ℝ) {l : Fin 4} (hl : l ≠ 0) :
    flatFLRWMetricInv a x 0 l = 0 := by
  simp [flatFLRWMetricInv, show (0 : Fin 4) ≠ l from fun h => hl h.symm]

lemma flatFLRWMetricInv_col (a : ℝ → ℝ) (x : Fin 4 → ℝ) (i : Fin 3) :
    flatFLRWMetricInv a x (Fin.succ i) 0 = 0 := by
  simp [flatFLRWMetricInv, Fin.succ_ne_zero]

lemma flatFLRWMetricInv_blk (a : ℝ → ℝ) (x : Fin 4 → ℝ) (i j : Fin 3) :
    flatFLRWMetricInv a x (Fin.succ i) (Fin.succ j) = flatFLRWInv a x i j := by
  simp [flatFLRWMetricInv, flatFLRWInv, Fin.succ_inj, Fin.succ_ne_zero]

lemma flatFLRW_adaptedMetric_inverse (a : ℝ → ℝ) (ha : ∀ t : ℝ, a t ≠ 0)
    (x : Fin 4 → ℝ) (μ ρ : Fin 4) :
    ∑ ν, flatFLRWMetricInv a x μ ν * adaptedMetric (flatFLRWSpatial a) x ν ρ
      = if μ = ρ then 1 else 0 :=
  adaptedMetric_inverse (flatFLRWSpatial a) (flatFLRWMetricInv a) (flatFLRWInv a)
    (fun x i => flatFLRWMetricInv_col a x i) (fun x i j => flatFLRWMetricInv_blk a x i j)
    (fun x => flatFLRWMetricInv_h00 a x) (fun x _l hl => flatFLRWMetricInv_h0 a x hl)
    (flatFLRW_isSpatialInverse a ha) x μ ρ

lemma flatFLRW_adaptedScalar_eq (a : ℝ → ℝ) (x : Fin 4 → ℝ) :
    adaptedScalar (flatFLRWSpatial a) (flatFLRWMetricInv a) x
      = spatialScalar (flatFLRWSpatial a) (flatFLRWInv a) x
        + (∑ m, extrinsicCurvatureMixed (flatFLRWSpatial a) (flatFLRWMetricInv a)
            (flatFLRWInv a) x m m) ^ 2
        - ∑ k, ∑ m, extrinsicCurvatureMixed (flatFLRWSpatial a) (flatFLRWMetricInv a)
            (flatFLRWInv a) x k m
            * extrinsicCurvatureMixed (flatFLRWSpatial a) (flatFLRWMetricInv a)
              (flatFLRWInv a) x m k
        - extrinsicCurvatureTraceDeriv (flatFLRWSpatial a) (flatFLRWMetricInv a)
            (flatFLRWInv a) 0 x
        - extrinsicCurvatureTraceDerivSpatial (flatFLRWSpatial a) (flatFLRWMetricInv a)
            (flatFLRWInv a) x :=
  adaptedScalar_eq (flatFLRWSpatial a) (flatFLRWMetricInv a) (flatFLRWInv a)
    (fun x i => flatFLRWMetricInv_col a x i) (fun x i j => flatFLRWMetricInv_blk a x i j)
    (fun x => flatFLRWMetricInv_h00 a x) (fun x _l hl => flatFLRWMetricInv_h0 a x hl)
    (flatFLRWSpatial_symm a) (flatFLRWInv_symm a) x

lemma chartDeriv_succ_timeOnly (f : ℝ → ℝ) (x : Fin 4 → ℝ) (i : Fin 3) :
    chartDeriv (Fin.succ i) (fun y => f (y 0)) x = 0 := by
  simp only [chartDeriv]
  have hconst : (fun s : ℝ => f ((withCoord x (Fin.succ i) s) 0)) = fun _ => f (x 0) := by
    funext s
    simp [withCoord, (Fin.succ_ne_zero i).symm]
  rw [hconst, deriv_const]

lemma flatFLRW_chartDeriv_spatial (a : ℝ → ℝ) (x : Fin 4 → ℝ)
    (ha : DifferentiableAt ℝ a (x 0)) (i j : Fin 3) :
    chartDeriv 0 (fun y => flatFLRWSpatial a y i j) x
      = 2 * a (x 0) * deriv a (x 0) * (if i = j then 1 else 0) := by
  have hsq : HasDerivAt (fun s : ℝ => (a s) ^ 2) (2 * a (x 0) * deriv a (x 0)) (x 0) := by
    have hm : HasDerivAt (fun s : ℝ => a s * a s) (2 * a (x 0) * deriv a (x 0)) (x 0) := by
      have h0 := ha.hasDerivAt
      have hm := h0.mul h0
      have hval : deriv a (x 0) * a (x 0) + a (x 0) * deriv a (x 0)
          = 2 * a (x 0) * deriv a (x 0) := by ring
      rw [hval] at hm
      exact hm
    simpa [pow_two] using hm
  have hval : (fun s : ℝ => flatFLRWSpatial a (withCoord x 0 s) i j)
      = fun s => if i = j then (a s) ^ 2 else 0 := by
    funext s
    simp [flatFLRWSpatial, withCoord]
  simp only [chartDeriv]
  rw [hval]
  by_cases hij : i = j
  · simp only [hij, ite_true]
    rw [hsq.deriv]
    ring
  · simp [hij]

lemma flatFLRW_extrinsicCurvature (a : ℝ → ℝ) (x : Fin 4 → ℝ)
    (ha : DifferentiableAt ℝ a (x 0)) (i j : Fin 3) :
    extrinsicCurvature (flatFLRWSpatial a) (flatFLRWMetricInv a) x i j
      = -(a (x 0) * deriv a (x 0)) * (if i = j then 1 else 0) := by
  rw [extrinsicCurvature_eq _ _ (fun y => flatFLRWMetricInv_h00 a y)
    (fun y l hl => flatFLRWMetricInv_h0 a y hl) x i j,
    flatFLRW_chartDeriv_spatial a x ha i j]
  ring

lemma flatFLRW_spatialChristoffel (a : ℝ → ℝ) (x : Fin 4 → ℝ) (k i j : Fin 3) :
    spatialChristoffel (flatFLRWSpatial a) (flatFLRWInv a) x k i j = 0 := by
  have h1 : ∀ m : Fin 3,
      chartDeriv (Fin.succ i) (fun y => flatFLRWSpatial a y j m) x = 0 := by
    intro m
    simpa only [flatFLRWSpatial] using
      chartDeriv_succ_timeOnly (f := fun s => if j = m then (a s) ^ 2 else 0) x i
  have h2 : ∀ m : Fin 3,
      chartDeriv (Fin.succ j) (fun y => flatFLRWSpatial a y i m) x = 0 := by
    intro m
    simpa only [flatFLRWSpatial] using
      chartDeriv_succ_timeOnly (f := fun s => if i = m then (a s) ^ 2 else 0) x j
  have h3 : ∀ m : Fin 3,
      chartDeriv (Fin.succ m) (fun y => flatFLRWSpatial a y i j) x = 0 := by
    intro m
    simpa only [flatFLRWSpatial] using
      chartDeriv_succ_timeOnly (f := fun s => if i = j then (a s) ^ 2 else 0) x m
  simp only [spatialChristoffel]
  simp [h1, h2, h3]

lemma flatFLRW_spatialScalar (a : ℝ → ℝ) (x : Fin 4 → ℝ) :
    spatialScalar (flatFLRWSpatial a) (flatFLRWInv a) x = 0 := by
  simp [spatialScalar, spatialRicci, spatialRiemann, flatFLRW_spatialChristoffel,
    chartDeriv_const]

lemma flatFLRW_extrinsicCurvatureMixed (a : ℝ → ℝ) (x : Fin 4 → ℝ)
    (ha : ∀ t : ℝ, a t ≠ 0) (hda : DifferentiableAt ℝ a (x 0)) (i j : Fin 3) :
    extrinsicCurvatureMixed (flatFLRWSpatial a) (flatFLRWMetricInv a) (flatFLRWInv a) x i j
      = -(deriv a (x 0) / a (x 0)) * (if i = j then 1 else 0) := by
  rw [extrinsicCurvatureMixed, Finset.sum_eq_single i]
  · rw [show flatFLRWInv a x i i = ((a (x 0)) ^ 2)⁻¹ by simp [flatFLRWInv],
      flatFLRW_extrinsicCurvature a x hda i j]
    by_cases hij : i = j
    · simp only [hij, ite_true]
      field_simp [ha (x 0)]
    · simp [hij]
  · intro m _ hm
    simp [flatFLRWInv, Ne.symm hm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma flatFLRW_extrinsicCurvature_exp (x : Fin 4 → ℝ) (i j : Fin 3) :
    extrinsicCurvature (flatFLRWSpatial Real.exp) (flatFLRWMetricInv Real.exp) x i j
      = -((Real.exp (x 0)) ^ 2) * (if i = j then 1 else 0) := by
  rw [flatFLRW_extrinsicCurvature _ x (by fun_prop) i j]
  by_cases hij : i = j <;> simp [hij, Real.deriv_exp, pow_two]

lemma flatFLRW_extrinsicCurvatureMixed_exp (x : Fin 4 → ℝ) (i j : Fin 3) :
    extrinsicCurvatureMixed (flatFLRWSpatial Real.exp) (flatFLRWMetricInv Real.exp)
      (flatFLRWInv Real.exp) x i j = -(if i = j then 1 else 0) := by
  rw [flatFLRW_extrinsicCurvatureMixed _ x (fun t => Real.exp_ne_zero t) (by fun_prop) i j]
  by_cases hij : i = j <;> simp [hij, Real.deriv_exp]

lemma flatFLRW_traceDeriv_exp (x : Fin 4 → ℝ) :
    extrinsicCurvatureTraceDeriv (flatFLRWSpatial Real.exp) (flatFLRWMetricInv Real.exp)
      (flatFLRWInv Real.exp) 0 x = 0 := by
  have hterm : ∀ j : Fin 3,
      chartDeriv 0 (fun y => extrinsicCurvatureMixed (flatFLRWSpatial Real.exp)
        (flatFLRWMetricInv Real.exp) (flatFLRWInv Real.exp) y j j) x = 0 := by
    intro j
    have hfun : (fun y => extrinsicCurvatureMixed (flatFLRWSpatial Real.exp)
        (flatFLRWMetricInv Real.exp) (flatFLRWInv Real.exp) y j j) = fun _ => (-1 : ℝ) := by
      funext y
      rw [flatFLRW_extrinsicCurvatureMixed_exp y j j]
      simp
    rw [hfun, chartDeriv_const]
  simp only [extrinsicCurvatureTraceDeriv]
  simp [hterm]

lemma flatFLRW_traceDerivSpatial_exp (x : Fin 4 → ℝ) (hx : x 0 = 0) :
    extrinsicCurvatureTraceDerivSpatial (flatFLRWSpatial Real.exp)
      (flatFLRWMetricInv Real.exp) (flatFLRWInv Real.exp) x = -6 := by
  have hinv : ∀ i j : Fin 3, flatFLRWInv Real.exp x i j = if i = j then 1 else 0 := by
    intro i j
    simp [flatFLRWInv, hx]
  have hK : ∀ i j : Fin 3,
      chartDeriv 0 (fun y => extrinsicCurvature (flatFLRWSpatial Real.exp)
        (flatFLRWMetricInv Real.exp) y i j) x = -(2 * (if i = j then 1 else 0)) := by
    intro i j
    have hfun : (fun y => extrinsicCurvature (flatFLRWSpatial Real.exp)
        (flatFLRWMetricInv Real.exp) y i j)
        = fun y => -((Real.exp (y 0)) ^ 2) * (if i = j then 1 else 0) := by
      funext y
      rw [flatFLRW_extrinsicCurvature_exp y i j]
    rw [hfun, chartDeriv]
    have hcomp : (fun s : ℝ => -((Real.exp ((withCoord x 0 s) 0)) ^ 2)
        * (if i = j then 1 else 0))
        = fun s => -((Real.exp s) ^ 2) * (if i = j then 1 else 0) := by
      funext s
      simp [withCoord]
    rw [hcomp, hx]
    by_cases hij : i = j <;> simp [hij, Real.deriv_exp]
  simp only [extrinsicCurvatureTraceDerivSpatial]
  simp [hinv, hK]
  norm_num

lemma flatFLRW_adaptedScalar_at (x : Fin 4 → ℝ) (hx : x 0 = 0) :
    adaptedScalar (flatFLRWSpatial Real.exp) (flatFLRWMetricInv Real.exp) x = 12 := by
  rw [flatFLRW_adaptedScalar_eq, flatFLRW_spatialScalar]
  have hK : ∀ k m : Fin 3,
      extrinsicCurvatureMixed (flatFLRWSpatial Real.exp) (flatFLRWMetricInv Real.exp)
        (flatFLRWInv Real.exp) x k m = -(if k = m then 1 else 0) := by
    intro k m
    rw [flatFLRW_extrinsicCurvatureMixed_exp x k m]
  have htr : (∑ m, extrinsicCurvatureMixed (flatFLRWSpatial Real.exp)
      (flatFLRWMetricInv Real.exp) (flatFLRWInv Real.exp) x m m) = -3 := by
    simp [hK]
  have hKK : (∑ k, ∑ m,
      extrinsicCurvatureMixed (flatFLRWSpatial Real.exp) (flatFLRWMetricInv Real.exp)
        (flatFLRWInv Real.exp) x k m
      * extrinsicCurvatureMixed (flatFLRWSpatial Real.exp) (flatFLRWMetricInv Real.exp)
        (flatFLRWInv Real.exp) x m k) = 3 := by
    simp [hK, Finset.sum_ite_eq']
  rw [htr, hKK, flatFLRW_traceDeriv_exp x, flatFLRW_traceDerivSpatial_exp x hx]
  norm_num

end GeneralRelativity

open GeneralRelativity in
theorem solution
    (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (x : Fin 4 → ℝ) (i j k : Fin 3) :
    adaptedRiemann (adaptedMetric h) ginv x 0 (Fin.succ i)
        (Fin.succ j) (Fin.succ k)
      = -(spatialCovDerivK h ginv hinv x j i k - spatialCovDerivK h ginv hinv x k i j) := by

  simp only [adaptedRiemann]
  rw [chartDeriv_adaptedChristoffel_0_spatial_spatial h ginv,
    chartDeriv_adaptedChristoffel_0_spatial_spatial h ginv,
    chartDeriv_extrinsicCurvature_comm h ginv h00 h0 hsymm (Fin.succ j) x k i,
    chartDeriv_extrinsicCurvature_comm h ginv h00 h0 hsymm (Fin.succ k) x j i]
  rw [sum_univ_four_split, sum_univ_four_split]
  simp only [adaptedChristoffel_0_spatial_time h ginv hsymm h0, zero_mul,
    adaptedChristoffel_0_spatial_spatial_eq h ginv,
    adaptedChristoffel_spatial h ginv hinv hcol hblk,
    spatialCovDerivK, zero_add]
  have h1 : ∑ m, -extrinsicCurvature h ginv x j m * spatialChristoffel h hinv x m k i
      = -∑ m, spatialChristoffel h hinv x m k i * extrinsicCurvature h ginv x m j := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [extrinsicCurvature_comm h ginv h00 h0 hsymm x j m]
    ring
  have h2 : ∑ m, -extrinsicCurvature h ginv x k m * spatialChristoffel h hinv x m j i
      = -∑ m, spatialChristoffel h hinv x m j i * extrinsicCurvature h ginv x m k := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [extrinsicCurvature_comm h ginv h00 h0 hsymm x k m]
    ring
  have hA : ∑ m, spatialChristoffel h hinv x m j k * extrinsicCurvature h ginv x i m
      = ∑ m, spatialChristoffel h hinv x m k j * extrinsicCurvature h ginv x i m := by
    apply Finset.sum_congr rfl
    intro m _
    rw [spatialChristoffel_comm h hinv hsymm]
  rw [h1, h2, hA]
  ring
