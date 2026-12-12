-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.weighted_contraction_pullback
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-12T00:25:38.251391+00:00
-- url     : https://prove2.me/submissions/1c22d2ac-6653-493d-8d0c-581dbe1a90ac

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
open scoped BigOperators

private theorem sum_path_differences (k : ℕ) (x : Fin (k + 1) → ℝ) :
    ∑ i : Fin k, (x i.succ - x i.castSucc) = x (Fin.last k) - x 0 := by
  induction k with
  | zero => simp [Fin.last]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hprefix := ih (fun v => x v.castSucc)
    change
      (∑ i : Fin k, (x i.castSucc.succ - x i.castSucc.castSucc)) =
        x (Fin.last k).castSucc - x 0 at hprefix
    rw [hprefix]
    change
      (x (Fin.last k).castSucc - x 0) +
        (x (Fin.last (k + 1)) - x (Fin.last k).castSucc) =
      x (Fin.last (k + 1)) - x 0
    ring

/-- The squared potential difference across a weighted path is bounded by
the path's total resistance times its energy. -/
private theorem weighted_path_energy (k : ℕ) (x : Fin (k + 1) → ℝ) (w : Fin k → ℝ)
    (hw : ∀ i, 0 < w i) :
    (x (Fin.last k) - x 0) ^ 2 ≤
      (∑ i : Fin k, (w i)⁻¹) *
        ∑ i : Fin k, w i * (x i.succ - x i.castSucc) ^ 2 := by
  rw [← sum_path_differences]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    exact inv_nonneg.mpr (hw i).le
  · intro i _
    exact mul_nonneg (hw i).le (sq_nonneg _)
  · intro i _
    have h : (w i)⁻¹ * w i = 1 := inv_mul_cancel₀ (hw i).ne'
    rw [← mul_assoc, h, one_mul]

set_option autoImplicit false
open scoped BigOperators

private theorem square_perturbation (a b δ : ℝ) (hδ : 0 < δ) :
    a ^ 2 ≤ (1 + δ) * b ^ 2 + (1 + δ⁻¹) * (a - b) ^ 2 := by
  apply (mul_le_mul_iff_of_pos_left hδ).mp
  calc
    δ * a ^ 2 ≤ δ * (1 + δ) * b ^ 2 + (1 + δ) * (a - b) ^ 2 := by
      nlinarith [sq_nonneg (δ * b - (a - b))]
    _ = δ * ((1 + δ) * b ^ 2 + (1 + δ⁻¹) * (a - b) ^ 2) := by
      field_simp [hδ.ne']
      <;> ring

private theorem energy_perturbation {ι : Type*} (s : Finset ι)
    (w a b : ι → ℝ) (C δ : ℝ) (hδ : 0 < δ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (herr : (∑ i ∈ s, w i * (a i - b i) ^ 2) ≤ δ ^ 2 / (1 + δ) * C) :
    C + (∑ i ∈ s, w i * a i ^ 2) ≤ (1 + δ) * (C + ∑ i ∈ s, w i * b i ^ 2) := by
  have herror :
      (1 + δ⁻¹) * (∑ i ∈ s, w i * (a i - b i) ^ 2) ≤ δ * C := by
    calc
      _ ≤ (1 + δ⁻¹) * (δ ^ 2 / (1 + δ) * C) :=
        mul_le_mul_of_nonneg_left herr (by positivity)
      _ = δ * C := by
        have hsum : (1 + δ : ℝ) ≠ 0 := by positivity
        field_simp [hδ.ne', hsum]
        <;> ring
  have hsum :
      (∑ i ∈ s, w i * a i ^ 2) ≤
        (1 + δ) * (∑ i ∈ s, w i * b i ^ 2) +
          (1 + δ⁻¹) * (∑ i ∈ s, w i * (a i - b i) ^ 2) := by
    calc
      _ ≤ ∑ i ∈ s, w i * ((1 + δ) * b i ^ 2 + (1 + δ⁻¹) * (a i - b i) ^ 2) :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (square_perturbation (a i) (b i) δ hδ) (hw i hi)
      _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
  linarith

/-- Transfer a spectral energy approximation on cluster representatives
back to the original endpoints, keeping the heavy energy on both sides.
The hypotheses bound the weighted squared displacement for each light graph. -/
private theorem pullback_energy_transfer {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w a b : ι → ℝ) (v f g : κ → ℝ) (C ε δ : ℝ)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ t, 0 ≤ v i)
    (ha : (∑ i ∈ s, w i * (a i - b i) ^ 2) ≤ δ ^ 2 / (1 + δ) * C)
    (hf : (∑ i ∈ t, v i * (f i - g i) ^ 2) ≤ δ ^ 2 / (1 + δ) * C)
    (hlo : (1 - ε) * (∑ i ∈ s, w i * b i ^ 2) ≤ ∑ i ∈ t, v i * g i ^ 2)
    (hhi : (∑ i ∈ t, v i * g i ^ 2) ≤ (1 + ε) * (∑ i ∈ s, w i * b i ^ 2)) :
    (1 - ε) * (C + ∑ i ∈ s, w i * a i ^ 2) ≤
        (1 + δ) ^ 2 * (C + ∑ i ∈ t, v i * f i ^ 2) ∧
      C + (∑ i ∈ t, v i * f i ^ 2) ≤
        (1 + ε) * (1 + δ) ^ 2 * (C + ∑ i ∈ s, w i * a i ^ 2) := by
  have hab := energy_perturbation s w a b C δ hδ hw ha
  have hfg := energy_perturbation t v f g C δ hδ hv hf
  have hba := energy_perturbation s w b a C δ hδ hw (by
    convert ha using 1
    apply Finset.sum_congr rfl
    intro i _
    ring)
  have hgf := energy_perturbation t v g f C δ hδ hv (by
    convert hf using 1
    apply Finset.sum_congr rfl
    intro i _
    ring)
  have hlow : (1 - ε) * (C + ∑ i ∈ s, w i * b i ^ 2) ≤
      C + ∑ i ∈ t, v i * g i ^ 2 := by nlinarith [mul_nonneg hε hC]
  have hhigh : C + (∑ i ∈ t, v i * g i ^ 2) ≤
      (1 + ε) * (C + ∑ i ∈ s, w i * b i ^ 2) := by nlinarith [mul_nonneg hε hC]
  constructor
  · calc
      _ ≤ (1 - ε) * ((1 + δ) * (C + ∑ i ∈ s, w i * b i ^ 2)) :=
        mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hε₁)
      _ = (1 + δ) * ((1 - ε) * (C + ∑ i ∈ s, w i * b i ^ 2)) := by ring
      _ ≤ (1 + δ) * (C + ∑ i ∈ t, v i * g i ^ 2) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      _ ≤ (1 + δ) * ((1 + δ) * (C + ∑ i ∈ t, v i * f i ^ 2)) :=
        mul_le_mul_of_nonneg_left hgf (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ (1 + δ) * (C + ∑ i ∈ t, v i * g i ^ 2) := hfg
      _ ≤ (1 + δ) * ((1 + ε) * (C + ∑ i ∈ s, w i * b i ^ 2)) :=
        mul_le_mul_of_nonneg_left hhigh (by positivity)
      _ ≤ (1 + δ) * ((1 + ε) * ((1 + δ) * (C + ∑ i ∈ s, w i * a i ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hba (by positivity)) (by positivity)
      _ = _ := by ring

private theorem edge_displacement {V : Type*} (x : V → ℝ) (rep : V → V)
    (D : ℝ) (hD : ∀ u, (x u - x (rep u)) ^ 2 ≤ D) (u v : V) :
    ((x u - x v) - (x (rep u) - x (rep v))) ^ 2 ≤ 4 * D := by
  have hu := hD u
  have hv := hD v
  have hpair := sq_nonneg ((x u - x (rep u)) + (x v - x (rep v)))
  nlinarith

private theorem sum_displacement {ι V : Type*} (s : Finset ι) (x : V → ℝ)
    (rep : V → V) (u v : ι → V) (w : ι → ℝ) (C R q : ℝ)
    (hC : 0 ≤ C) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hD : ∀ z, (x z - x (rep z)) ^ 2 ≤ R * C)
    (hq : 4 * R * (∑ i ∈ s, w i) ≤ q) :
    (∑ i ∈ s, w i *
      ((x (u i) - x (v i)) - (x (rep (u i)) - x (rep (v i)))) ^ 2) ≤ q * C := by
  calc
    _ ≤ ∑ i ∈ s, w i * (4 * (R * C)) :=
      Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (edge_displacement x rep (R * C) hD (u i) (v i)) (hw i hi)
    _ = (4 * R * (∑ i ∈ s, w i)) * C := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ q * C := mul_le_mul_of_nonneg_right hq hC

/-- Pull back a light-graph approximation on cluster representatives when
the paths to those representatives have sufficiently small resistance. -/
theorem solution {V ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (x : V → ℝ) (rep : V → V) (u v : ι → V) (u' v' : κ → V)
    (w : ι → ℝ) (w' : κ → ℝ) (C R ε δ : ℝ)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∀ i ∈ t, 0 ≤ w' i)
    (length : V → ℕ) (path : ∀ z, Fin (length z + 1) → V)
    (weight : ∀ z, Fin (length z) → ℝ)
    (hstart : ∀ z, path z 0 = z) (hfinish : ∀ z, path z (Fin.last (length z)) = rep z)
    (hweight : ∀ z i, 0 < weight z i)
    (hres : ∀ z, (∑ i : Fin (length z), (weight z i)⁻¹) ≤ R)
    (hpath : ∀ z, (∑ i : Fin (length z),
      weight z i * (x (path z i.succ) - x (path z i.castSucc)) ^ 2) ≤ C)
    (hscale : 4 * R * (∑ i ∈ s, w i) ≤ δ ^ 2 / (1 + δ))
    (hscale' : 4 * R * (∑ i ∈ t, w' i) ≤ δ ^ 2 / (1 + δ)) :
    let a := fun i => x (u i) - x (v i)
    let b := fun i => x (rep (u i)) - x (rep (v i))
    let f := fun i => x (u' i) - x (v' i)
    let g := fun i => x (rep (u' i)) - x (rep (v' i))
    (1 - ε) * (∑ i ∈ s, w i * b i ^ 2) ≤ (∑ i ∈ t, w' i * g i ^ 2) →
    (∑ i ∈ t, w' i * g i ^ 2) ≤ (1 + ε) * (∑ i ∈ s, w i * b i ^ 2) →
    (1 - ε) * (C + ∑ i ∈ s, w i * a i ^ 2) ≤
        (1 + δ) ^ 2 * (C + ∑ i ∈ t, w' i * f i ^ 2) ∧
      C + (∑ i ∈ t, w' i * f i ^ 2) ≤
        (1 + ε) * (1 + δ) ^ 2 * (C + ∑ i ∈ s, w i * a i ^ 2) := by
  intro a b f g hlo hhi
  have hD (z : V) : (x z - x (rep z)) ^ 2 ≤ R * C := by
    have h := weighted_path_energy (length z) (fun i => x (path z i)) (weight z) (hweight z)
    rw [hstart z, hfinish z] at h
    rw [← neg_sub, neg_sq]
    refine h.trans (mul_le_mul (hres z) (hpath z) ?_ hR)
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hweight z i).le (sq_nonneg _)
  exact pullback_energy_transfer s t w a b w' f g C ε δ hC hε hε₁ hδ hw hw'
    (sum_displacement s x rep u v w C R _ hC hw hD hscale)
    (sum_displacement t x rep u' v' w' C R _ hC hw' hD hscale') hlo hhi


