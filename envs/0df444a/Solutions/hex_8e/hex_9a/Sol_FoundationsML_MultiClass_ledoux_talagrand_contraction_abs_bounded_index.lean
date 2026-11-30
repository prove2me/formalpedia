-- Prove2me | solution 1 for FoundationsML.MultiClass.ledoux_talagrand_contraction_abs_bounded_index
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:55:12.259132+00:00
-- url     : https://prove2.me/submissions/db2a13c7-3c7e-4233-89d0-c681f81922ea

import Mathlib
import Theorems.hex_30.hex_f4.Thm_FoundationsML_MultiClass_ledoux_talagrand_convex_contraction_bounded_index

open Finset

theorem solution {n : ℕ} (T : Set (Fin n → ℝ)) (hT : Bornology.IsBounded T) (hne : T.Nonempty)
    (φ : Fin n → ℝ → ℝ) (hφ : ∀ i a b, |φ i a - φ i b| ≤ |a - b|) (hφ0 : ∀ i, φ i 0 = 0) :
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        (⨆ t : T, |∑ i, (if s i then 1 else -1) * φ i ((t : Fin n → ℝ) i)|) ≤
      2 * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        (⨆ t : T, |∑ i, (if s i then 1 else -1) * (t : Fin n → ℝ) i|)) := by
  classical
  have : Nonempty T := hne.to_subtype
  obtain ⟨R, hR⟩ := hT.exists_norm_le
  have hcoord : ∀ t ∈ T, ∀ i, |t i| ≤ R := fun t ht i =>
    ((Real.norm_eq_abs (t i)) ▸ norm_le_pi_norm t i).trans (hR t ht)
  have hsgn : ∀ (s : Fin n → Bool) i (x : ℝ), |(if s i then (1 : ℝ) else -1) * x| = |x| := by
    intro s i x; split_ifs <;> simp
  have hsum : ∀ (s : Fin n → Bool) (x : Fin n → ℝ), (∀ i, |x i| ≤ R) →
      |∑ i, (if s i then 1 else -1) * x i| ≤ ∑ _i : Fin n, R := fun s x hx =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by rw [hsgn]; exact hx i)
  have hφR : ∀ (t : T) i, |φ i ((t : Fin n → ℝ) i)| ≤ R := fun t i => by
    have := hφ i ((t : Fin n → ℝ) i) 0; rw [hφ0, sub_zero, sub_zero] at this
    exact this.trans (hcoord _ t.2 i)
  let a : (Fin n → Bool) → T → ℝ := fun s t => ∑ i, (if s i then 1 else -1) * φ i ((t : Fin n → ℝ) i)
  let b : (Fin n → Bool) → T → ℝ := fun s t => ∑ i, (if s i then 1 else -1) * (t : Fin n → ℝ) i
  have hba : ∀ s, BddAbove (Set.range (a s)) := fun s =>
    ⟨∑ _i : Fin n, R, by rintro _ ⟨t, rfl⟩; exact (le_abs_self _).trans (hsum s _ (hφR t))⟩
  have hbna : ∀ s, BddAbove (Set.range fun t => -a s t) := fun s =>
    ⟨∑ _i : Fin n, R, by rintro _ ⟨t, rfl⟩; exact (neg_le_abs _).trans (hsum s _ (hφR t))⟩
  have hbb : ∀ s, BddAbove (Set.range fun t => |b s t|) := fun s =>
    ⟨∑ _i : Fin n, R, by rintro _ ⟨t, rfl⟩; exact hsum s _ (fun i => hcoord _ t.2 i)⟩
  -- pointwise splitting
  have hsplit : ∀ s, (⨆ t : T, |a s t|) ≤ max (⨆ t, a s t) 0 + max (⨆ t, -a s t) 0 := by
    intro s
    refine ciSup_le fun t => ?_
    rcases le_total 0 (a s t) with h | h
    · rw [abs_of_nonneg h]
      exact ((le_ciSup (hba s) t).trans (le_max_left _ _)).trans
        (le_add_of_nonneg_right (le_max_right _ _))
    · rw [abs_of_nonpos h]
      exact ((le_ciSup (hbna s) t).trans (le_max_left _ _)).trans
        (le_add_of_nonneg_left (le_max_right _ _))
  have hpos : ∀ s, max (⨆ t, b s t) 0 ≤ ⨆ t : T, |b s t| := by
    intro s
    refine max_le (ciSup_mono (hbb s) fun t => le_abs_self _) (Real.iSup_nonneg fun t => abs_nonneg _)
  have hGc : ConvexOn ℝ Set.univ (fun x : ℝ => max x 0) :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  have hGm : Monotone (fun x : ℝ => max x 0) := fun x y h => max_le_max h le_rfl
  have h1 := FoundationsML.MultiClass.ledoux_talagrand_convex_contraction_bounded_index T hT hne φ hφ hφ0
    (fun x => max x 0) hGc hGm
  have h2 := FoundationsML.MultiClass.ledoux_talagrand_convex_contraction_bounded_index T hT hne
    (fun i x => -φ i x) (fun i a b => by rw [show -φ i a - -φ i b = -(φ i a - φ i b) by ring, abs_neg]; exact hφ i a b)
    (fun i => by simp [hφ0]) (fun x => max x 0) hGc hGm
  have e2 : ∀ s, (⨆ t : T, ∑ i, (if s i then 1 else -1) * -φ i ((t : Fin n → ℝ) i)) = ⨆ t, -a s t := by
    intro s; congr 1; funext t; simp only [a, mul_neg, sum_neg_distrib]
  simp only [e2] at h2
  have hsum2 : (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, (⨆ t : T, |a s t|) ≤
      (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, max (⨆ t, a s t) 0 +
        (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, max (⨆ t, -a s t) 0 := by
    rw [← mul_add, ← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hsplit s) (by positivity)
  have hfin : (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, max (⨆ t, b s t) 0 ≤
      (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, (⨆ t : T, |b s t|) :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => hpos s) (by positivity)
  show (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, (⨆ t : T, |a s t|) ≤
    2 * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, (⨆ t : T, |b s t|))
  have h1' : (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, max (⨆ t, a s t) 0 ≤
      (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, max (⨆ t, b s t) 0 := h1
  have h2' : (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, max (⨆ t, -a s t) 0 ≤
      (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, max (⨆ t, b s t) 0 := h2
  linarith
