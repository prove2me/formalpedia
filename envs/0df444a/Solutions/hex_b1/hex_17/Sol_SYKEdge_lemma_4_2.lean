-- Prove2me | solution 1 for SYKEdge.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T12:05:57.83734+00:00
-- url     : https://prove2.me/submissions/4faca0d7-07c5-4da4-950c-c7df663b9b60

import Mathlib
import Definitions.hex_7d.hex_73.Def_SYKEdge_Fock

open SYKEdge

lemma syk42_bop_single {m : ℕ} (i : Fin m) (r : Fin m → ℕ) (c : ℂ) :
    bop i (Finsupp.single r c) =
      (c * ((Real.sqrt (r i : ℝ) : ℝ) : ℂ)) • fbasis (Function.update r i (r i - 1)) := by
  simp [bop, mul_smul]

lemma syk42_bdag_single {m : ℕ} (i : Fin m) (r : Fin m → ℕ) (c : ℂ) :
    bdag i (Finsupp.single r c) =
      (c * ((Real.sqrt ((r i : ℝ) + 1) : ℝ) : ℂ)) • fbasis (Function.update r i (r i + 1)) := by
  simp [bdag, mul_smul]

lemma syk42_sign_single {m : ℕ} (s : ℂ) (i : Fin m) (r : Fin m → ℕ) (c : ℂ) :
    signPow s i (Finsupp.single r c) = (c * s ^ (r i)) • fbasis r := by
  simp [signPow, mul_smul]

lemma syk42_ext {m : ℕ} {f g : Fock m →ₗ[ℂ] Fock m}
    (h : ∀ r, f (fbasis r) = g (fbasis r)) : f = g := by
  apply Finsupp.lhom_ext
  intro r c
  have : Finsupp.single r c = c • fbasis r := by simp [fbasis]
  rw [this, map_smul, map_smul, h]

lemma syk42_bb {m : ℕ} (i j : Fin m) : bop i ∘ₗ bop j = bop j ∘ₗ bop i := by
  by_cases hij : i = j
  · subst hij; rfl
  apply syk42_ext
  intro r
  simp only [LinearMap.comp_apply, fbasis, syk42_bop_single, map_smul, smul_smul]
  rw [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij),
    Function.update_comm hij]
  congr 1
  ring

lemma syk42_dd {m : ℕ} (i j : Fin m) : bdag i ∘ₗ bdag j = bdag j ∘ₗ bdag i := by
  by_cases hij : i = j
  · subst hij; rfl
  apply syk42_ext
  intro r
  simp only [LinearMap.comp_apply, fbasis, syk42_bdag_single, map_smul, smul_smul]
  rw [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij),
    Function.update_comm hij]
  congr 1
  ring

lemma syk42_bd {m : ℕ} (i j : Fin m) :
    bop i ∘ₗ bdag j - bdag j ∘ₗ bop i = (if i = j then LinearMap.id else 0) := by
  apply syk42_ext
  intro r
  by_cases hij : i = j
  · subst hij
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, fbasis,
      syk42_bop_single, syk42_bdag_single, map_smul, smul_smul, Function.update_self,
      Function.update_idem, Nat.add_sub_cancel, Function.update_eq_self]
    rcases Nat.eq_zero_or_pos (r i) with h0 | hpos
    · simp [h0]
    · have h1 : r i - 1 + 1 = r i := Nat.sub_add_cancel hpos
      rw [h1, Function.update_eq_self, ← sub_smul]
      have hc : ((r i - 1 : ℕ) : ℝ) + 1 = (r i : ℝ) := by exact_mod_cast h1
      rw [hc]
      simp only [if_true, LinearMap.id_apply]
      conv_rhs => rw [← one_smul ℂ (Finsupp.single r (1:ℂ))]
      congr 1
      simp only [one_mul, Nat.cast_add, Nat.cast_one]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
        Real.mul_self_sqrt (by positivity)]
      push_cast; ring
  · simp only [if_neg hij, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, fbasis,
      syk42_bop_single, syk42_bdag_single, map_smul, smul_smul]
    rw [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij),
      Function.update_comm hij, sub_eq_zero]
    congr 1
    ring

theorem solution (m : ℕ) (i j : Fin m) :
    bop i ∘ₗ bop j - bop j ∘ₗ bop i = 0 ∧
    bdag i ∘ₗ bdag j - bdag j ∘ₗ bdag i = 0 ∧
    bop i ∘ₗ bdag j - bdag j ∘ₗ bop i = (if i = j then LinearMap.id else 0) ∧
    bop i ∘ₗ numOp j - numOp j ∘ₗ bop i = (if i = j then bop i else 0) ∧
    bdag i ∘ₗ numOp j - numOp j ∘ₗ bdag i = (if i = j then -bdag i else 0) ∧
    bop i ∘ₗ signPow (-1) i + signPow (-1) i ∘ₗ bop i = 0 ∧
    bdag i ∘ₗ signPow (-1) i + signPow (-1) i ∘ₗ bdag i = 0 := by
  refine ⟨sub_eq_zero.mpr (syk42_bb i j), sub_eq_zero.mpr (syk42_dd i j), syk42_bd i j,
    ?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun v => ?_
    have a := LinearMap.congr_fun (syk42_bd i j) (bop j v)
    have b := LinearMap.congr_fun (syk42_bb i j) v
    simp only [numOp, LinearMap.sub_apply, LinearMap.comp_apply] at a b ⊢
    rw [← b, a]
    split_ifs with h
    · subst h; rfl
    · rfl
  · refine LinearMap.ext fun v => ?_
    have a := LinearMap.congr_fun (syk42_bd j i) v
    have b := LinearMap.congr_fun (syk42_dd i j) (bop j v)
    simp only [numOp, LinearMap.sub_apply, LinearMap.comp_apply] at a b ⊢
    rw [b, ← map_sub, ← neg_sub, a, map_neg]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · apply syk42_ext
    intro r
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, fbasis,
      syk42_bop_single, syk42_sign_single, map_smul, smul_smul, Function.update_self, ← add_smul]
    rcases Nat.eq_zero_or_pos (r i) with h0 | hpos
    · simp [h0]
    · obtain ⟨k, hk⟩ : ∃ k, r i = k + 1 := ⟨r i - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel]
      convert zero_smul ℂ _ using 2
      ring
  · apply syk42_ext
    intro r
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, fbasis,
      syk42_bdag_single, syk42_sign_single, map_smul, smul_smul, Function.update_self, ← add_smul]
    convert zero_smul ℂ _ using 2
    ring
