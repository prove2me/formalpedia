-- Prove2me | solution 1 for PassiveAdiabaticFT.Thermal.fact_3_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T03:01:14.934524+00:00
-- url     : https://prove2.me/submissions/9b304541-d15e-4ce4-8f4d-83023864fb7e

import Mathlib
import Definitions.hex_91.hex_37.Def_PassiveAdiabaticFT_Thermal_Operators

set_option backward.isDefEq.respectTransparency.types false

open scoped Matrix
open PassiveAdiabaticFT.Thermal

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (H F : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (hF : Fᴴ * F = 1) :
    ∑ ω ∈ bohrFreqs H, (bohrComp H F ω)ᴴ * bohrComp H F ω = 1 := by
  classical
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ H) := fun f =>
    H.finite_real_spectrum.continuousOn f
  have hsa : IsSelfAdjoint H := hH
  have hPP : ∀ l m, specProj H l * specProj H m = if l = m then specProj H l else 0 := by
    intro l m
    simp only [specProj]
    rw [← cfc_mul _ _ H (hc _) (hc _)]
    split_ifs with h
    · subst h; congr 1; funext x; split_ifs <;> simp
    · rw [show (fun x => (if x = l then (1:ℝ) else 0) * (if x = m then 1 else 0)) = (0 : ℝ → ℝ) by
        funext x; split_ifs <;> simp_all]
      exact cfc_zero ℝ H
  have hPs : ∀ l, (specProj H l)ᴴ = specProj H l := fun l =>
    (cfc_predicate (R := ℝ) (fun x : ℝ => if x = l then (1:ℝ) else 0) H : IsSelfAdjoint _)
  have hsum : ∑ l ∈ spec H, specProj H l = 1 := by
    simp only [specProj]
    rw [← cfc_sum _ H _ (fun l _ => hc _), ← cfc_one ℝ H]
    apply cfc_congr
    intro x hx
    have hxs : x ∈ spec H := by
      simp only [spec]
      rw [Multiset.mem_toFinset, Multiset.mem_map]
      refine ⟨(x : ℂ), ?_, by simp⟩
      rw [Polynomial.mem_roots (Matrix.charpoly_monic H).ne_zero,
        ← Matrix.mem_spectrum_iff_isRoot_charpoly]
      simpa using (spectrum.algebraMap_mem_iff ℂ (r := x) (a := H)).2 hx
    simp [Finset.sum_apply, hxs]
  have hPF : ∀ ω, ∀ l ∈ spec H, specProj H l * bohrComp H F ω =
      ∑ l' ∈ spec H, if l' - l = ω then specProj H l * F * specProj H l' else 0 := by
    intro ω l hl
    simp only [bohrComp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    simp only [mul_ite, mul_zero]
    simp only [← mul_assoc, hPP, ite_mul, zero_mul]
    rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hb; simp [Ne.symm hb, hPP]
    · intro h; exact absurd hl h
  have hkey : ∀ ω, (bohrComp H F ω)ᴴ * bohrComp H F ω =
      ∑ l ∈ spec H, ∑ l' ∈ spec H, if l' - l = ω then specProj H l' * Fᴴ * specProj H l * F * specProj H l' else 0 := by
    intro ω
    simp only [bohrComp, Matrix.conjTranspose_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => Finset.sum_congr rfl fun l' _ => ?_
    split_ifs with h
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPs, hPs]
      change specProj H l' * (Fᴴ * specProj H l) * bohrComp H F ω = _
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hPF ω l hl,
        Finset.mul_sum, Finset.mul_sum, Finset.sum_eq_single l']
      · simp [h, Matrix.mul_assoc]
      · intro b _ hb
        have : ¬ b - l = ω := by intro hb'; apply hb; linarith
        simp [this]
      · intro h'; exact absurd ‹l' ∈ spec H› h'
    · simp
  simp only [hkey]
  rw [Finset.sum_comm]
  rw [show (∑ l ∈ spec H, ∑ ω ∈ bohrFreqs H, ∑ l' ∈ spec H,
      (if l' - l = ω then specProj H l' * Fᴴ * specProj H l * F * specProj H l' else 0)) =
      ∑ l ∈ spec H, ∑ l' ∈ spec H, specProj H l' * Fᴴ * specProj H l * F * specProj H l' by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' hl' => ?_
    rw [Finset.sum_ite_eq]
    rw [if_pos]
    simp only [bohrFreqs, Finset.mem_image, Finset.mem_product]
    exact ⟨(l, l'), ⟨hl, hl'⟩, rfl⟩]
  rw [Finset.sum_comm]
  have : ∀ l', ∑ l ∈ spec H, specProj H l' * Fᴴ * specProj H l * F * specProj H l' = specProj H l' := by
    intro l'
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hsum, Matrix.mul_one,
      Matrix.mul_assoc (specProj H l'), hF, Matrix.mul_one, hPP, if_pos rfl]
  simp only [this, hsum]
