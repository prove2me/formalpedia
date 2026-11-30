-- Prove2me | solution 1 for NUS.MinimalNUS.const_on_sides
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:19:40.531621+00:00
-- url     : https://prove2.me/submissions/446a291c-0a8e-4048-95f2-9bce45cf8365

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}
namespace NUS.MinimalNUS
theorem _root_.solution (S : MinimalNUS p n) (P : S.Pairing) {X' Y' : Finset (Fin n)}
    (hX' : X'.Nonempty) (hY' : Y'.Nonempty)
    (hinv : ∀ t ∈ rectangle X' Y', P.μ t ∈ rectangle X' Y')
    (hmin : ∀ X'' Y'', X'' ⊆ X' → Y'' ⊆ Y' → X''.Nonempty → Y''.Nonempty →
      (∀ t ∈ rectangle X'' Y'', P.μ t ∈ rectangle X'' Y'') → X'' = X' ∧ Y'' = Y')
    (W : Fin n → ℚ)
    (hW : ∀ i ∈ X', ∀ j ∈ Y', pairSum W (P.μ s(i, j)) = pairSum W s(i, j)) :
    (∀ i₁ ∈ X', ∀ i₂ ∈ X', W i₁ = W i₂) ∧ ∀ j₁ ∈ Y', ∀ j₂ ∈ Y', W j₁ = W j₂ := by
  classical
  have hXimg : (X'.image W).Nonempty := hX'.image W
  have hYimg : (Y'.image W).Nonempty := hY'.image W
  set mX := (X'.image W).max' hXimg with hmX
  set mY := (Y'.image W).max' hYimg with hmY
  have hleX : ∀ i ∈ X', W i ≤ mX := fun i hi =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem W hi)
  have hleY : ∀ j ∈ Y', W j ≤ mY := fun j hj =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem W hj)
  set A := X'.filter (fun k => W k = mX) with hA
  set B := Y'.filter (fun k => W k = mY) with hB
  have hAsub : A ⊆ X' := Finset.filter_subset _ _
  have hBsub : B ⊆ Y' := Finset.filter_subset _ _
  have hAne : A.Nonempty := by
    obtain ⟨i, hi, hWi⟩ := Finset.mem_image.mp ((X'.image W).max'_mem hXimg)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hWi⟩⟩
  have hBne : B.Nonempty := by
    obtain ⟨j, hj, hWj⟩ := Finset.mem_image.mp ((Y'.image W).max'_mem hYimg)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hWj⟩⟩
  have hABinv : ∀ t ∈ rectangle A B, P.μ t ∈ rectangle A B := by
    rintro t ⟨i, hiA, j, hjB, rfl⟩
    have hiX : i ∈ X' := hAsub hiA
    have hjY : j ∈ Y' := hBsub hjB
    obtain ⟨i', hi', j', hj', hEq⟩ := hinv s(i, j) ⟨i, hiX, j, hjY, rfl⟩
    have hsum : W i' + W j' = W i + W j := by
      have h := hW i hiX j hjY
      rw [hEq, pairSum_mk, pairSum_mk] at h
      exact h
    have hWi : W i = mX := (Finset.mem_filter.mp hiA).2
    have hWj : W j = mY := (Finset.mem_filter.mp hjB).2
    have hWi' : W i' = mX := by
      have h1 := hleX i' hi'
      have h2 := hleY j' hj'
      rw [hWi, hWj] at hsum
      linarith
    have hWj' : W j' = mY := by
      rw [hWi, hWj, hWi'] at hsum
      linarith
    exact ⟨i', Finset.mem_filter.mpr ⟨hi', hWi'⟩, j', Finset.mem_filter.mpr ⟨hj', hWj'⟩, hEq⟩
  obtain ⟨hAX, hBY⟩ := hmin A B hAsub hBsub hAne hBne hABinv
  constructor
  · intro i₁ h₁ i₂ h₂
    have e₁ : W i₁ = mX := (Finset.mem_filter.mp (by rw [hAX]; exact h₁ : i₁ ∈ A)).2
    have e₂ : W i₂ = mX := (Finset.mem_filter.mp (by rw [hAX]; exact h₂ : i₂ ∈ A)).2
    rw [e₁, e₂]
  · intro j₁ h₁ j₂ h₂
    have e₁ : W j₁ = mY := (Finset.mem_filter.mp (by rw [hBY]; exact h₁ : j₁ ∈ B)).2
    have e₂ : W j₂ = mY := (Finset.mem_filter.mp (by rw [hBY]; exact h₂ : j₂ ∈ B)).2
    rw [e₁, e₂]
end NUS.MinimalNUS
