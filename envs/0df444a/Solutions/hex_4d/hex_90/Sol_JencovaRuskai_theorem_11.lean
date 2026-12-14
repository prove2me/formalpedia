-- Prove2me | solution 1 for JencovaRuskai.theorem_11
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:45:52.692728+00:00
-- url     : https://prove2.me/submissions/5a795b4b-deed-45d7-9c94-dd4dc477315d

import Mathlib
import Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

open JencovaRuskai

namespace P2M_4d902d1a

variable {n : Type} [Fintype n] [DecidableEq n]

lemma cfc_conj (u : unitary (Matrix n n ℂ)) (f : ℝ → ℝ) (B : Matrix n n ℂ) :
    cfc f ((u : Matrix n n ℂ) * B * star (u : Matrix n n ℂ)) =
      (u : Matrix n n ℂ) * cfc f B * star (u : Matrix n n ℂ) := by
  set φ := Unitary.conjStarAlgAut ℝ (Matrix n n ℂ) u with hφdef
  have hφ : ∀ X : Matrix n n ℂ, φ X = u * X * star (u : Matrix n n ℂ) := fun X => rfl
  rw [← hφ, ← hφ]
  have hcont : Continuous φ := by
    have : (φ : Matrix n n ℂ → Matrix n n ℂ) = fun X => u * X * star (u : Matrix n n ℂ) :=
      funext hφ
    rw [this]
    fun_prop
  by_cases hB : IsSelfAdjoint B
  · have hB' : IsSelfAdjoint (φ B) := by
      rw [hφ]; exact hB.conjugate _
    by_cases hf : ContinuousOn f (spectrum ℝ B)
    · exact (StarAlgHomClass.map_cfc φ f B hf hcont hB hB').symm
    · rw [cfc_apply_of_not_continuousOn _ hf, map_zero, cfc_apply_of_not_continuousOn]
      rwa [AlgEquiv.spectrum_eq]
  · rw [cfc_apply_of_not_predicate _ hB, map_zero, cfc_apply_of_not_predicate]
    rw [hφ]
    intro h
    exact hB ((Unitary.isUnit_coe (U := u)).isSelfAdjoint_conjugate_iff.mp h)

lemma Jp_unitary (p : ℝ) (K : Matrix n n ℂ) (hK : K ∈ Matrix.unitaryGroup n ℂ)
    (A B : Matrix n n ℂ) : Jp p K A B = Jp p 1 A (K * B * Kᴴ) := by
  have hKK : K * Kᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hK
  have hc : ∀ f : ℝ → ℝ, cfc f (K * B * Kᴴ) = K * cfc f B * Kᴴ := fun f => by
    have := cfc_conj (⟨K, hK⟩ : unitary (Matrix n n ℂ)) f B
    simpa [Matrix.star_eq_conjTranspose] using this
  have htr : ∀ X Y : Matrix n n ℂ, trace (X * (K * Y * Kᴴ)) = trace (Kᴴ * X * K * Y) := by
    intro X Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hA : trace (Kᴴ * A * K) = trace A := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hKK, Matrix.one_mul]
  unfold Jp mlog mpow ginv
  split_ifs with h1 h2
  · rw [hKK, Matrix.one_mul, hc]
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [htr]
  · rw [hc, hA]
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  · rw [hc, hA]
    simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [htr]

end P2M_4d902d1a

theorem solution {n ι : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι] [Nonempty ι]
    (K : Matrix n n ℂ) (hK : K ∈ Matrix.unitaryGroup n ℂ) (A B : ι → Matrix n n ℂ)
    (hA : ∀ j, (A j).PosDef) (hB : ∀ j, (B j).PosDef) (p : ℝ) (hp0 : 0 < p) (hp2 : p ≤ 2) :
    Jp p K (∑ j, A j) (∑ j, B j) = ∑ j, Jp p K (A j) (B j) ↔
      Jp p 1 (∑ j, A j) (K * (∑ j, B j) * Kᴴ) = ∑ j, Jp p 1 (A j) (K * B j * Kᴴ) := by
  simp only [P2M_4d902d1a.Jp_unitary p K hK]
