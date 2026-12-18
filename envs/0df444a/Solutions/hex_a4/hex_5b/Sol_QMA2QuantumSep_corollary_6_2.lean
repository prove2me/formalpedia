-- Prove2me | solution 1 for QMA2QuantumSep.corollary_6_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:12:45.169532+00:00
-- url     : https://prove2.me/submissions/0df4266b-74c1-4549-999b-0a9553b986e0

import Mathlib
import Definitions.hex_48.hex_b0.Def_QMA2QuantumSep_Disentangler
import Theorems.hex_b0.hex_28.Thm_QMA2QuantumSep_lemma_6_1
import Theorems.hex_a6.hex_85.Thm_QMA2QuantumSep_theorem_5_4
import Theorems.hex_93.hex_08.Thm_QMA2QuantumSep_proposition_5_3

set_option autoImplicit false

open QMA2QuantumSep
/-- Corollary 6.2 (arXiv:2609.02865v1, p. 17). Fix constants `ε, δ ≥ 0` with `ε + δ < 2/3`. Then
every `(ε, δ)`-disentangler with output dimension `D` requires `m = Ω_{ε,δ}(√D)` input qubits:
there are `C > 0` and `D₀`, depending only on `(ε, δ)`, such that every `(ε, δ)`-disentangler
`Λ : B(ℂ^{2^m}) → B(ℂ^D ⊗ ℂ^D)` with `D ≥ D₀` has `m ≥ C √D`. -/
theorem solution (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hεδ : ε + δ < 2 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ m : ℕ,
      ∀ Λ : MatrixMap (Fin m → Bool) (Fin D × Fin D) ℂ, IsDisentangler Λ ε δ →
        C * Real.sqrt D ≤ m := by
  obtain ⟨C, hC, D₀, hD₀⟩ :=
    theorem_5_4 (1 - δ) (1 / 3 + ε) (by linarith) (by linarith) (by linarith)
  refine ⟨C / 2, by positivity, max D₀ (max 1 ⌈4 / C ^ 2⌉₊), ?_⟩
  intro D hD m Λ hΛ
  have hD1 : 1 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
  have hDD₀ : D₀ ≤ D := le_trans (le_max_left _ _) hD
  have hDC : ⌈4 / C ^ 2⌉₊ ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
  obtain ⟨A₂, hA₂⟩ := proposition_5_3 D hD1
  set e : Fin D → ℂ := fun i => if i = ⟨0, hD1⟩ then 1 else 0 with he_def
  have he : IsUnitVec e := by
    unfold IsUnitVec
    rw [Finset.sum_eq_single ⟨0, hD1⟩]
    · simp [e]
    · intro b _ hb
      simp [e, hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  obtain ⟨A, hA⟩ := lemma_6_1 1 (1 / 3) ε δ e e he he A₂ (hA₂ e e he he) Λ hΛ
  have key := hD₀ D hDD₀ m 1 e e he he A hA
  simp only [Nat.cast_one, one_pow, one_mul] at key
  have hsqrt : 2 / C ≤ Real.sqrt D := by
    have h4 : (2 / C) ^ 2 ≤ (D : ℝ) := by
      rw [div_pow]
      norm_num
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hDC)
    have h5 := Real.sqrt_le_sqrt h4
    rwa [Real.sqrt_sq (by positivity)] at h5
  have h2 : 2 ≤ C * Real.sqrt D := by
    have := mul_le_mul_of_nonneg_left hsqrt hC.le
    rwa [mul_div_cancel₀ _ hC.ne'] at this
  have : C / 2 * Real.sqrt D = C * Real.sqrt D - C * Real.sqrt D / 2 := by ring
  rw [this]
  linarith
