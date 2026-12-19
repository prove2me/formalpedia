-- Prove2me | solution 1 for AutobidInapprox.thm49_clause_forced_M
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:34:22.251001+00:00
-- url     : https://prove2.me/submissions/eae4c634-238a-47cb-b834-205bab64a60e

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_b4.hex_ca.Thm_AutobidInapprox_thm49_clause_msafe
import Theorems.hex_bd.hex_3e.Thm_AutobidInapprox_responsive_forces_M

noncomputable section
open Classical
open AutobidInapprox

theorem solution (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε α β μ c s : ℝ) (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε)
    (hεM : 1 + ε < M) (hμ : μ < 1) (hα : 0 ≤ α) (hs : 0 < s)
    (hcs : 1 + c * s = (1 + ε) / (1 - μ)) (T : ℕ) (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
    (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ)
    (hresp : (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x)
    (h3 : ∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
      α * (T : ℝ) < (t₂ : ℝ) - t₁ →
      (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
        ENNReal.ofReal (1 + s') ≤ (wcspInstance d L ι cl η M K ε).ratio m x i τ) →
      min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i)
    (C : ι) (t₁ : ℕ) (ht₁ : t₁ ∈ Finset.Icc 1 T) (hlong : α * (T : ℝ) < (T : ℝ) - t₁)
    (hr : ∀ τ ∈ Finset.Icc t₁ (T - 1),
      ENNReal.ofReal (1 + s) ≤ (wcspInstance d L ι cl η M K ε).ratio m x (Sum.inr (C, 0)) τ) :
    ∀ τ ∈ Finset.Icc (t₁ + 1) T, m τ (Sum.inr (C, 0)) = M := by
  have hM0 : 0 < M := by linarith
  have hT1 : 1 ≤ T := hresp.1.1
  have hlt : t₁ < T := by
    have : (0 : ℝ) ≤ α * T := by positivity
    have : (t₁ : ℝ) < T := by linarith
    exact_mod_cast this
  have hms := (thm49_clause_msafe d L ι cl η M K ε μ hη hK hε hεM C).1
  have h10 := h3 s hs (Sum.inr (C, 0)) t₁ ht₁ T (Finset.mem_Icc.2 ⟨hT1, le_rfl⟩) hlong hr
  rw [hms] at h10
  have hIcc : Finset.Icc (t₁ + 1) T = Finset.Ioc t₁ T := by
    ext τ; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc] at h10
  have hmM : ∀ τ ∈ Finset.Ioc t₁ T, m τ (Sum.inr (C, 0)) ≤ M := by
    intro τ hτ
    have hτ' : τ ∈ Finset.Icc 1 T := by
      simp only [Finset.mem_Ioc, Finset.mem_Icc] at hτ ⊢; omega
    exact ((hresp.1.2.1 τ hτ').1 (Sum.inr (C, 0))).2
  have key := responsive_forces_M M ε μ c s ((1 - μ) * (M / (1 + ε))) hM0 hε hμ (by ring) hcs
    t₁ T hlt (fun τ => m τ (Sum.inr (C, 0))) hmM h10
  intro τ hτ
  rw [hIcc] at hτ
  exact key τ hτ
