-- Prove2me | solution 1 for AutobidInapprox.thm49_clause_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:37:08.519073+00:00
-- url     : https://prove2.me/submissions/1aed358c-6a7b-4cb1-bba2-9c443023fa3f

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_88.hex_41.Thm_AutobidInapprox_thm49_clause_forced_M
import Theorems.hex_3b.hex_5e.Thm_AutobidInapprox_thm49_incumbent_ros
import Theorems.hex_14.hex_75.Thm_AutobidInapprox_incumbent_tail_bound

noncomputable section
open Classical
open AutobidInapprox

theorem solution (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε α β μ c s : ℝ) (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε)
    (hεM : 1 + ε < M) (hμ0 : 0 ≤ μ) (hμ : μ < 1) (hα : 0 ≤ α) (hs : 0 < s)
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
    ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ (Sum.inr (C, 0)) (Sum.inr (C, 1))) ≤ (μ * t₁ + β * T) / ε ∧
      (μ = ε ^ 2 → β ≤ ε ^ 2 →
        ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ (Sum.inr (C, 0)) (Sum.inr (C, 1))) ≤ 2 * ε * T) := by
  have hM0 : 0 < M := by linarith
  have ht₁T : t₁ ≤ T := (Finset.mem_Icc.1 ht₁).2
  have hforced := thm49_clause_forced_M d L ι cl η M K ε α β μ c s hη hK hε hεM hμ hα hs hcs T m x
    hresp h3 C t₁ ht₁ hlong hr
  have hros := thm49_incumbent_ros d L ι cl η M K ε α β μ hη hK hε hεM hμ0 T m x hresp C t₁ ht₁T
  have hx : ∀ τ ∈ Finset.Icc (t₁ + 1) T, x τ (Sum.inr (C, 0)) (Sum.inr (C, 1)) ≤ 1 := by
    intro τ hτ
    have hτ' : τ ∈ Finset.Icc 1 T := by
      simp only [Finset.mem_Icc] at hτ ⊢; omega
    exact ((hresp.1.2.1 τ hτ').2.1 _ _).2
  have hm : ∀ τ ∈ Finset.Icc (t₁ + 1) T, M ≤ m τ (Sum.inr (C, 0)) := fun τ hτ =>
    (hforced τ hτ).ge
  obtain ⟨h1, h2⟩ := incumbent_tail_bound ε μ β M hε hM0 T t₁
    (fun τ => x τ (Sum.inr (C, 0)) (Sum.inr (C, 1))) (fun τ => m τ (Sum.inr (C, 0))) hx hm hros
  exact ⟨h1, fun hμε hβε => h2 hμε hβε ht₁T⟩
