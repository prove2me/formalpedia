-- Prove2me | solution 1 for AutobidInapprox.thm49_welfare_gap_any_c
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:22:52.153847+00:00
-- url     : https://prove2.me/submissions/b245164c-8a65-4223-981a-522ac6604cac

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_63.hex_05.Thm_AutobidInapprox_thm49_completeness_any_c
import Theorems.hex_ed.hex_b9.Thm_AutobidInapprox_thm49_soundness_params

noncomputable section
open Classical
open AutobidInapprox

theorem solution (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (hd : 1 ≤ d) (hS : 2 ≤ Fintype.card L) (hC : 1 ≤ Fintype.card ι)
    (cl : ι → Finset (Fin d × L)) (ε α γ : ℝ) (hε : 0 < ε) (hε3 : ε < 1 / 3) (hα : 0 ≤ α)
    (M lam K η β μ : ℝ) (hM : M = 1 / ε) (hlam : lam = 2 * d / ε)
    (hK : K = lam * M * (Fintype.card L - 1) / ε)
    (hη : η = ε * Fintype.card ι / (d * (Fintype.card L * M + K)))
    (hβ : β = min (ε ^ 2) (η * M)) (hμ : μ = ε ^ 2) (T : ℕ) (hT : 1 ≤ T) :
    ((∃ z : Fin d → L, ∀ C, ∃ p ∈ cl C, z p.1 = p.2) →
      ∃ (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
        (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ),
        (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x ∧
        (∀ c : ℝ, 0 < c → ∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T,
          ∀ t₂ ∈ Finset.Icc 1 T, α * (T : ℝ) < (t₂ : ℝ) - t₁ →
          (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
            ENNReal.ofReal (1 + s') ≤ (wcspInstance d L ι cl η M K ε).ratio m x i τ) →
          min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
            (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i) ∧
        2 * Fintype.card ι ≤ (wcspInstance d L ι cl η M K ε).seqWelfare T x) ∧
    (∀ c s : ℝ, 0 < c → c * ε ≤ 1 → 1 + c * s = (1 + ε) / (1 - ε ^ 2) →
      (∀ z : Fin d → L,
        ((Finset.univ.filter (fun C => ∃ p ∈ cl C, z p.1 = p.2)).card : ℝ) ≤
          γ * Fintype.card ι) →
      ∀ (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
        (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ),
        (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x →
        (∀ s' : ℝ, 0 < s' → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
          α * (T : ℝ) < (t₂ : ℝ) - t₁ →
          (∀ τ ∈ Finset.Icc t₁ (t₂ - 1),
            ENNReal.ofReal (1 + s') ≤ (wcspInstance d L ι cl η M K ε).ratio m x i τ) →
          min M ((1 + c * s') * (wcspInstance d L ι cl η M K ε).msafe μ i) ≤
            (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, m τ i) →
        (wcspInstance d L ι cl η M K ε).seqWelfare T x ≤
          Fintype.card ι * (1 + γ + (4 * ε + ε * (1 + ε) + 2 * ε / (c * (1 - ε)) + α +
            1 / (T : ℝ) + s + 3 * ε * (1 + s)))) := by
  have hε2 : ε < 1 / 2 := by linarith
  have hεr : (0:ℝ) < 1 - ε := by linarith
  have hM0 : 0 < M := by rw [hM]; positivity
  have hdr : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hLr : (2:ℝ) ≤ Fintype.card L := by exact_mod_cast hS
  have hCr : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast hC
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hK0 : 0 < K := by
    rw [hK]; apply div_pos _ hε; apply mul_pos (mul_pos hlam0 hM0); linarith
  have hden : 0 < (d:ℝ) * (Fintype.card L * M + K) := by positivity
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηd : η * (d * (Fintype.card L * M + K)) = ε * Fintype.card ι := by
    rw [hη]; field_simp
  have hMε : M * ε = 1 := by rw [hM]; field_simp
  have hM3 : 3 < M := by
    rw [hM, lt_div_iff₀ hε]; linarith
  have hMe : 1 + ε ≤ M * (1 - ε) := by
    have : M * (1 - ε) = M - 1 := by rw [mul_sub, mul_one, hMε]
    rw [this]; linarith
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz⟩
    have hβ0 : 0 ≤ β := by rw [hβ]; exact le_min (by positivity) (by positivity)
    have hμ1 : μ < 1 := by rw [hμ]; nlinarith
    obtain ⟨m, x, hr, h3, hw⟩ := thm49_completeness_any_c d L ι hS cl η M K ε α β μ hη0 hK0 hε
      (by linarith) hMe (by rw [hμ]; positivity) hμ1 hα hβ0 z T hT
    refine ⟨m, x, hr, h3, ?_⟩
    have hfull : (Finset.univ.filter (fun C => ∃ p ∈ cl C, z p.1 = p.2)) = Finset.univ := by
      ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hz C
    rw [hfull, Finset.card_univ, hηd] at hw
    have hD : 0 < M - 1 - ε := by linarith
    have hδ : ε * M / (M - 1 - ε) ≤ 2 * ε := by
      rw [div_le_iff₀ hD]
      have h1 : ε * M = 1 := by linarith
      have h2 : 2 * ε * (M - 1 - ε) = 2 - 2 * ε - 2 * ε ^ 2 := by
        have : 2 * ε * (M - 1 - ε) = 2 * (M * ε) - 2 * ε - 2 * ε ^ 2 := by ring
        rw [this, hMε]; ring
      rw [h1, h2]; nlinarith
    have : (1 - ε * M / (M - 1 - ε)) * (Fintype.card ι : ℝ) ≥ (1 - 2 * ε) * Fintype.card ι := by
      apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
    nlinarith
  · intro c s hc hcε hcs hno m x hr h3
    obtain ⟨z, hz⟩ := thm49_soundness_params d L ι hd hS hC cl ε c s α hε hε2 hc hcε hcs hα
      M lam K η β μ hM hlam hK hη hβ hμ T m x hr h3
    have := hno z
    nlinarith
