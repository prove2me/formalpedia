-- Prove2me | solution 1 for StationarityTest.corollary_A_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:46:15.9039+00:00
-- url     : https://prove2.me/submissions/7c6f51e3-140c-46f8-a3a8-3158e9644c73
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d3.hex_95.Def_StationarityTest_Geometry
import Definitions.hex_fb.hex_88.Def_StationarityTest_Lindbladian
import Theorems.hex_e9.hex_bf.Thm_StationarityTest_lemma_A_4

set_option autoImplicit false
set_option linter.unusedVariables false

open StationarityTest

theorem solution {n q k d : ℕ} (Γ : Finset (KLocal n q k)) (hdeg : DegreeLe Γ d)
    (h g : KLocal n q k → ℝ) (hh : ∀ γ ∈ Γ, |h γ| ≤ 1) (hg : ∀ γ ∈ Γ, |g γ| ≤ 1)
    {β : ℝ} (hβ : 0 < β) (i : Fin n) (a : PauliString n q) (ha : a ∈ singleSite i)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {η : ℝ} (hη0 : 0 ≤ η) (hη2 : η ≤ 2)
    (hclose : ∀ γ ∈ Γ, |h γ - g γ| ≤ η)
    (hout : ∀ γ ∈ Γ, γ ∉ clauseBall Γ (Sum.inl i) ℓ → h γ = g γ) :
    superNorm (fun O => adjointSO (lindblad (ham Γ h) β a.mat) O -
        adjointSO (lindblad (ham Γ g) β a.mat) O) ≤
      32 * β * d * η * ((clauseBall Γ (Sum.inl i) ℓ).card : ℝ) := by
  have hA4 := lemma_A_4 Γ hdeg h g hh hg hβ i a ha
  refine hA4.trans ?_
  set θ : ℝ := min 1 (8 * Real.exp 1 * β * d)⁻¹ with hθ
  have hθ0 : 0 ≤ θ := le_min zero_le_one (inv_nonneg.mpr (by positivity))
  have hdec : ∀ x : ℕ∞, expDecay θ x ≤ 1 := by
    intro x
    unfold expDecay
    split_ifs
    · norm_num
    · rw [Real.exp_le_one_iff]
      have : 0 ≤ θ * (x.toNat : ℝ) := mul_nonneg hθ0 (Nat.cast_nonneg _)
      linarith
  have hdec0 : ∀ x : ℕ∞, 0 ≤ expDecay θ x := by
    intro x; unfold expDecay; split_ifs
    · exact le_refl _
    · exact (Real.exp_pos _).le
  have hsum : ∑ γ ∈ Γ, |g γ - h γ| * expDecay θ (siteDist Γ i γ) ≤
      η * ((clauseBall Γ (Sum.inl i) ℓ).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Γ (fun γ => γ ∈ clauseBall Γ (Sum.inl i) ℓ)]
    have h2 : ∑ γ ∈ Γ.filter (fun γ => γ ∉ clauseBall Γ (Sum.inl i) ℓ),
        |g γ - h γ| * expDecay θ (siteDist Γ i γ) = 0 := by
      refine Finset.sum_eq_zero (fun γ hγ => ?_)
      rw [Finset.mem_filter] at hγ
      rw [hout γ hγ.1 hγ.2, sub_self, abs_zero, zero_mul]
    rw [h2, add_zero]
    have hsub : Γ.filter (fun γ => γ ∈ clauseBall Γ (Sum.inl i) ℓ) = clauseBall Γ (Sum.inl i) ℓ := by
      ext γ
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hγ
      unfold clauseBall at hγ
      exact (Finset.mem_filter.mp hγ).1
    rw [hsub]
    calc ∑ γ ∈ clauseBall Γ (Sum.inl i) ℓ, |g γ - h γ| * expDecay θ (siteDist Γ i γ)
        ≤ ∑ γ ∈ clauseBall Γ (Sum.inl i) ℓ, η := by
          refine Finset.sum_le_sum (fun γ hγ => ?_)
          have hγΓ : γ ∈ Γ := by unfold clauseBall at hγ; exact (Finset.mem_filter.mp hγ).1
          have h1 : |g γ - h γ| ≤ η := by rw [abs_sub_comm]; exact hclose γ hγΓ
          calc |g γ - h γ| * expDecay θ (siteDist Γ i γ) ≤ η * 1 :=
                mul_le_mul h1 (hdec _) (hdec0 _) hη0
            _ = η := mul_one η
      _ = η * ((clauseBall Γ (Sum.inl i) ℓ).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hc : 0 ≤ 32 * β * d := by positivity
  calc 32 * β * d * ∑ γ ∈ Γ, |g γ - h γ| * expDecay θ (siteDist Γ i γ)
      ≤ 32 * β * d * (η * ((clauseBall Γ (Sum.inl i) ℓ).card : ℝ)) := mul_le_mul_of_nonneg_left hsum hc
    _ = 32 * β * d * η * ((clauseBall Γ (Sum.inl i) ℓ).card : ℝ) := by ring
