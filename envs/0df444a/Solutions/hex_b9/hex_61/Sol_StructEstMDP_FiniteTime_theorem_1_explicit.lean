-- Prove2me | solution 1 for StructEstMDP.FiniteTime.theorem_1_explicit
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:52:56.800156+00:00
-- url     : https://prove2.me/submissions/f84042bb-9966-489d-b22b-f75dada62bc1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting
import Theorems.hex_af.hex_90.Thm_StructEstMDP_FiniteTime_lemma_5
import Theorems.hex_43.hex_d0.Thm_StructEstMDP_FiniteTime_display_35
import Theorems.hex_2c.hex_ef.Thm_StructEstMDP_FiniteTime_display_after_44
import Theorems.hex_28.hex_d1.Thm_StructEstMDP_FiniteTime_display_p24
import Theorems.hex_1b.hex_f9.Thm_StructEstMDP_FiniteTime_trackingError_integrable

open FoundationsML.ReinforcementLearning MeasureTheory StructEstMDP.FiniteTime

theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hρ : IsDist ρ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (h2 : Assumption2 P) :
    ∃ Cd : ℝ, 0 < Cd ∧
      ∀ (p : ℕ) (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Cr Lr Lg : ℝ),
        Assumption1 r Cr → Assumption3 r Lr Lg →
      ∀ (m : ℕ) (D : Fin m → Traj S A), 0 < m →
      ∀ (θ₀ : EuclideanSpace ℝ (Fin p)) (π₀ : S → A → ℝ) (K : ℕ), 1 ≤ K →
      ∀ (α₀ σ ε : ℝ), 0 < α₀ → 0 < σ → σ < 1 → 0 ≤ ε →
      ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (ℱ : Filtration ℕ mΩ)
        (θ : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (π Qhat : ℕ → Ω → S → A → ℝ)
        (τE τA : ℕ → Ω → Traj S A),
        IsMLIRLRun P γ ρ r D Pr ℱ (α₀ / (K : ℝ) ^ σ) ε θ₀ π₀ θ π Qhat τE τA →
        let α := α₀ / (K : ℝ) ^ σ
        let Lq := Lr / (1 - γ)
        let Lc := 2 * Lq * Lr * Cd * Real.sqrt (Fintype.card S * Fintype.card A) / (1 - γ) +
          2 * Lg / (1 - γ)
        let C1 := 4 * Cd * Lq ^ 2 * Real.sqrt (Fintype.card S * Fintype.card A)
        let C0 := supNorm (softQ P γ r θ₀ π₀ - optQ P γ r θ₀)
        let B := C0 / (K * (1 - γ)) + 2 * γ * ε / (1 - γ) ^ 2 + 4 * Lq ^ 2 / (1 - γ) * α
        (∀ ω, (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
            supNorm (fun s a => Real.log (π (k + 1) ω s a) -
              Real.log (optPolicy P γ r (θ k ω) s a)) ≤ 2 * ε + 2 * B) ∧
        (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, ∫ ω, ‖gradient (Lhat P γ ρ r D) (θ k ω)‖ ^ 2 ∂Pr ≤
          2 * Lc * Lq ^ 2 * α + C1 * (B + ε) +
            (∫ ω, (Lhat P γ ρ r D (θ K ω) - Lhat P γ ρ r D θ₀) ∂Pr) / (K * α) := by
  obtain ⟨Cd, hCd0, hCd⟩ := lemma_5 P ρ γ hP hρ hγ0 hγ1 h2
  refine ⟨Cd, hCd0, ?_⟩
  intro p r Cr Lr Lg h1 h3 m D hm θ₀ π₀ K hK α₀ σ ε hα₀ hσ0 hσ1 hε Ω mΩ Pr _ ℱ θ π Qhat τE τA hrun
  intro α Lq Lc C1 C0 B
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hα : 0 < α := div_pos hα₀ (Real.rpow_pos_of_pos hKpos σ)
  have hsymm : ∀ f g : S → A → ℝ, supNorm (f - g) = supNorm (g - f) := by
    intro f g
    unfold supNorm
    congr 1
    funext x
    simp only [Pi.sub_apply]
    exact abs_sub_comm _ _
  -- the averaged tracking bound (display after (44)), pointwise
  have hAvg : ∀ ω, (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
      supNorm (softQ P γ r (θ k ω) (π k ω) - optQ P γ r (θ k ω)) ≤ B := by
    intro ω
    exact display_after_44 P ρ γ hP hγ0 hγ1 r Lr Lg h3 D Pr ℱ α ε hα.le θ₀ π₀ θ π Qhat τE τA
      hrun K hK ω
  refine ⟨?_, ?_⟩
  · intro ω
    have hk : ∀ k ∈ Finset.range K,
        supNorm (fun s a => Real.log (π (k + 1) ω s a) -
          Real.log (optPolicy P γ r (θ k ω) s a)) ≤
          2 * ε + 2 * supNorm (softQ P γ r (θ k ω) (π k ω) - optQ P γ r (θ k ω)) := by
      intro k _
      have h35 := display_35 P γ r (θ k ω) (Qhat k ω) (softQ P γ r (θ k ω) (π k ω)) ε
        (hrun.policy_eval k ω)
      rw [hrun.policy_improve k ω]
      exact h35.1.trans h35.2
    have hsum := Finset.sum_le_sum hk
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum] at hsum
    have := hAvg ω
    have hK1 : (1 / (K : ℝ)) * (K • (2 * ε)) = 2 * ε := by
      rw [nsmul_eq_mul]; field_simp
    calc (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
          supNorm (fun s a => Real.log (π (k + 1) ω s a) -
            Real.log (optPolicy P γ r (θ k ω) s a))
        ≤ (1 / (K : ℝ)) * (K • (2 * ε) + 2 * ∑ k ∈ Finset.range K,
            supNorm (softQ P γ r (θ k ω) (π k ω) - optQ P γ r (θ k ω))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * ε + 2 * ((1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
            supNorm (softQ P γ r (θ k ω) (π k ω) - optQ P γ r (θ k ω))) := by
          rw [mul_add, hK1]; ring
      _ ≤ 2 * ε + 2 * B := by linarith
  · have h24 := display_p24 P ρ γ hP hρ hγ0 hγ1 r Cr Lr Lg h1 h3 D hm Cd hCd0 hCd Pr ℱ α ε hα
      θ₀ π₀ θ π Qhat τE τA hrun K hK
    simp only at h24
    have hint : ∀ k, Integrable
        (fun ω => supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω))) Pr :=
      fun k => trackingError_integrable P ρ γ hP hγ0 hγ1 r Cr Lr Lg h1 h3 D Pr ℱ α ε θ₀ π₀
        θ π Qhat τE τA hrun k
    have hC1 : 0 ≤ C1 := by
      have := Real.sqrt_nonneg (Fintype.card S * Fintype.card A : ℝ)
      positivity
    have hmid : C1 / K * ∑ k ∈ Finset.range K,
        ∫ ω, (supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) + ε) ∂Pr ≤
        C1 * (B + ε) := by
      have hint' : ∀ k, Integrable
          (fun ω => supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) + ε) Pr :=
        fun k => (hint k).add (integrable_const ε)
      rw [← integral_finsetSum _ (fun k _ => hint' k)]
      have hpt : ∀ ω, (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
          (supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) + ε) ≤ B + ε := by
        intro ω
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]
        have := hAvg ω
        simp only [hsymm (optQ P γ r _)] 
        have hK1 : (1 / (K : ℝ)) * (K * ε) = ε := by field_simp
        linarith
      have hint2 : Integrable (fun ω => ∑ k ∈ Finset.range K,
          (supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) + ε)) Pr :=
        integrable_finsetSum _ (fun k _ => hint' k)
      have hle : ∫ ω, ∑ k ∈ Finset.range K,
          (supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) + ε) ∂Pr ≤
          ∫ _ω, (K : ℝ) * (B + ε) ∂Pr := by
        refine integral_mono hint2 (integrable_const _) (fun ω => ?_)
        have := hpt ω
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hKpos] at this
        linarith
      rw [integral_const, probReal_univ, one_smul] at hle
      calc C1 / K * ∫ ω, ∑ k ∈ Finset.range K,
            (supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) + ε) ∂Pr
          ≤ C1 / K * ((K : ℝ) * (B + ε)) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = C1 * (B + ε) := by field_simp
    have hlast : ∫ ω, (Lhat P γ ρ r D (θ K ω) - Lhat P γ ρ r D (θ 0 ω)) / (K * α) ∂Pr =
        (∫ ω, (Lhat P γ ρ r D (θ K ω) - Lhat P γ ρ r D θ₀) ∂Pr) / (K * α) := by
      rw [integral_div]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [hrun.init_theta ω]
    rw [hlast] at h24
    linarith
