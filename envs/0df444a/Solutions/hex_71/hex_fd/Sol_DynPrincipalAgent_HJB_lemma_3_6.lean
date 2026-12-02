-- Prove2me | solution 1 for DynPrincipalAgent.HJB.lemma_3_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:19:30.989934+00:00
-- url     : https://prove2.me/submissions/db74af92-e78d-4930-b33b-d752facc36a1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing
import Theorems.hex_39.hex_8c.Thm_DynPrincipalAgent_HJB_proposition_2_8
import Theorems.hex_ef.hex_77.Thm_DynPrincipalAgent_HJB_lemma_3_6_bounds

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

open DynPrincipalAgent.HJB in
theorem solution : ∀ (T : ℝ≥0) (C₀ Λ₀ Λ₁ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ),
      M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.Λ₁ = Λ₁ → M.Standing →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω),
      (∀ t ∈ Icc (0 : ℝ) M.T, BddAbove (Set.range fun θ : Θ => M.V0P S θ t)) ∧
      (∀ s ∈ Icc (0 : ℝ) M.T, ∀ t ∈ Icc (0 : ℝ) M.T,
        |M.u0bar S s - M.u0bar S t| ≤ C * Real.sqrt (M.ρ |s - t|)) ∧
      (∃ K : ℝ, ∀ t ∈ Icc (0 : ℝ) M.T, |M.u0bar S t| ≤ K) ∧
      M.u0bar S M.T = -M.cP M.T := by
  intro T C₀ Λ₀ Λ₁
  obtain ⟨C1, hC1, h28⟩ := proposition_2_8 T C₀ Λ₀
  obtain ⟨B, _, hb⟩ := lemma_3_6_bounds T C₀ Λ₀ Λ₁
  refine ⟨C1 + Real.sqrt (2 * |Λ₀|) + 1, by positivity, ?_⟩
  intro Θ _ M hT hC0 hΛ hΛ1 hM Ω _ S
  obtain ⟨_, hbdd, hK, hTv⟩ := hb M hT hC0 hΛ hΛ1 hM S
  refine ⟨hbdd, ?_, hK, hTv⟩
  intro s hs t ht
  set ρ := M.ρ |s - t| with hρ
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hM.a22.modulus.ge_self _ (abs_nonneg _))
  have hsq0 : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg _
  have h28' : ∀ θ : Θ, |M.V0P S θ s - M.V0P S θ t| ≤ C1 * Real.sqrt ρ := fun θ =>
    (h28 M hT hC0 hΛ hM.a22 hM.a31.a27 S θ).2 s hs t ht
  -- the supremum over types inherits the modulus
  have hsup : |(⨆ θ : Θ, M.V0P S θ s) - ⨆ θ : Θ, M.V0P S θ t| ≤ C1 * Real.sqrt ρ := by
    rcases isEmpty_or_nonempty Θ with hE | hN
    · simp only [Real.iSup_of_isEmpty, sub_self, abs_zero]; positivity
    · rw [abs_le]; constructor
      · have : (⨆ θ : Θ, M.V0P S θ t) ≤ (⨆ θ : Θ, M.V0P S θ s) + C1 * Real.sqrt ρ :=
          ciSup_le fun θ => by
            have h1 := (abs_le.1 (h28' θ)).1
            have h2 := le_ciSup (hbdd s hs) θ
            linarith
        linarith
      · have : (⨆ θ : Θ, M.V0P S θ s) ≤ (⨆ θ : Θ, M.V0P S θ t) + C1 * Real.sqrt ρ :=
          ciSup_le fun θ => by
            have h1 := (abs_le.1 (h28' θ)).2
            have h2 := le_ciSup (hbdd t ht) θ
            linarith
        linarith
  -- the principal's hiring cost: `|Δc^P| ≤ min(ρ, 2Λ₀) ≤ √(2Λ₀ ρ)`
  have hcP : |M.cP s - M.cP t| ≤ Real.sqrt (2 * |Λ₀|) * Real.sqrt ρ := by
    have h1 : |M.cP s - M.cP t| ≤ ρ := hM.a31.cP_unif s hs t ht
    have h2 : |M.cP s - M.cP t| ≤ 2 * |Λ₀| := by
      have a1 := hM.a31.cP_bdd s hs
      have a2 := hM.a31.cP_bdd t ht
      have a3 : M.Λ₀ ≤ |Λ₀| := by rw [hΛ]; exact le_abs_self _
      calc |M.cP s - M.cP t| ≤ |M.cP s| + |M.cP t| := abs_sub _ _
        _ ≤ 2 * |Λ₀| := by linarith
    rw [← Real.sqrt_mul (by positivity)]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    calc |M.cP s - M.cP t| ^ 2 = |M.cP s - M.cP t| * |M.cP s - M.cP t| := sq _
      _ ≤ (2 * |Λ₀|) * ρ := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
  unfold Model.u0bar
  calc |((⨆ θ : Θ, M.V0P S θ s) - M.cP s) - ((⨆ θ : Θ, M.V0P S θ t) - M.cP t)|
      = |((⨆ θ : Θ, M.V0P S θ s) - ⨆ θ : Θ, M.V0P S θ t) - (M.cP s - M.cP t)| := by ring_nf
    _ ≤ |(⨆ θ : Θ, M.V0P S θ s) - ⨆ θ : Θ, M.V0P S θ t| + |M.cP s - M.cP t| := abs_sub _ _
    _ ≤ C1 * Real.sqrt ρ + Real.sqrt (2 * |Λ₀|) * Real.sqrt ρ := add_le_add hsup hcP
    _ ≤ (C1 + Real.sqrt (2 * |Λ₀|) + 1) * Real.sqrt ρ := by nlinarith
