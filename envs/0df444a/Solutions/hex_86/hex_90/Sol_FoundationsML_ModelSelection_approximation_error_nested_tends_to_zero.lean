-- Prove2me | solution 1 for FoundationsML.ModelSelection.approximation_error_nested_tends_to_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:23:40.47061+00:00
-- url     : https://prove2.me/submissions/7e80b4fb-12e0-41fd-99ad-c52d0e6915a4

import Mathlib
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Theorems.hex_65.hex_e6.Thm_FoundationsML_ModelSelection_bayes_score_optimal

open MeasureTheory Filter Topology FoundationsML.ModelSelection

theorem solution {X : Type*} [MeasurableSpace X] (DX : Measure X) [IsProbabilityMeasure DX]
    (η : X → ℝ) (hη_meas : Measurable η) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (Hk : ℕ → Set (X → ℝ)) (hNested : ∀ k, Hk k ⊆ Hk (k + 1)) (hne : (Hk 0).Nonempty)
    (hmeas : ∀ k, ∀ g ∈ Hk k, Measurable g)
    (hdense : ∀ ε > 0, ∃ k, ∃ h ∈ Hk k,
      ScoringRisk DX η h < ScoringRisk DX η (BayesScore η) + ε) :
    Antitone (fun k => sInf (ScoringRisk DX η '' Hk k) - ScoringRisk DX η (BayesScore η)) ∧
      (∀ k, 0 ≤ sInf (ScoringRisk DX η '' Hk k) - ScoringRisk DX η (BayesScore η)) ∧
      Tendsto (fun k => sInf (ScoringRisk DX η '' Hk k) - ScoringRisk DX η (BayesScore η))
        atTop (𝓝 0) := by
  set Rs := ScoringRisk DX η (BayesScore η) with hRs
  have hopt := (bayes_score_optimal DX η hη_meas hη).2
  have hmono : Monotone Hk := monotone_nat_of_le_succ hNested
  have hneK : ∀ k, (Hk k).Nonempty := fun k => hne.mono (hmono (Nat.zero_le k))
  have hbdd : ∀ k, BddBelow (ScoringRisk DX η '' Hk k) := by
    intro k
    refine ⟨Rs, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact hopt g (hmeas k g hg)
  have hlow : ∀ k, Rs ≤ sInf (ScoringRisk DX η '' Hk k) := by
    intro k
    refine le_csInf ((hneK k).image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    exact hopt g (hmeas k g hg)
  refine ⟨?_, fun k => by linarith [hlow k], ?_⟩
  · intro i j hij
    have : sInf (ScoringRisk DX η '' Hk j) ≤ sInf (ScoringRisk DX η '' Hk i) :=
      csInf_le_csInf (hbdd j) ((hneK i).image _) (Set.image_mono (hmono hij))
    simp only
    linarith
  · rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun k => by linarith [hlow k], fun b hb => ?_⟩
    obtain ⟨K, h, hh, hlt⟩ := hdense b hb
    filter_upwards [eventually_ge_atTop K] with k hk
    have : sInf (ScoringRisk DX η '' Hk k) ≤ ScoringRisk DX η h :=
      csInf_le (hbdd k) ⟨h, hmono hk hh, rfl⟩
    linarith
