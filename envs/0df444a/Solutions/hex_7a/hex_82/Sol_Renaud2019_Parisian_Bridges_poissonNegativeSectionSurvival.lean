-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.poissonNegativeSectionSurvival
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:53:12.667081+00:00
-- url     : https://prove2.me/submissions/b950d2eb-4f81-48be-ab9e-94f52f70f5f7

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem solution {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (Q : Measure Ξ) (p : ℝ) (T : ℕ → Ξ → ℝ≥0)
    (hT : IsPoissonClock Q p T)
    (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hU : Measurable (fun t : ℝ≥0 => U t ω)) (s : ℝ≥0) :
    Q {η | (s : ℝ≥0∞) < poissonRuin U T ω η} =
      ENNReal.ofReal (Real.exp (-p*(negativeOccupation U s ω).toReal)) := by
  let A := {t : ℝ | 0 < t ∧ t ≤ (s : ℝ) ∧ U t.toNNReal ω < 0}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_id).inter
    ((measurableSet_le measurable_id measurable_const).inter
      (measurableSet_lt (hU.comp measurable_real_toNNReal) measurable_const))
  have hs : A ⊆ Ioi 0 := fun _ h => h.1
  have hAf : volume A < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (show A ⊆ Ioc (0 : ℝ) s from ?_)) ?_
    · exact fun _ h => ⟨h.1, h.2.1⟩
    · simp [Real.volume_Ioc]
  have hEq : {η | (s : ℝ≥0∞) < poissonRuin U T ω η} =
      {η | ∀ n, (T n η : ℝ) ∉ A} := by
    ext η
    let B (n : ℕ) := U (T n η) ω < 0
    have hpos (n : ℕ) : 0 < T n η := (hT.2.2.1 η).1.trans_le
      ((hT.2.2.1 η).2.1.monotone (Nat.zero_le n))
    have hc (n : ℕ) : (T n η : ℝ) ∈ A ↔ T n η ≤ s ∧ B n := by
      change ((0 : ℝ) < (T n η : ℝ) ∧ (T n η : ℝ) ≤ s ∧ U (T n η : ℝ).toNNReal ω < 0) ↔ _
      simp [hpos n, B]
    change ((s : ℝ≥0∞) < poissonRuin U T ω η) ↔ ∀ n, (T n η : ℝ) ∉ A
    constructor
    · intro h n hn
      obtain ⟨hsn, hbn⟩ := (hc n).1 hn
      apply (not_lt_of_ge ?_) h
      unfold poissonRuin
      exact (iInf_le_of_le n (iInf_le_of_le hbn le_rfl)).trans (by exact_mod_cast hsn)
    · intro h
      classical
      by_cases hB : ∃ n, B n
      · let n := Nat.find hB
        have hn : B n := Nat.find_spec hB
        have hsn : s < T n η := lt_of_not_ge (fun hh => h n ((hc n).2 ⟨hh, hn⟩))
        refine (show (s : ℝ≥0∞) < (T n η : ℝ≥0∞) by exact_mod_cast hsn).trans_le ?_
        unfold poissonRuin
        exact le_iInf (fun i => le_iInf (fun hi => by
          exact_mod_cast (hT.2.2.1 η).2.1.monotone (Nat.find_min' hB hi)))
      · have hz : poissonRuin U T ω η = ⊤ := by
          apply top_unique
          unfold poissonRuin
          exact le_iInf (fun n => le_iInf (fun hn => False.elim (hB ⟨n, hn⟩)))
        rw [hz]
        exact ENNReal.coe_lt_top
  rw [hEq]
  exact hT.2.2.2 A hA hs hAf
