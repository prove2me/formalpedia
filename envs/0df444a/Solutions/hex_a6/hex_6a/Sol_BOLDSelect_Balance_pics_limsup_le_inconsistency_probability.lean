-- Prove2me | solution 1 for BOLDSelect.Balance.pics_limsup_le_inconsistency_probability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T21:26:56.497352+00:00
-- url     : https://prove2.me/submissions/928297c2-b598-46b2-b095-baf72a36c8ec

import Theorems.hex_12.hex_ac.Thm_BOLDSelect_Balance_pics_on_consistency_event_tendsto_zero

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (W : Fin M → ℕ → Ω → ℝ) (hWm : ∀ x k, Measurable (W x k))
    (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n)) (θ0 : Fin M → ℝ)
    (μ : Fin M → ℝ) (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hlln : ∀ᵐ ω ∂P, ∀ x : Fin M,
      Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, W x j ω) / (k : ℝ)) atTop (𝓝 (μ x))) :
    limsup (fun n => P {ω | xstar ∉
      argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)}) atTop ≤
      P {ω | ¬ ∀ x : Fin M, Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop} := by
  have h := pics_on_consistency_event_tendsto_zero P W hWm X hXm θ0 μ xstar hxstar hlln
  set C : Set Ω := {ω | ∀ x : Fin M,
    Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop} with hC
  set E : ℕ → Set Ω := fun n => {ω | xstar ∉
    argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)} with hE
  have hD : {ω | ¬ ∀ x : Fin M,
      Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop} = Cᶜ := rfl
  rw [hD]
  have hle : ∀ n, P (E n) ≤ P (E n ∩ C) + P Cᶜ := fun n => by
    calc P (E n) ≤ P (E n ∩ C) + P (E n \ C) := measure_le_inter_add_sdiff _ _ _
      _ ≤ P (E n ∩ C) + P Cᶜ := add_le_add le_rfl (measure_mono (fun ω hω => hω.2))
  have ht : Tendsto (fun n => P (E n ∩ C) + P Cᶜ) atTop (𝓝 (P Cᶜ)) := by
    simpa using h.add_const (P Cᶜ)
  calc limsup (fun n => P (E n)) atTop
      ≤ limsup (fun n => P (E n ∩ C) + P Cᶜ) atTop :=
        limsup_le_limsup (Eventually.of_forall hle)
    _ = P Cᶜ := ht.limsup_eq
