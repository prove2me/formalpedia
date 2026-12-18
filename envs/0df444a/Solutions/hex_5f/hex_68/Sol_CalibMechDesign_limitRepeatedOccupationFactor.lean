-- Prove2me | solution 1 for CalibMechDesign.limitRepeatedOccupationFactor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:35:17.559828+00:00
-- url     : https://prove2.me/submissions/ac5e1925-33af-4886-9494-4426ef0b3072

import Theorems.hex_54.hex_20.Thm_CalibMechDesign_repeatedOccupationFactor
open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open Filter Topology

theorem solution {Ω E Θ M A : Type*} [Fintype Ω] [Fintype E] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace M] [DiscreteMeasurableSpace M]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure (Ω × E)) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : M → Ω × E → A → ℝ) (hφ : ∀ m s, φ m s ∈ stdSimplex ℝ A)
    (st : AgentStrategy Θ M A) (hs : IsRepStrategy st) 
    (ν : A → Θ → M → Ω × E → ℝ)
    (hν : ∀ a θ m s, Tendsto (fun T => occupationMsg ρ f a0 (repeatedAsDyn φ) st T a θ m s) atTop (𝓝 (ν a θ m s))) :
    ∃ b : (Ω × E) → Θ → M → ℝ, (∀ s θ, b s θ ∈ stdSimplex ℝ M) ∧
      (∀ s s', (∀ m, φ m s = φ m s') → b s = b s') ∧
      ∀ a θ m s, ν a θ m s = (ρ {s}).toReal * f θ * b s θ m * φ m s a := by
  classical
  choose B hB hE _ hF using fun n : ℕ => repeatedOccupationFactor ρ f hf a0 φ hφ st hs (n+1) (Nat.zero_lt_succ n)
  let seq (n : ℕ) (s : Ω × E) (θ : Θ) : Belief M := ⟨B n s θ,hB n s θ⟩
  obtain ⟨b,k,hk,hl⟩ := CompactSpace.tendsto_subseq seq
  have hc (s θ m) : Tendsto (fun n => B (k n) s θ m) atTop (𝓝 ((b s θ).val m)) :=
    (continuous_apply m).continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hl s)) θ))
  refine ⟨fun s θ => (b s θ).val,fun s θ => (b s θ).property,?_,?_⟩
  · intro s s' he; funext θ m
    apply tendsto_nhds_unique (hc s θ m)
    simpa only [fun n => hE n s s' he] using hc s' θ m
  · intro a θ m s
    have ht : Tendsto (fun n => k n + 1) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_succ (k n)) hk.tendsto_atTop
    apply tendsto_nhds_unique ((hν a θ m s).comp ht)
    simpa only [Function.comp_def,hF] using (show Tendsto (fun n => (ρ {s}).toReal * f θ * B (k n) s θ m * φ m s a) atTop _ from ((tendsto_const_nhds.mul (hc s θ m)).mul tendsto_const_nhds))
