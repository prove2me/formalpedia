-- Prove2me | solution 1 for ExPostPrivacy.lemma_6_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T04:28:56.908452+00:00
-- url     : https://prove2.me/submissions/152d9a17-9c43-4e45-878e-dd71a8c71d7c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_cf.hex_f8.Thm_ExPostPrivacy_eq_4_filter
import Theorems.hex_58.hex_21.Thm_ExPostPrivacy_conversion
import Definitions.hex_e9.hex_87.Def_ExPostPrivacy_Filters

open MeasureTheory ProbabilityTheory PrivInfoHier.Main
open scoped ENNReal NNReal
open ExPostPrivacy

theorem solution {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (adj : X → X → Prop)
    (P : Process X R Y) (A : RequestStrategy R Y) (c : Charge R Y)
    (ρ β : ℝ) (hr : 0 < ρ) (hb : 0 < β) (hb' : β < 1)
    (hs : ∀ x x', adj x x' → ∀ n w, allowed (brownGate c ρ) n w →
      let h := context n w
      let M := (P.rule n h).law
      ∃ u, BNR (M x) (M x') (c.val n h) u ∧ paid c n w + u ≤ ρ) :
    let M := output P A (brownGate c ρ)
    (∀ x, IsProbabilityMeasure (M x)) ∧
    ContinualCounting.IsApproxDP adj M (ρ + 2 * Real.sqrt (ρ * Real.log (1/β))) β := by
  let z : Rate R Y := ⟨fun _ _ => 0, fun _ => measurable_const, fun _ _ => le_rfl⟩
  have hg : mixedGate c z ρ 0 = brownGate c ρ := by
    funext n w
    simp [mixedGate, quote, z]
  have fit : ∀ x x', adj x x' → Fits P x x' c z z ρ 0 := by
    intro x x' ha
    refine ⟨P, ?_⟩
    intro n w hw
    rw [hg] at hw
    exact Or.inr ⟨rfl,rfl,hs x x' ha n w hw⟩
  have hh := eq_4_filter adj P A c z z ρ 0 β hr le_rfl hb hb' fit
  dsimp only at hh
  rw [hg] at hh
  refine ⟨hh.1, ?_⟩
  simpa only [zero_add,convert] using
    conversion adj _ hh.1 ρ 0 β hr.le le_rfl hb hb' (hh.2.1 zero_le_one)
