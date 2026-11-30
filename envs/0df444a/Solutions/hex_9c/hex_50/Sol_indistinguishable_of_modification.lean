-- Prove2me | solution 1 for indistinguishable_of_modification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:18:12.147755+00:00
-- url     : https://prove2.me/submissions/649fde21-1805-4105-b818-dd8ed8bf9c10

import Theorems.hex_37.hex_27.Thm_modification_of_indistinguishable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef



open MeasureTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : T → Ω → E}

open TopologicalSpace in
theorem solution [TopologicalSpace E] [TopologicalSpace T]
    [SeparableSpace T] [T2Space E]
    (hX : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (hY : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (h : ∀ t, X t =ᵐ[P] Y t) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  let ⟨D, D_countable, D_dense⟩ := ‹SeparableSpace T›
  have eq (ht : ∀ t ∈ D, X t =ᵐ[P] Y t) : ∀ᵐ ω ∂P, ∀ t ∈ D, X t ω = Y t ω :=
    (ae_ball_iff D_countable).mpr ht
  filter_upwards [hX, hY, eq (fun t ht ↦ h t)] with ω hX hY h t
  change (fun t ↦ X t ω) t = (fun t ↦ Y t ω) t
  rw [Continuous.ext_on D_dense hX hY h]
