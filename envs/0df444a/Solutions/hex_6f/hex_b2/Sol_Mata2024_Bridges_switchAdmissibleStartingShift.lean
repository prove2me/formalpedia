-- Prove2me | solution 1 for Mata2024.Bridges.switchAdmissibleStartingShift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:44:55.302799+00:00
-- url     : https://prove2.me/submissions/aad90979-12e8-4c89-973d-e65e78332989

import Theorems.hex_80.hex_b9.Thm_Mata2024_Bridges_switchInitialCashShift
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (i : E) [IsProbabilityMeasure (S.Pmap i)]
    (x y : ℝ) (hxy : x ≤ y) :
    let δ := y-x
    (∀ π : Policy Ω, switchAdmissible S i x π →
      let ρ : Policy Ω := ⟨fun t ω => π.L t ω+δ,π.R⟩
      switchAdmissible S i y ρ ∧ switchNPV S i ρ.L = switchNPV S i π.L+ENNReal.ofReal δ) ∧
    (∀ π : Policy Ω, switchAdmissible S i y π →
      let ρ : Policy Ω := ⟨π.L,fun t ω => π.R t ω+δ⟩
      switchAdmissible S i x ρ ∧ switchNPV S i ρ.R = switchNPV S i π.R+ENNReal.ofReal δ) := by
  dsimp only
  let δ := y-x
  have hδ : 0 ≤ δ := sub_nonneg.mpr hxy
  constructor
  · intro π hπ
    let ρ : Policy Ω := ⟨fun t ω => π.L t ω+δ,π.R⟩
    change switchAdmissible S i y ρ ∧ switchNPV S i ρ.L = switchNPV S i π.L+ENNReal.ofReal δ
    have hL : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => π.L t ω) ∧ 0 ≤ π.L 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => π.L s ω) (Ici t) t :=
      hπ.1.2.2.mono (fun _ hw => ⟨hw.1,hw.2.2.1,hw.2.2.2.2.1⟩)
    refine ⟨⟨⟨fun t => (hπ.1.1 t).add measurable_const,hπ.1.2.1,?_⟩,?_,hπ.2.2⟩,
      Mata2024.Bridges.switchInitialCashShift S i π.L hL δ hδ⟩
    · filter_upwards [hπ.1.2.2] with ω ho
      exact ⟨ho.1.add_const _,ho.2.1,add_nonneg ho.2.2.1 hδ,ho.2.2.2.1,
        fun t => (ho.2.2.2.2.1 t).add continuousWithinAt_const,ho.2.2.2.2.2⟩
    · filter_upwards [hπ.2.1] with ω ho
      intro t
      have ht := ho t
      unfold switchReserve at ht
      dsimp [switchReserve,ρ,δ]
      linarith
  · intro π hπ
    let ρ : Policy Ω := ⟨π.L,fun t ω => π.R t ω+δ⟩
    change switchAdmissible S i x ρ ∧ switchNPV S i ρ.R = switchNPV S i π.R+ENNReal.ofReal δ
    have hR : ∀ᵐ ω ∂S.Pmap i, Monotone (fun t => π.R t ω) ∧ 0 ≤ π.R 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => π.R s ω) (Ici t) t :=
      hπ.1.2.2.mono (fun _ hw => ⟨hw.2.1,hw.2.2.2.1,hw.2.2.2.2.2⟩)
    have hC := Mata2024.Bridges.switchInitialCashShift S i π.R hR δ hδ
    refine ⟨⟨⟨hπ.1.1,fun t => (hπ.1.2.1 t).add measurable_const,?_⟩,?_,?_⟩,hC⟩
    · filter_upwards [hπ.1.2.2] with ω ho
      exact ⟨ho.1,ho.2.1.add_const _,ho.2.2.1,add_nonneg ho.2.2.2.1 hδ,
        ho.2.2.2.2.1,fun t => (ho.2.2.2.2.2 t).add continuousWithinAt_const⟩
    · filter_upwards [hπ.2.1] with ω ho
      intro t
      have ht := ho t
      unfold switchReserve at ht
      dsimp [switchReserve,ρ,δ]
      linarith
    · change switchNPV S i (fun t ω => π.R t ω+δ) < ⊤
      rw [hC]
      exact ENNReal.add_lt_top.mpr ⟨hπ.2.2,ENNReal.ofReal_lt_top⟩
