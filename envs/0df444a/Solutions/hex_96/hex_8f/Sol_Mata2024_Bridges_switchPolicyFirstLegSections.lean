-- Prove2me | solution 1 for Mata2024.Bridges.switchPolicyFirstLegSections
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:59:14.659481+00:00
-- url     : https://prove2.me/submissions/3aaa788c-2fd6-4ca1-b808-00d10eccf9a6

import Theorems.hex_24.hex_c8.Thm_Mata2024_Bridges_switchAdaptedPolicyPrefixVersions
import Theorems.hex_4b.hex_e4.Thm_Mata2024_Bridges_switchFirstLegObservation
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (A : ℝ≥0→Ω→ℝ) (hA : Adapted (S.Fmap i) A) :
    ∃ B : ℝ≥0→(ℝ≥0→ℝ)→ℝ, (∀ t, Measurable (B t)) ∧
      Adapted (S.Fsingle i) (fun t ω => B t (fun s => (S.single i).X s ω)) ∧
      ∀ t, ∀ᵐ ω ∂S.Pmap i, t < S.hold 0 ω → A t ω = B t (S.driver (0,i) ω) := by
  obtain ⟨G,hmG,hEq⟩ := Mata2024.Bridges.switchAdaptedPolicyPrefixVersions S hS i A hA
  let B (t : ℝ≥0) (Y : ℝ≥0→ℝ) := G t (fun s : Iic t => (Y s.val,i))
  have hm (t : ℝ≥0) : Measurable (B t) := (hmG t).comp
    (measurable_pi_lambda _ (fun s : Iic t => (measurable_pi_apply s.val).prodMk measurable_const))
  have ha : Adapted (S.Fsingle i) (fun t ω => B t (fun s => (S.single i).X s ω)) := by
    intro t
    apply (hmG t).comp
    refine @measurable_pi_lambda Ω (Iic t) (fun _ => ℝ×E) (S.Fsingle i t)
      (fun _ => inferInstance) (fun ω s => ((S.single i).X s.val ω,i)) ?_
    intro s
    exact (((S.single i).adapted s.val).mono ((S.Fsingle i).mono s.property) le_rfl).prodMk measurable_const
  refine ⟨B,hm,ha,fun t => ?_⟩
  filter_upwards [hEq t,Mata2024.Bridges.switchFirstLegObservation S hS i] with ω ho hp ht
  have H : (fun s : Iic t => (S.X s.val ω,S.H s.val ω)) =
      (fun s : Iic t => (S.driver (0,i) ω s.val,i)) :=
    funext (fun s => hp s.val (s.property.trans_lt ht))
  exact ho.trans (congrArg (G t) H)
