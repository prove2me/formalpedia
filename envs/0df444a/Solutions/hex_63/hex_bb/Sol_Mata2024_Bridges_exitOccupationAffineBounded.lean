-- Prove2me | solution 1 for Mata2024.Bridges.exitOccupationAffineBounded
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:14.937225+00:00
-- url     : https://prove2.me/submissions/cfe03671-4eb5-44f8-bb41-5994fb4e0ba6

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_68.hex_eb.Thm_Mata2024_Bridges_rightContinuousProcessJointVersion
import Theorems.hex_f2.hex_18.Thm_Mata2024_Bridges_shiftedFirstPassagesMeasurable
import Theorems.hex_ca.hex_53.Thm_Mata2024_Bridges_occupationProductRealBounded
import Theorems.hex_a4.hex_64.Thm_Mata2024_Bridges_occupationRealAffineBounded
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (α b x C : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (f g : ℝ→ℝ) (hf : Measurable f) (hg : Measurable g)
    (hB : ∀ y, ‖f y‖ ≤ C) (hD : ∀ y, ‖g y‖ ≤ C) (k l : ℝ) :
    exitOccupation M α b x (fun y => k*f y+l*g y) =
      k*exitOccupation M α b x f+l*exitOccupation M α b x g := by
  let R (t : ℝ≥0) (ω : Ω) := x+M.X t ω
  let T (ω : Ω) := min (firstAbove R b ω) (firstBelow R 0 ω)
  obtain ⟨V,hmV,hV⟩ := Mata2024.Bridges.rightContinuousProcessJointVersion P M.X
    (fun t => (M.adapted t).mono (F.le t) le_rfl) (M.levy.cadlag_ae.mono (fun _ h t => (h t).1))
  let Y (p : Ω×ℝ) := x+V p
  have hmY : Measurable Y := measurable_const.add hmV
  obtain ⟨hU,hD'⟩ := Mata2024.Bridges.shiftedFirstPassagesMeasurable M b x
  have hmT : Measurable (fun ω => (T ω : ℝ≥0∞)) := hU.min hD'
  have he : ∀ᵐ ω ∂P, (∀ t : ℝ, R t.toNNReal ω=Y (ω,t)) ∧ T ω=T ω :=
    hV.mono (fun ω ho => ⟨fun t => congrArg (fun y => x+y) (ho t).symm,rfl⟩)
  exact Mata2024.Bridges.occupationRealAffineBounded P α hα R Y T T f g C hC hf hg hB hD hmY hmT he k l
    (fun u B hb hu huB => Mata2024.Bridges.occupationProductRealBounded P α hα R Y T T u B hb hu huB hmY hmT he)
