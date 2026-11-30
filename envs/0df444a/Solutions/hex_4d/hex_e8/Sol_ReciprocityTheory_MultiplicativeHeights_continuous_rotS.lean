-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.continuous_rotS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T15:01:30.543232+00:00
-- url     : https://prove2.me/submissions/ec378f98-82b6-4c23-862b-e66fb2d2c282

import Definitions.hex_12.hex_4b.Def_ReciprocityTheory_SemistableReduction_SphereLogIntegrableStatement
import Definitions.hex_a4.hex_43.Def_ReciprocityTheory_SemistableReduction_MeasurePreservingSphereMap
import Theorems.hex_07.hex_e9.Thm_ReciprocityTheory_MultiplicativeHeights_coe_rotS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open MeasureTheory Metric
open scoped Pointwise
namespace ReciprocityTheory.MultiplicativeHeights
theorem _root_.solution {n : ℕ} {u : EuclideanSpace ℂ (Fin n)} (hu : ‖u‖ = 1) :
    Continuous (fun p : ℝ × UnitSphereC n => rotS hu p.1 p.2) := by
  refine continuous_induced_rng.2 ?_
  simp only [Function.comp_def, coe_rotS]
  have hc : Continuous fun p : ℝ × UnitSphereC n => (p.2 : EuclideanSpace ℂ (Fin n)) :=
    continuous_subtype_val.comp continuous_snd
  have hθ : Continuous fun p : ℝ × UnitSphereC n => circleMap 0 1 p.1 :=
    (continuous_circleMap 0 1).comp continuous_fst
  have hi : Continuous fun p : ℝ × UnitSphereC n => inner ℂ u (p.2 : EuclideanSpace ℂ (Fin n)) :=
    continuous_const.inner hc
  exact (hi.smul continuous_const).add (hθ.smul (hc.sub (hi.smul continuous_const)))
end ReciprocityTheory.MultiplicativeHeights
