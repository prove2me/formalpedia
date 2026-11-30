-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalProjection.avgWeight_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:36:44.154135+00:00
-- url     : https://prove2.me/submissions/7689bece-545b-4e1b-87bd-9e63f6bfc980

import Mathlib
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold
import Theorems.hex_f2.hex_aa.Thm_GroundTheory_Automorphic_CuspidalProjection_IsProperHom_map_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalProjection
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [SecondCountableTopology B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  {u : B → G}
variable {ν : Measure B}
namespace GroundTheory.Automorphic.CuspidalProjection
theorem _root_.solution [ν.IsOpenPosMeasure] (hu : IsProperHom u) {β : G → ℝ} (hβ : Continuous β)
    {z : G} (hz : 0 < β z) : 0 < avgWeight ν u β z := by
  set U := {b : B | β z / 2 < β (u (-b) * z)}
  have hU : IsOpen U := isOpen_lt continuous_const
    (hβ.comp ((hu.continuous.comp continuous_neg).mul continuous_const))
  have h0 : (0 : B) ∈ U := by
    show β z / 2 < β (u (-0) * z)
    rw [neg_zero, hu.map_zero, one_mul]
    linarith
  have hUpos : 0 < ν U := hU.measure_pos ν ⟨0, h0⟩
  calc (0 : ℝ≥0∞) < ENNReal.ofReal (β z / 2) * ν U :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne' hUpos.ne'
    _ = ∫⁻ b in U, ENNReal.ofReal (β z / 2) ∂ν := by rw [setLIntegral_const]
    _ ≤ ∫⁻ b in U, ENNReal.ofReal (β (u (-b) * z)) ∂ν :=
        setLIntegral_mono' hU.measurableSet fun b hb => ENNReal.ofReal_le_ofReal (le_of_lt hb)
    _ ≤ avgWeight ν u β z := setLIntegral_le_lintegral _ _
end GroundTheory.Automorphic.CuspidalProjection
