-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalProjection.measurable_avgWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:36:48.032914+00:00
-- url     : https://prove2.me/submissions/78c05fdf-be05-4711-9051-e8f757f91148

import Mathlib
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold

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
theorem _root_.solution [SFinite ν] (hu : IsProperHom u) {β : G → ℝ} (hβ : Continuous β) :
    Measurable (avgWeight ν u β) := by
  have : Measurable fun p : B × G => ENNReal.ofReal (β (u (-p.1) * p.2)) :=
    ENNReal.measurable_ofReal.comp
      (hβ.comp ((hu.continuous.comp continuous_fst.neg).mul continuous_snd)).measurable
  exact this.lintegral_prod_left'
end GroundTheory.Automorphic.CuspidalProjection
