-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalProjection.IsProperHom.map_neg_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:37:06.853951+00:00
-- url     : https://prove2.me/submissions/de551c67-3cba-4fa1-ad04-6fc4d9ca4025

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
open GroundTheory.Automorphic.CuspidalProjection.IsProperHom
variable (hu : IsProperHom u)
include hu
namespace GroundTheory.Automorphic.CuspidalProjection.IsProperHom
theorem _root_.solution (b : B) (z : G) : u (-b) * (u b * z) = z := by
  rw [← mul_assoc, ← hu.map_add, neg_add_cancel, hu.map_zero, one_mul]
end GroundTheory.Automorphic.CuspidalProjection.IsProperHom
