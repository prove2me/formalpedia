-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.herm_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:17:34.992863+00:00
-- url     : https://prove2.me/submissions/d152c34b-ded6-48e6-8320-6c53df444eb3

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution (φ₀ : Module.Dual ℂ V) (c : ℂ) (v w : V) :
    herm Z ν π φ₀ (c • v) w = c * herm Z ν π φ₀ v w := by
  unfold herm
  rw [← integral_const_mul]
  congr 1
  funext q
  simp only [map_smul, smul_eq_mul]
  ring
end GroundTheory.Automorphic.SchurOrthogonality
