-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.herm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:26:23.989219+00:00
-- url     : https://prove2.me/submissions/d8f72ab5-c799-4ef8-935d-55bfd26b4939

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_b1.hex_f1.Thm_GroundTheory_Automorphic_SchurOrthogonality_integral_out_mul
import Theorems.hex_9d.hex_16.Thm_GroundTheory_Automorphic_SchurOrthogonality_herm_integrand_mul_mem
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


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
theorem _root_.solution [ν.IsMulRightInvariant] (hπ2 : IsSquareIntegrable Z ν π)
    (φ₀ : Module.Dual ℂ V) (h : G) (v w : V) :
    herm Z ν π φ₀ (π h v) (π h w) = herm Z ν π φ₀ v w := by
  unfold herm
  have := integral_out_mul (ν := ν) (F := fun g => φ₀ (π g v) * conj (φ₀ (π g w)))
    (herm_integrand_mul_mem hπ2 φ₀ v w) h
  rw [← this]
  congr 1
  funext q
  simp only [map_mul, Module.End.mul_apply]
end GroundTheory.Automorphic.SchurOrthogonality
