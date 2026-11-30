-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.integral_herm_self_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:11:21.125316+00:00
-- url     : https://prove2.me/submissions/d1b0205e-7b92-4366-a8f6-fccaa473fad4

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_04.hex_b2.Thm_GroundTheory_Automorphic_SchurOrthogonality_norm_coeff_mul_mem
import Theorems.hex_4d.hex_e6.Thm_GroundTheory_Automorphic_SchurOrthogonality_integral_pos_of_apply_pos
import Theorems.hex_39.hex_40.Thm_GroundTheory_Automorphic_SchurOrthogonality_exists_apply_ne_zero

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
theorem _root_.solution [ν.IsOpenPosMeasure] [π.IsIrreducible]
    (hπ2 : IsSquareIntegrable Z ν π) (hπs : IsSmooth π)
    (φ₀ : smoothVectors (Representation.dual π)) (hφ : (φ₀ : Module.Dual ℂ V) ≠ 0) {v : V}
    (hv : v ≠ 0) : 0 < ∫ q : G ⧸ Z, ‖(φ₀ : Module.Dual ℂ V) (π q.out v)‖ ^ 2 ∂ν := by
  obtain ⟨g₀, hg₀⟩ := exists_apply_ne_zero (π := π) hv hφ
  refine integral_pos_of_apply_pos (F := fun g => ‖(φ₀ : Module.Dual ℂ V) (π g v)‖ ^ 2)
    (fun g z hz => by simp only [norm_coeff_mul_mem hπ2.1 v _ g z hz]) (by
      exact ((continuous_dual_orbit (hπs v) _).norm).pow 2) (fun g => by positivity)
    ((hπ2.2 v φ₀).integrable_sq) (g₀ := g₀) (by positivity)
end GroundTheory.Automorphic.SchurOrthogonality
