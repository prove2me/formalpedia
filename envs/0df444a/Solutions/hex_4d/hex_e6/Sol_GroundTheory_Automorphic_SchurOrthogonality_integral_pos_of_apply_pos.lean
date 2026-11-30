-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.integral_pos_of_apply_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:37:30.459055+00:00
-- url     : https://prove2.me/submissions/9ad902a6-fe58-4ce6-af6c-215661b2218a

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_e6.hex_7a.Thm_GroundTheory_Automorphic_SchurOrthogonality_apply_out_mk
import Theorems.hex_a3.hex_2e.Thm_GroundTheory_Automorphic_SchurOrthogonality_continuous_apply_out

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
theorem _root_.solution [ν.IsOpenPosMeasure] {F : G → ℝ}
    (hF : ∀ g, ∀ z ∈ Z, F (g * z) = F g) (hFc : Continuous F) (hnn : ∀ g, 0 ≤ F g)
    (hint : Integrable (fun q : G ⧸ Z => F q.out) ν) {g₀ : G} (hpos : 0 < F g₀) :
    0 < ∫ q : G ⧸ Z, F q.out ∂ν := by
  rw [integral_pos_iff_support_of_nonneg (fun q => hnn _) hint]
  refine (continuous_apply_out hF hFc).isOpen_support.measure_pos ν ⟨(g₀ : G ⧸ Z), ?_⟩
  rw [mem_support, apply_out_mk hF]
  exact hpos.ne'
end GroundTheory.Automorphic.SchurOrthogonality
