-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.apply_out_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:41:01.522147+00:00
-- url     : https://prove2.me/submissions/23ef881d-3a3d-4ec1-8658-c523a6c9033d

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_e6.hex_7a.Thm_GroundTheory_Automorphic_SchurOrthogonality_apply_out_mk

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
variable {G : Type*} [Group G] {Z : Subgroup G} {β : Type*} {F : G → β}
variable [Z.Normal]
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution (hF : ∀ g, ∀ z ∈ Z, F (g * z) = F g) (q : G ⧸ Z) (h : G) :
    F (q * (h : G ⧸ Z)).out = F (q.out * h) := by
  conv_lhs => rw [← QuotientGroup.out_eq' q, ← QuotientGroup.mk_mul]
  exact apply_out_mk hF _
end GroundTheory.Automorphic.SchurOrthogonality
