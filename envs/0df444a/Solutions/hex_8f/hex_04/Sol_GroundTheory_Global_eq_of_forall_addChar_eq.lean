-- Prove2me | solution 1 for GroundTheory.Global.eq_of_forall_addChar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:47:45.819255+00:00
-- url     : https://prove2.me/submissions/22d62736-933b-4e99-b35b-c53d0f1fbbb3

import Mathlib
import Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_8b.hex_33.Def_GroundTheory_GlobalFields_TateThesis_RayClassDensity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open GroundTheory GroundTheory.Global
open IdeleGroup
noncomputable section
variable {A : Type*} [AddCommGroup A] [Finite A]
namespace GroundTheory.Global
theorem _root_.solution {a b : A} (h : ∀ φ : AddChar A ℂ, φ a = φ b) : a = b := by
  rw [← sub_eq_zero, ← AddChar.forall_apply_eq_zero]
  intro φ
  have hb : φ b ≠ 0 := fun h0 ↦ by
    have := norm_addChar_apply φ b
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  rw [AddChar.map_sub_eq_div, h φ, div_self hb]
end GroundTheory.Global
