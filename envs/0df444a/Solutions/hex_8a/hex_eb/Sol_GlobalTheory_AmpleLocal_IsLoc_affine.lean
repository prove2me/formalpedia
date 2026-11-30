-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.IsLoc.affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:42:23.850953+00:00
-- url     : https://prove2.me/submissions/d9ffef7e-4adc-4267-9292-49bb24139720

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Theorems.hex_c1.hex_9d.Thm_GlobalTheory_AmpleLocal_IsLoc_eq_basicOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory GlobalTheory.AmpleLocal
variable {Z : Scheme.{0}}
namespace GlobalTheory.AmpleLocal
namespace IsLoc
theorem _root_.solution {D W : Z.Opens} {F : Fn Z} (h : IsLoc D W F) (hF : F ∈ Reg W) (hW : IsAffineOpen W) :
    IsAffineOpen D := by
  obtain ⟨a, ha⟩ := hF
  rw [h.eq_basicOpen ha]
  exact hW.basicOpen a
end IsLoc
end GlobalTheory.AmpleLocal
