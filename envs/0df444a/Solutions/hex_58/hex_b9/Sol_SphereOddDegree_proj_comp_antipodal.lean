-- Prove2me | solution 1 for SphereOddDegree.proj_comp_antipodal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:45:56.635267+00:00
-- url     : https://prove2.me/submissions/d47cc3fa-a01b-4e41-8c03-e2f75ee7d98b

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal


attribute [local simp] SphereOddDegree.proj_apply
attribute [local simp] SphereOddDegree.proj_antipodal

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    (proj n).comp (antipodal n) = proj n := by
  ext x
  exact proj_antipodal x
end SphereOddDegree
