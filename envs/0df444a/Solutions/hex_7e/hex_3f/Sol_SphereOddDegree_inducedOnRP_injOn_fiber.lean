-- Prove2me | solution 1 for SphereOddDegree.inducedOnRP_injOn_fiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:36:56.015469+00:00
-- url     : https://prove2.me/submissions/cb7cfdaf-62a0-4fd4-a704-f25e12649a2e

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Theorems.hex_11.hex_f1.Thm_SphereOddDegree_proj_apply
import Theorems.hex_9c.hex_9d.Thm_SphereOddDegree_proj_antipodal
import Theorems.hex_e1.hex_b0.Thm_SphereOddDegree_RP_ind
import Theorems.hex_22.hex_93.Thm_P2M_SphereOddDegree_RP_ind__c33c09979074
import Theorems.hex_3d.hex_a1.Thm_SphereOddDegree_RP_hom_ext
import Theorems.hex_02.hex_11.Thm_SphereOddDegree_inducedOnRP_proj
import Theorems.hex_46.hex_6b.Thm_SphereOddDegree_mem_proj_fiber
import Theorems.hex_d0.hex_39.Thm_SphereOddDegree_proj_fiber
import Theorems.hex_a1.hex_51.Thm_SphereOddDegree_antipodalHomeomorph_apply
import Theorems.hex_a4.hex_29.Thm_SphereOddDegree_antipodalHomeomorph_symm
import Theorems.hex_3e.hex_37.Thm_SphereOddDegree_antipodal_comp_antipodal
import Theorems.hex_b8.hex_d8.Thm_SphereOddDegree_ne_neg_self
attribute [local simp] SphereOddDegree.antipodalHomeomorph_apply
attribute [local simp] SphereOddDegree.antipodalHomeomorph_symm
attribute [local simp] SphereOddDegree.antipodal_comp_antipodal


attribute [local simp] SphereOddDegree.proj_apply
attribute [local simp] SphereOddDegree.proj_antipodal
attribute [local ext] SphereOddDegree.RP.hom_ext
attribute [local simp] SphereOddDegree.inducedOnRP_proj
attribute [local simp] SphereOddDegree.mem_proj_fiber

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    (x : Sphere n) :
    Set.InjOn f (proj n ⁻¹' {proj n x}) := by
  rw [proj_fiber x]
  intro a ha b hb hab
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · rw [hf _] at hab; exact absurd hab (ne_neg_self _)
  · rw [hf _] at hab; exact absurd hab.symm (ne_neg_self _)
  · rfl
end SphereOddDegree
