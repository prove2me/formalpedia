-- Prove2me | solution 1 for ReciprocityTheory.Coh.ProcyclicCohomology.tr_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:43:56.037037+00:00
-- url     : https://prove2.me/submissions/550bb8f3-0c0c-424c-b4f3-a7fc9b4a5b04

import Definitions.hex_21.hex_b2.Def_ReciprocityTheory_GroupCohomology_ModelComparisonDegreeZeroBijective
import Definitions.hex_50.hex_b1.Def_ReciprocityTheory_GroupCohomology_MemCoboundariesOfCocycleProcyclic
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
open ReciprocityTheory.Coh.ProcyclicCohomology
open ReciprocityTheory.Gal Topology Function
universe u
variable {R : Type u} [CommRing R] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace ReciprocityTheory.Coh.ProcyclicCohomology
theorem _root_.solution (M : TRep R G) (f : G × G → M.V) (hf : f ∈ Z2 M.rho) (s : G) (i j : ℕ) :
    f (s ^ i, s ^ j) = M.rho (s ^ i) (tr M f s j) - tr M f s (i + j) + tr M f s i := by
  have hc := hf.2
  induction j with
  | zero =>
    have e := hc (s ^ i) 1 1
    simp only [mul_one] at e
    rw [sub_add_cancel, sub_eq_zero] at e
    simp only [pow_zero, add_zero]
    rw [sub_add_cancel]
    exact e.symm
  | succ j ih =>
    have e := hc (s ^ i) (s ^ j) s
    rw [← pow_add, ← pow_succ, ih] at e
    have e2 : tr M f s (j + 1) = tr M f s j - f (s ^ j, s) := rfl
    have e3 : tr M f s (i + (j + 1)) = tr M f s (i + j) - f (s ^ (i + j), s) := rfl
    rw [e2, e3, map_sub, ← sub_eq_zero, ← e]
    abel
end ReciprocityTheory.Coh.ProcyclicCohomology
