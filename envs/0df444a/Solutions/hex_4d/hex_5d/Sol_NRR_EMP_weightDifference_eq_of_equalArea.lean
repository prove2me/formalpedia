-- Prove2me | solution 1 for NRR.EMP.weightDifference_eq_of_equalArea
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:44:02.347522+00:00
-- url     : https://prove2.me/submissions/6f776d60-9016-42b0-b299-e1d47349d71e

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_55.hex_cf.Def_NRR_EMP_EqualAreaWeightCellRigidity
import Definitions.hex_6c.hex_f1.Def_NRR_PowerDiagram_BodyCellPartition
import Definitions.hex_de.hex_91.Def_NRR_EMP_EqualAreaWeightMaxUnion
import Theorems.hex_63.hex_47.Thm_NRR_ConvexSubbody_body_carrier
import Theorems.hex_8c.hex_c7.Thm_NRR_ConvexSubbody_coe_to_set
import Theorems.hex_85.hex_d9.Thm_NRR_ConvexSubbody_convex
import Theorems.hex_d1.hex_71.Thm_NRR_ConvexSubbody_ext
import Theorems.hex_77.hex_1c.Thm_NRR_EMP_areaVec_apply
import Theorems.hex_d7.hex_44.Thm_NRR_EMP_normalizeWeight_apply
import Theorems.hex_fb.hex_4a.Thm_NRR_EMP_weightSum_zero
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_98.hex_db.Thm_NRR_Geometry_ConvexBody_coe_interHalfspace
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex
import Theorems.hex_0d.hex_27.Thm_NRR_Geometry_ConvexBody_cutLowerClosed_carrier
import Theorems.hex_04.hex_89.Thm_NRR_Geometry_ConvexBody_cutUpperClosed_carrier
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_ba.hex_60.Thm_NRR_Geometry_ConvexBody_imageLinearIsometryEquiv_carrier
import Theorems.hex_f0.hex_65.Thm_NRR_Geometry_ConvexBody_interior_subset
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
import Theorems.hex_bb.hex_b1.Thm_NRR_Geometry_ConvexBody_mem_cutLowerClosed
import Theorems.hex_3a.hex_33.Thm_NRR_Geometry_ConvexBody_mem_cutUpperClosed
import Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
import Theorems.hex_1e.hex_b5.Thm_NRR_Geometry_ConvexBody_mem_imageLinearIsometryEquiv
import Theorems.hex_3d.hex_04.Thm_NRR_Geometry_ConvexBody_mem_neg
import Theorems.hex_24.hex_54.Thm_NRR_Geometry_ConvexBody_mem_preimageLinearEquiv
import Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
import Theorems.hex_20.hex_c2.Thm_NRR_Geometry_ConvexBody_neg_carrier
import Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
import Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
import Theorems.hex_58.hex_c1.Thm_NRR_Geometry_ConvexBody_scalePos_one
import Theorems.hex_3f.hex_99.Thm_NRR_Geometry_ConvexBody_supportFunction_neg_body
import Theorems.hex_c7.hex_0b.Thm_NRR_Geometry_ConvexBody_supportFunction_scalePos
import Theorems.hex_b9.hex_cb.Thm_NRR_Geometry_ConvexBody_supportFunction_smul_direction_of_nonneg
import Theorems.hex_60.hex_88.Thm_NRR_Geometry_ConvexBody_supportFunction_translate
import Theorems.hex_61.hex_b9.Thm_NRR_Geometry_ConvexBody_supportFunction_zero_direction
import Theorems.hex_e9.hex_5c.Thm_NRR_Geometry_ConvexBody_toMathlib_carrier
import Theorems.hex_a3.hex_85.Thm_NRR_Geometry_ConvexBody_widthFunction_def
import Theorems.hex_64.hex_2c.Thm_NRR_Geometry_ConvexBody_widthFunction_neg
import Theorems.hex_cc.hex_35.Thm_NRR_Geometry_ConvexBody_widthFunction_scalePos_body
import Theorems.hex_44.hex_25.Thm_NRR_Geometry_ConvexBody_widthFunction_translate
import Theorems.hex_49.hex_5e.Thm_NRR_Geometry_ConvexBody_widthFunction_zero
import Theorems.hex_95.hex_d4.Thm_NRR_Geometry_circleVec_one_coord
import Theorems.hex_4f.hex_5c.Thm_NRR_Geometry_circleVec_zero_coord
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
import Theorems.hex_08.hex_ae.Thm_NRR_Halfspace_convex
import Theorems.hex_99.hex_83.Thm_NRR_Halfspace_mem_halfspace
import Theorems.hex_6a.hex_fc.Thm_NRR_Halfspace_of_eq_lowerClosedHalfspace
import Theorems.hex_9a.hex_ba.Thm_NRR_PowerDiagram_areaVec_apply
import Theorems.hex_3e.hex_fb.Thm_NRR_PowerDiagram_bodyCellArea_pos_of_equalArea
import Theorems.hex_97.hex_2a.Thm_NRR_PowerDiagram_bodyCellBody_carrier
import Theorems.hex_6e.hex_8b.Thm_NRR_PowerDiagram_bodyCellSet_def
import Theorems.hex_3e.hex_fb.Thm_NRR_PowerDiagram_bodyCellSet_eq_of_equalArea_of_weightDifference_max
import Theorems.hex_af.hex_b4.Thm_NRR_PowerDiagram_bodyCellSet_inter_null
import Theorems.hex_bb.hex_7c.Thm_NRR_PowerDiagram_bodyCellSet_interior_nonempty_of_equalArea
import Theorems.hex_cd.hex_a4.Thm_NRR_PowerDiagram_bodyCellSet_subset_body
import Theorems.hex_99.hex_94.Thm_NRR_PowerDiagram_cell_isClosed
import Theorems.hex_c0.hex_1d.Thm_NRR_PowerDiagram_mem_cell
import Theorems.hex_f7.hex_59.Thm_NRR_SolidConvexBody_area_pos
import Theorems.hex_a8.hex_8f.Thm_NRR_SolidConvexBody_coe_ofConvexBody
attribute [local ext] NRR.ConvexSubbody.ext
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local simp] NRR.ConvexSubbody.body_carrier
attribute [local simp] NRR.ConvexSubbody.coe_to_set
attribute [local simp] NRR.EMP.areaVec_apply
attribute [local simp] NRR.EMP.normalizeWeight_apply
attribute [local simp] NRR.EMP.weightSum_zero
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_interHalfspace
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.cutLowerClosed_carrier
attribute [local simp] NRR.Geometry.ConvexBody.cutUpperClosed_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearIsometryEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.mem_cutLowerClosed
attribute [local simp] NRR.Geometry.ConvexBody.mem_cutUpperClosed
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearIsometryEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_neg
attribute [local simp] NRR.Geometry.ConvexBody.mem_preimageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.neg_carrier
attribute [local simp] NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_one
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_neg_body
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_smul_direction_of_nonneg
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_zero_direction
attribute [local simp] NRR.Geometry.ConvexBody.toMathlib_carrier
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_def
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_neg
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_scalePos_body
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_zero
attribute [local simp] NRR.Geometry.circleVec_one_coord
attribute [local simp] NRR.Geometry.circleVec_zero_coord
attribute [local simp] NRR.Geometry.norm_circleVec
attribute [local simp] NRR.Halfspace.mem_halfspace
attribute [local simp] NRR.Halfspace.of_eq_lowerClosedHalfspace
attribute [local simp] NRR.PowerDiagram.areaVec_apply
attribute [local simp] NRR.PowerDiagram.bodyCellBody_carrier
attribute [local simp] NRR.PowerDiagram.bodyCellSet_def
attribute [local simp] NRR.PowerDiagram.mem_cell
attribute [local simp] NRR.SolidConvexBody.coe_ofConvexBody



set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR
variable {n : ℕ}
open NRR.EMP
namespace NRR.EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    {w w' : Fin n → ℝ}
    (hw : EMP.IsEqualAreaWeight K s w)
    (hw' : EMP.IsEqualAreaWeight K s w') :
    ∀ i j, w' i - w i = w' j - w j := by
  let d : Fin n → ℝ := fun i => w' i - w i
  obtain ⟨i0, _, hi0⟩ :=
    Finset.exists_max_image Finset.univ d
      ⟨(⟨0, hn⟩ : Fin n), Finset.mem_univ _⟩
  have hdmax : ∀ j, d j ≤ d i0 := fun j => hi0 j (Finset.mem_univ j)
  let I := {i : Fin n // d i = d i0}
  let J := {j : Fin n // d j < d i0}
  let X := {x : Plane // x ∈ (K : Set Plane)}
  let U : Set X := ⋃ i : I, {x : X | x.1 ∈ PowerDiagram.cell s w i.1}
  let O : Set X := ⋃ i : I, ⋂ j : J,
    {x : X | PowerDiagram.powerDist s w' i.1 x.1 <
      PowerDiagram.powerDist s w' j.1 x.1}

  have hcellEq (i : I) :
      PowerDiagram.bodyCellSet K s w i.1 =
        PowerDiagram.bodyCellSet K s w' i.1 := by
    apply PowerDiagram.bodyCellSet_eq_of_equalArea_of_weightDifference_max K s hn hw hw' i.1
    intro j
    rw [show w' i.1 - w i.1 = d i.1 by rfl, i.2]
    simpa [d] using hdmax j

  have hcellMemEq (i : I) (x : X) :
      x.1 ∈ PowerDiagram.cell s w i.1 ↔
        x.1 ∈ PowerDiagram.cell s w' i.1 := by
    have hx := Set.ext_iff.mp (hcellEq i) x.1
    simpa [PowerDiagram.bodyCellSet, x.2] using hx

  have hUO : U = O := by
    ext x
    constructor
    · intro hx
      simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq] at hx
      obtain ⟨i, hxi⟩ := hx
      simp only [O, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨i, ?_⟩
      intro j
      have hle := (PowerDiagram.mem_cell s w i.1 x.1).mp hxi j.1
      have hi : d i.1 = d i0 := i.2
      have hj : d j.1 < d i0 := j.2
      simp only [PowerDiagram.powerDist] at hle ⊢
      dsimp [d] at hi hj
      linarith
    · intro hx
      simp only [O, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq] at hx
      obtain ⟨i, hstrict⟩ := hx
      obtain ⟨k, _, hk⟩ :=
        Finset.exists_min_image Finset.univ
          (fun q : I => PowerDiagram.powerDist s w' q.1 x.1)
          ⟨i, Finset.mem_univ i⟩
      have hxk' : x.1 ∈ PowerDiagram.cell s w' k.1 := by
        rw [PowerDiagram.mem_cell]
        intro j
        by_cases hj : d j = d i0
        · let jI : I := ⟨j, hj⟩
          exact hk jI (Finset.mem_univ jI)
        · have hjlt : d j < d i0 := lt_of_le_of_ne (hdmax j) hj
          let jJ : J := ⟨j, hjlt⟩
          exact (lt_of_le_of_lt
            (hk i (Finset.mem_univ i))
            (hstrict jJ)).le
      have hxk : x.1 ∈ PowerDiagram.cell s w k.1 :=
        (hcellMemEq k x).mpr hxk'
      simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨k, hxk⟩

  have hpowerDist_cont (q : Fin n) :
      Continuous fun x : X => PowerDiagram.powerDist s w' q x.1 := by
    unfold PowerDiagram.powerDist
    exact (((continuous_subtype_val.sub continuous_const).norm.pow 2).sub
      continuous_const)
  have hUopen : IsOpen U := by
    rw [hUO]
    exact isOpen_iUnion fun i =>
      isOpen_iInter_of_finite fun j =>
        isOpen_lt (hpowerDist_cont i.1) (hpowerDist_cont j.1)

  have hUclosed : IsClosed U := by
    exact isClosed_iUnion_of_finite fun i =>
      (PowerDiagram.cell_isClosed s w i.1).preimage continuous_subtype_val

  have hUnonempty : U.Nonempty := by
    have hK : 0 < K.area :=
      (NRR.SolidConvexBody.ofConvexBody K).area_pos
    have hInt := PowerDiagram.bodyCellSet_interior_nonempty_of_equalArea
      K s w hn hK hw i0
    obtain ⟨x, hx⟩ := hInt
    have hxbody : x ∈ PowerDiagram.bodyCellSet K s w i0 := interior_subset hx
    let xi : I := ⟨i0, rfl⟩
    let xK : X := ⟨x, hxbody.1⟩
    refine ⟨xK, ?_⟩
    simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨xi, hxbody.2⟩

  letI : PreconnectedSpace X :=
    Subtype.preconnectedSpace K.convex.isPreconnected
  have hUuniv : U = Set.univ :=
    (show IsClopen U from ⟨hUclosed, hUopen⟩).eq_univ hUnonempty

  have hUbody :
      (⋃ i : I, PowerDiagram.bodyCellSet K s w i.1) = (K : Set Plane) := by
    ext x
    constructor
    · intro hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨i, hxi⟩ := hx
      exact hxi.1
    · intro hxK
      let xK : X := ⟨x, hxK⟩
      have hxU : xK ∈ U := by rw [hUuniv]; trivial
      simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq] at hxU
      obtain ⟨i, hxi⟩ := hxU
      simp only [Set.mem_iUnion]
      exact ⟨i, hxK, hxi⟩

  have hallMax : ∀ j, d j = d i0 := by
    intro j
    by_contra hj
    have hjlt : d j < d i0 := lt_of_le_of_ne (hdmax j) hj
    have hsub :
        PowerDiagram.bodyCellSet K s w j ⊆
          ⋃ i : I, PowerDiagram.bodyCellSet K s w i.1 := by
      rw [hUbody]
      exact PowerDiagram.bodyCellSet_subset_body K s w j
    have hnullUnion :
        volume (⋃ i : I,
          (PowerDiagram.bodyCellSet K s w j ∩
            PowerDiagram.bodyCellSet K s w i.1)) = 0 := by
      apply MeasureTheory.measure_iUnion_null
      intro i
      apply PowerDiagram.bodyCellSet_inter_null K s w hs
      intro hji
      have : d j = d i.1 := congrArg d hji
      rw [i.2] at this
      exact (ne_of_lt hjlt) this
    have hcellNull : volume (PowerDiagram.bodyCellSet K s w j) = 0 := by
      apply MeasureTheory.measure_mono_null
      · intro x hx
        have hxU := hsub hx
        simp only [Set.mem_iUnion] at hxU
        obtain ⟨i, hxi⟩ := hxU
        apply Set.mem_iUnion.mpr
        exact ⟨i, Set.mem_inter hx hxi⟩
      · exact hnullUnion
    have hK : 0 < K.area :=
      (NRR.SolidConvexBody.ofConvexBody K).area_pos
    have hpos := PowerDiagram.bodyCellArea_pos_of_equalArea K s w hn hK hw j
    have hareaZero : PowerDiagram.bodyCellArea K s w j = 0 := by
      unfold PowerDiagram.bodyCellArea
      rw [hcellNull]
      simp
    rw [hareaZero] at hpos
    exact (lt_irrefl (0 : Real)) hpos

  intro i j
  exact (hallMax i).trans (hallMax j).symm
end NRR.EMP
