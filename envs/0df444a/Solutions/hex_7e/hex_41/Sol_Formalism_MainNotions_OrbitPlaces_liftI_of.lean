-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.liftI_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:35:04.07396+00:00
-- url     : https://prove2.me/submissions/4f3ec850-574c-4263-9cc5-a7eb45dad022

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_b1.hex_2e.Thm_Formalism_MainNotions_OrbitPlaces_nEven
import Theorems.hex_31.hex_be.Thm_Formalism_MainNotions_OrbitPlaces_VGe_mono
import Theorems.hex_1c.hex_3a.Thm_Formalism_MainNotions_OrbitPlaces_KGe_mono
import Theorems.hex_e5.hex_75.Thm_Formalism_MainNotions_OrbitPlaces_succ_mem_lifts
import Theorems.hex_20.hex_81.Thm_Formalism_MainNotions_OrbitPlaces_not_g_of_not_exc
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_ff.hex_26.Thm_Formalism_MainNotions_G_class_zero_trichotomy
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution {X : Inst D L} {K : Consts} {Dx : DivX D} {T : TwForms D} {E : Ent D} {lev : LevelData D} {Xe : ErrX D}
    {ce : ErrC} {sp : ℝ} (hk : KForm E Dx T sp) (he : EntriesAtInert E Dx X K ce) (hs : OrbitSumBound X K ce)
    (ho : OrbitParityCond D) (hb : EvenConditionsAtC E Dx) (hS : ScaledGeneratorsInSup E L K ce) :
    OneLiftInertBound D L X K Dx T lev Xe ce sp := by
  intro hF hE u w hT hI hX hX2 μ hUs hQ i hi
  have hg := not_g_of_not_exc hX
  have hL : LevelFree Dx u μ w := ⟨hT, hg, hQ⟩
  have hg0 : D.what₂.places.resChar w ≠ D.host.g 0 := fun h => hg (by simp [h])
  have hg1 : D.what₂.places.resChar w ≠ D.host.g 1 := fun h => hg (by simp [h])
  have hin : IsResidueClassZero D (D.what₂.places.resChar w) ∨ IsSg D (D.what₂.places.resChar w) := hI.imp (fun h => h.1) id
  have hr : D.host.cls (D.what₂.places.resChar w) ≠ PrimeClass.ramD := by
    rcases hin with h | h
    · have h3 : D.host.cls (D.what₂.places.resChar w) = PrimeClass.inertClass := h
      rw [h3]; simp
    · have h3 : D.host.cls (D.what₂.places.resChar w) = PrimeClass.signal := h
      rw [h3]; simp
  have hc : ¬ (IsResidueClassZero D (D.what₂.places.resChar w) ∧ hP D (D.what₂.places.resChar w) = 0) := by
    rintro ⟨h1, h2⟩
    rcases hI with h | h
    · exact h.2 h2
    · have h3 : D.host.cls (D.what₂.places.resChar w) = PrimeClass.inertClass := h1
      have h4 : D.host.cls (D.what₂.places.resChar w) = PrimeClass.signal := h
      rw [h4] at h3; simp at h3
  have eF : L.F (i + 1) w = FInert D (i + 1) (D.what₂.places.resChar w) := by
    rw [hF (i + 1) (succ_mem_lifts hi) w]
    unfold Fval FvalP SizeData₂.gTypes
    rw [if_neg hg, if_neg hr, if_pos ⟨hin, hX2⟩]
  have eE : ES L Xe K ce u (i + 1) w = vDG D u w + EatI L K ce (i + 1) (D.what₂.places.resChar w) := by
    unfold ES Eval vDG
    simp only [if_neg hT, if_neg hg0, if_neg hg1, if_neg hr, if_pos (And.intro hin hX2), if_neg hc]
  by_cases hcs : IsCs D (D.what₂.places.resChar w)
  · obtain ⟨h1, h2⟩ := hS _ (ho.2 _ (D.what₂.places.resChar_prime w) hcs.1) hcs hX2 u i hi
    refine (hk hE.dgam u μ w hUs hL i hi _ (fun Lc Lc' => h1 _ (hb.2 u μ w hL hcs i hi (nEven D i) Lc Lc'))).mono ?_
    have hsum := h2 hE.large
    rw [eF, eE, WeilJacquetShalikaLaw.g0S, if_pos hcs]
    by_cases h0 : i = 0
    · simp only [if_pos h0]; linarith
    · simp only [if_neg h0]; linarith
  have hI' : (IsResidueClassZero D (D.what₂.places.resChar w) ∧ HEv D (D.what₂.places.resChar w)) ∨ IsSg D (D.what₂.places.resChar w) :=
    hI.imp (fun h => ⟨h.1, ((class_zero_trichotomy h.1).resolve_right (fun h' => h'.elim h.2 hcs))⟩) id
  refine (hk hE.dgam u μ w hUs hL i hi _ (he u μ w hL hI' hX2 i hi)).mono ?_
  have hsum := hs _ (D.what₂.places.resChar_prime w) hI' (i + 1) (succ_mem_lifts hi)
  rw [eF, eE, WeilJacquetShalikaLaw.g0S, if_neg hcs]
  by_cases h0 : i = 0
  · simp only [if_pos h0]; linarith
  · simp only [if_neg h0]; linarith
end Formalism.MainNotions.OrbitPlaces
