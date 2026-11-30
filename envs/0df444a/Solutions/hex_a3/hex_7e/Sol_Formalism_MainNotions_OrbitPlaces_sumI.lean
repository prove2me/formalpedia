-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.sumI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:33:27.25421+00:00
-- url     : https://prove2.me/submissions/f4bf5c4c-9610-4f3a-86ac-6e077f518902

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_d8.hex_a7.Thm_Formalism_MainNotions_OrbitPlaces_isReps_repsPl
import Theorems.hex_bf.hex_47.Thm_Formalism_MainNotions_OrbitPlaces_sum_orbBC
import Theorems.hex_76.hex_85.Thm_Formalism_MainNotions_OrbitPlaces_sum_orbA
import Theorems.hex_cc.hex_4f.Thm_Formalism_MainNotions_OrbitPlaces_card_BC
import Theorems.hex_d0.hex_f3.Thm_Formalism_MainNotions_OrbitPlaces_tops_BC
import Theorems.hex_2d.hex_23.Thm_Formalism_MainNotions_OrbitPlaces_sum_g0Pl
import Theorems.hex_61.hex_76.Thm_Formalism_BasicNotions_EatX_of_not
import Theorems.hex_04.hex_29.Thm_Formalism_BasicNotions_sum_orbits
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1d.hex_00.Thm_Formalism_MainNotions_G_HEv_not_isCs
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
theorem _root_.solution (X : Inst D L) (K : Consts) (ce : ErrC) : OrbitSumBound X K ce := by
  intro p _ hI j _
  have hR := isReps_repsPl X p
  have hc : ¬ (IsResidueClassZero D p ∧ hP D p = 0) := by
    rintro ⟨h1, h2⟩
    rcases hI with h | h
    · exact h.2.ne_zero h2
    · have h3 : D.host.cls p = PrimeClass.inertClass := h1
      have h4 : D.host.cls p = PrimeClass.signal := h
      rw [h4] at h3; simp at h3
  have eF : FInert D j p = ∑ r ∈ repsPl X p, FOrb D j p r := by
    unfold FInert; rw [if_neg hc]; exact sum_orbits D j p _ hR
  have eB : ∑ r ∈ repsPl X p, betaI X K ce j p r = (∑ r ∈ repsPl X p, g0Pl X K p j r) +
      ∑ r ∈ (repsPl X p).filter (fun r => r ∉ kindA D p), (FOrb D j p r - errF L K ce j p r) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold betaI
    by_cases hr : r ∈ kindA D p
    · simp [hr]
    · simp [hr]; ring
  have eS : ∑ r ∈ repsPl X p, FOrb D j p r = (∑ r ∈ (repsPl X p).filter (fun r => r ∈ kindA D p), FOrb D j p r) +
      ∑ r ∈ (repsPl X p).filter (fun r => r ∉ kindA D p), FOrb D j p r :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have eE : ∑ r ∈ (repsPl X p).filter (fun r => r ∉ kindA D p), errF L K ce j p r =
      gam p * ((topsBC D p).card : ℝ) * (L.sc.b + L.etaSz + 1 + 3 * L.Sc) +
      ce.c6 * (∑ z ∈ kindBC D p, wPl D j z) / (p : ℝ) +
      ((kindBC D p).card : ℝ) * (D.R.N (j - 1) : ℝ) * (D.R.N j : ℝ) *
        (Real.logb p (4 * (nP D p : ℝ) * Nm D * L.sc.a) + 1) +
      (K.dl1 * ((kindBC D p).card : ℝ) * Nm D ^ 2 * Real.logb p (2 * L.sc.a) +
        K.dl2 * ((topsBC D p).card : ℝ) * Real.logb p (2 * L.sc.a) ^ 2) := by
    rw [← tops_BC p _ hR, ← card_BC p _ hR, ← sum_orbBC p (wPl D j) _ hR]
    unfold errF
    simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  rw [eB, sum_g0Pl, Finset.sum_sub_distrib, eE, eF, eS]
  unfold EatI
  rw [sum_orbA p j _ hR]
  have hm := le_max_right (0 : ℝ) (∑ r ∈ (repsPl X p).filter (fun r => r ∈ kindA D p), FOrb D j p r)
  have hx : EatX L ce j p = 0 := EatX_of_not L ce j (fun h => by
    rcases hI with h' | h'
    · exact h'.2.not_isCs h
    · have h3 : D.host.cls p = PrimeClass.inertClass := h.1
      have h4 : D.host.cls p = PrimeClass.signal := h'
      rw [h4] at h3; simp at h3)
  linarith
end Formalism.MainNotions.OrbitPlaces
