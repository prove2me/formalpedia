-- Prove2me | solution 1 for Formalism.MainNotions.LowestKTypeMultiplicity.lowest_K_type_bound_of_mult_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:29:32.259362+00:00
-- url     : https://prove2.me/submissions/26fe3740-9958-4ee9-900b-4d810ca5fd39

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Theorems.hex_b1.hex_dd.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_urep_of_DS
import Theorems.hex_3a.hex_6d.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_rp_repOfHC
import Theorems.hex_e0.hex_bb.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_kinv_form
import Theorems.hex_b9.hex_c3.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_kstable_Hpk
import Theorems.hex_01.hex_e0.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_cayley_change
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.MainNotions.LowestKTypeMultiplicity
theorem _root_.solution (D : D7) (Ch Cg : ℝ) (h2 : Formalism.MainNotions.PlaceDegreeData.adm2 D) (hSm : KFinSmooth) (hQ : QuotRightInv) (hLS : LALeftS)
    (hRK : LARightK) (hC : DSConjK) : LowestKTypeRightInvariant D Ch Cg := by
  intro L lam0 ka b bv Bf μG μS νq P w hH hw hw0
  obtain ⟨_, _, _, hB, hG, hS, hq, _, hP⟩ := hH
  obtain ⟨P', hP', hDS'⟩ := L.hσ
  obtain ⟨hκ, hκe⟩ := cayley_change hP hP'
  have hDS : IsDS L.ε L.lam (fun g => L.σ (P⁻¹ * g * P)) := by
    have := hC _ L.ε L.lam L.Hs _ _ hκ hDS'
    simp only [hκe] at this
    exact this
  have hKT := (h2 _ L.ε L.lam L.hlam L.Hs _ hDS).1
  obtain ⟨hfd, hst, hirr, ⟨v, hvS, hv0, hwt⟩, _⟩ := id hKT
  have hσ := urep_of_DS L.hσ
  obtain ⟨_, hπ, _⟩ := rp_repOfHC _ _ L.z L.u L.Wp L.π L.hz.1 L.hz.2 L.hπ
  have hl0 : l1 (lowK L.ε L.lam) (lowK L.ε L.lam) ≤ ((0 : ℕ) : ℝ) := by simp [l1]
  refine ⟨v, Submodule.subset_span ⟨_, _, _, hKT, hvS, hwt, hl0, hl0⟩, hv0, ?_⟩
  intro Φ hΦ
  have hS0 : lowKSub L.ε L.lam (fun g => L.σ (P⁻¹ * g * P)) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hvS
    exact hv0 (by simpa using hvS)
  have hsm : ∀ u ∈ lowKSub L.ε L.lam (fun g => L.σ (P⁻¹ * g * P)), IsSmoothVec (k := D.R.k) (r := D.R.rS) L.σ u :=
    fun u hu => hSm _ _ L.ε L.lam L.Hs L.σ L.hlam L.hσ u ⟨_, hfd, hu, kstable_Hpk hP hst⟩
  obtain ⟨C, hCC⟩ := kinv_form hQ hLS hRK hP hσ L.hz.1 L.hz.2 L.c hπ hB hG hS hq _ hS0 hst hirr hsm hΦ
  have key : ∀ u ∈ lowKSub L.ε L.lam (fun g => L.σ (P⁻¹ * g * P)), u ≠ 0 →
      Emom L Bf νq u (fun g => Φ (fun a => la D L a g)) = C := by
    intro u hu hu0
    unfold Emom
    have := hCC u hu
    unfold la
    rw [this, ← mul_assoc, ENNReal.inv_mul_cancel, one_mul]
    · have : 0 < ‖u‖ ^ 2 := by positivity
      exact (ENNReal.ofReal_pos.2 this).ne'
    · exact ENNReal.ofReal_ne_top
  rw [key w hw hw0, key v hvS hv0]
end Formalism.MainNotions.LowestKTypeMultiplicity
