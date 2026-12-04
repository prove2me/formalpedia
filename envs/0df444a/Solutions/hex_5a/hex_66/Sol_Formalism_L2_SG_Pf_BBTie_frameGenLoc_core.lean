-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.frameGenLoc_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:53:15.873621+00:00
-- url     : https://prove2.me/submissions/daf7166e-7caa-4ced-8773-1f96f97374c5

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_53.hex_dd.Thm_Formalism_L2_SG_Pf_BBTie_bbTie_core
import Theorems.hex_f9.hex_ce.Thm_Formalism_L2_SG_Pf_BBTie_bt_li_shear
import Theorems.hex_8c.hex_0a.Thm_Formalism_L2_SG_Pf_BBTie_bt_ff_li
import Theorems.hex_cc.hex_b2.Thm_Formalism_L2_SG_Pf_BBTie_bt_typed_second
import Theorems.hex_46.hex_fa.Thm_Formalism_L2_SG_Pf_BBTie_bt_q_ne
import Theorems.hex_2f.hex_2e.Thm_Formalism_L2_SG_Pf_BBTie_bt_isTerm
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_8b.hex_26.Thm_Formalism_L2_SG_Saturated_generic_of_not_BBneP
import Theorems.hex_10.hex_f6.Thm_Formalism_L2_SG_Saturated_not_BBneP_of_generic
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D)
set_option maxHeartbeats 800000
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (hE : LocEqC D Z) (hS : LocSatC D Z) (hD : LocDiffC D Z) (hDu : LocUnimodC D Z)
    {u u' : D.what₂.Word} (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (Λ : Submodule (𝓞 D.host.E) (VS D).V) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
    (hR : IsRowLat D F0 Λ) (hPD : PD D Λ (lf D F0) u' F') (hMI : MplusIndep Λ (lf D F0) (gS D) F')
    (hG : Gval (lf D F0) F' ≠ 0) (hD1 : Dr1 (lf D F0) F' ≠ 0) :
    IsGeneric Λ (gS D) (lf D F0) F' ↔
      ∀ p : PlF D, (locH Z p).IsGeneric (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')) := by
  have hFix := hR.2.1
  have key : ∀ p : PlF D, (locH Z p).IsGeneric (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')) ↔
      ¬ locBBne Z p Λ (lf D F0) F' (Tu D u) (Tu D u') := by
    intro p
    have hT := bt_isTerm Z hE hS hD hDu p F0 Λ F' hR hPD hG hD1
    have hmem : ∀ i, (locH Z p).MMfam (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')) i ∈ lattice₂ D Z.M p Λ := by
      rcases hM : (Z.M p).split with _ | g
      · have hMM : (locH Z p).MMfam (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')) =
            Sum.elim (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f
              (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f' := by
          simp only [Loc.HermSp.MMfam, hM]
        rw [hMM]
        rintro (a | b)
        · exact hT.2.1.1.1 a
        · exact hT.2.2.1.1.1 b
      · have hMM : (locH Z p).MMfam (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')) =
            Sum.elim (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f (fun a =>
              algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((g.q : (D.s.atP p).Fp)⁻¹) •
                ((locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f' a -
                  (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f a)) := by
          simp only [Loc.HermSp.MMfam, hM]
        rw [hMM]
        rintro (a | b)
        · exact hT.2.1.1.1 a
        · exact bt_typed_second Z hE hD p F0 Λ F' hR hPD g hM b
    have hli : LinearIndependent (D.s.atP p).Ep
        ((locH Z p).MMfam (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u'))) := by
      have hff := bt_ff_li Z p F0 Λ F' (Tu D u) (Tu D u') hG
      rcases hM : (Z.M p).split with _ | g
      · have hMM : (locH Z p).MMfam (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')) =
            Sum.elim (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f
              (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f' := by
          simp only [Loc.HermSp.MMfam, hM]
        rw [hMM]; exact hff
      · have hMM : (locH Z p).MMfam (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')) =
            Sum.elim (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f (fun a =>
              algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((g.q : (D.s.atP p).Fp)⁻¹) •
                ((locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f' a -
                  (locTerm Z p Λ (lf D F0) F' (Tu D u) (Tu D u')).f a)) := by
          simp only [Loc.HermSp.MMfam, hM]
        rw [hMM]
        exact bt_li_shear _ _ _ (bt_alg_unit p (inv_ne_zero (bt_q_ne Z p g))) hff
    unfold Loc.HermSp.IsGeneric Loc.HermSp.Prim locBBne LocNG.BBne
    constructor
    · rintro ⟨-, -, -, h⟩ ⟨v, hv, hvE, hvO⟩
      exact hvO (h v hv hvE)
    · intro h
      refine ⟨hT, hmem, hli, fun x hx hxE => ?_⟩
      by_contra hn
      exact h ⟨x, hx, hxE, hn⟩
  rw [forall_congr' key]
  constructor
  · intro hg p hbb
    rw [← bbTie_core Z hE hS hD u u' F0 Λ F' hR hPD hMI p] at hbb
    obtain ⟨P, -, hP⟩ := hbb
    exact not_BBneP_of_generic hg P hP
  · intro h
    refine generic_of_not_BBneP hMI hFix.2.2.1 hFix.2.2.2 hPD.2.1 fun P hP => ?_
    exact h (below D P) ((bbTie_core Z hE hS hD u u' F0 Λ F' hR hPD hMI (below D P)).1 ⟨P, rfl, hP⟩)
end Formalism.L2.SG.Pf.BBTie
