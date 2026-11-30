-- Prove2me | solution 1 for GlobalTheory.LoopC.FrameDet.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:13:25.12641+00:00
-- url     : https://prove2.me/submissions/92034f2a-1d11-49ed-9686-f91f8e67b996

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLatticeLatIn
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
import Definitions.hex_28.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscriminantOrderCommonFixedLatticeEmbeddedData
import Definitions.hex_97.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetFromBlocksSingle
import Definitions.hex_fc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IdxNOneMulAbsNorm
import Theorems.hex_58.hex_f0.Thm_GlobalTheory_LoopC_FrameDet_smul_mem_pseudo
import Theorems.hex_d3.hex_6c.Thm_GlobalTheory_LoopC_FrameDet_pseudo_le
import Theorems.hex_b6.hex_1a.Thm_GlobalTheory_LoopC_FrameDet_latDetH_pseudo
import Theorems.hex_17.hex_22.Thm_GlobalTheory_LoopC_FrameDet_det_gram
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_LoopC_FrameDet_exists_norm_eq
import Theorems.hex_a7.hex_9a.Thm_GlobalTheory_LoopC_FrameDet_sum_frameExp
import Theorems.hex_ca.hex_04.Thm_GlobalTheory_LoopC_FrameDet_coefI_eq
import Theorems.hex_f5.hex_c2.Thm_GlobalTheory_LoopC_FrameDet_one_le_coefI
import Theorems.hex_07.hex_32.Thm_GlobalTheory_LoopC_FrameDet_XS_sup_le
import Theorems.hex_e1.hex_e4.Thm_GlobalTheory_LoopC_FrameDet_smul_fvec_mem
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_43.hex_88.Thm_Formalism_HermitianLatticesTheory_dualBasic_mem_dual
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_64.hex_39.Thm_Formalism_MainNotions_WHyp_Wsp
import Theorems.hex_3d.hex_9e.Thm_Formalism_MainNotions_hT_swap_zero
import Theorems.hex_9e.hex_45.Thm_Formalism_MainNotions_mem_orth_iff
import Theorems.hex_30.hex_ac.Thm_GlobalTheory_DegCnt_FixDisc_main
import Theorems.hex_8f.hex_11.Thm_GlobalTheory_Mass_DetAgree_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Mass_RowPerp_main
import Theorems.hex_20.hex_96.Thm_GlobalTheory_SA_TransvG_det_gram
import Theorems.hex_78.hex_ef.Thm_GlobalTheory_real_places_facts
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
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrameDet
open GlobalTheory.Mass GlobalTheory.Mass.DiscOrder Formalism.HermitianLatticesTheory
variable (D : D7)
namespace GlobalTheory.LoopC.FrameDet
theorem _root_.solution : ∀ (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C' Cl Cg cb Cu cT CT C0 A : ℝ), Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A → ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u → ∀ Λ : LatV D, IsRowLat D F0 Λ → ∀ F' : FlagU D u', IsTermF D Λ (lf D F0) F' → IsGeneric Λ (gS D) (lf D F0) F' → NG Λ (lf D F0) F' = ∏ τ, Gz D (Tu D u) (Tu D u') (ZhatL (lf D F0) F') τ := by
  intro D large₂ u u' C' Cl Cg cb Cu cT CT C0 A hH F0 he hz Λ hΛ F' hF' _
  have hT : Tu D u ≠ 0 := hH.2.1.2.1.ne_zero
  obtain ⟨-, ⟨-, hu, hl, -⟩, hX⟩ := hΛ
  obtain ⟨⟨hl', -, hG⟩, -, hX'⟩ := hF'
  set G := Gflag F0 F'.fl with hGd
  have hG : G ≠ 0 := hG
  have hU : UU Λ (lf D F0) F' = pseudo (Sum.elim F0.fvec F'.fl.fvec) (Sum.elim (coefI D) (coefI D)) := by
    rw [UU, hX, hX', hl'.2, sup_assoc]
    refine le_antisymm ?_ (pseudo_le _ _ ?_)
    · have a := XS_sup_le D F0 fun a x hx =>
        smul_mem_pseudo (Sum.elim F0.fvec F'.fl.fvec) (Sum.elim (coefI D) (coefI D)) (Sum.inl a) hx
      have b := XS_sup_le D F'.fl fun a x hx =>
        smul_mem_pseudo (Sum.elim F0.fvec F'.fl.fvec) (Sum.elim (coefI D) (coefI D)) (Sum.inr a) hx
      exact sup_le (sup_le a.1 a.2) (sup_le b.1 b.2)
    · rintro (a | a) x hx
      · exact Submodule.mem_sup_left (smul_fvec_mem D F0 a hx)
      · exact Submodule.mem_sup_right (smul_fvec_mem D F'.fl a hx)
  have hle : UU Λ (lf D F0) F' ≤ Λ := by
    rw [UU, hl'.2]
    exact sup_le (sup_le (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hl.1)) inf_le_left)
      ((Submodule.span_singleton_le_iff_mem _ _).2 hl'.1)
  have hint : IsIntegralLat (hS D).hT (UU Λ (lf D F0) F') := fun x hx y hy =>
    (dualBasic_mem_dual _ _ _).1 (hu.ge (hle hy)) x (hle hx)
  have key := latDetH_pseudo D.sp.cm.cmUnram (hS D).hT (hS D).herm (Sum.elim F0.fvec F'.fl.fvec)
    (by rw [det_gram]; exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hG)
    (Sum.elim (coefI D) (coefI D)) (by rintro (a | a) <;> exact one_le_coefI D a) (hU ▸ hint)
  rw [← hU, det_gram, ← hGd] at key
  obtain ⟨hcard, -, -, -, hrd, hstar, hnorm, -, hdd, -⟩ := GlobalTheory.real_places_facts D
  obtain ⟨s1, s2⟩ := sum_frameExp D.R.rS
  set s := frameExp D.R.rS D.R.rS with hs
  have hrd0 : 0 < D.host.rdE := one_pos.trans_le hrd
  have hpos : ∀ τ : D.host.E →+* ℂ, 0 ≤ (τ G).re := fun τ => by
    obtain ⟨w, hw, e⟩ := exists_norm_eq F0 F'.fl (Nat.cast_ne_zero.2 hT) (star_natCast _)
    have hW := (Formalism.MainNotions.WHyp_Wsp D u hT (lf D F0) he hz).1
    obtain ⟨_, ⟨p, rfl⟩, x, hx, rfl⟩ := Submodule.mem_sup.1 (hW.ge hw)
    have a1 := (Formalism.MainNotions.mem_orth_iff _ _).1 hw x (Submodule.mem_sup_left hx)
    have a2 := Formalism.MainNotions.hT_swap_zero ((Formalism.MainNotions.mem_orth_iff _ _).1
      (hW.le (Submodule.mem_sup_left ⟨p, rfl⟩)) x (Submodule.mem_sup_left hx))
    rw [map_add (VS D).hT, LinearMap.add_apply, a1, add_zero, map_add, a2, add_zero,
      D.sp.iXY_isom 0 (lt_of_lt_of_le (by norm_num) D.R.two_le_m)] at e
    rw [hGd, ← e, map_mul, map_natCast, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    by_cases hp : p = 0
    · simp [hp]
    · exact ((RowPerp.main D u F0 he hz).1.1 τ p hp).le
  have hGz : ∀ τ, Gz D (Tu D u) (Tu D u') (ZhatL (lf D F0) F') τ =
      ‖embS D τ G‖ * (D.host.rdE ^ (4 * s))⁻¹ := fun τ => by
    have e : embS D τ G = ((‖embS D τ (Dl F0 F'.fl (D.R.rS + 1))‖ ^ 2 -
        (Tu D u : ℝ) * (Tu D u' : ℝ) * ‖embS D τ (Dl F0 F'.fl D.R.rS)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [hGd, Gflag, map_sub, map_mul, map_natCast, hstar, Complex.mul_conj']
      push_cast
      rfl
    have h0 := hpos (embS D τ)
    rw [e, Complex.ofReal_re] at h0
    have e2 : D.host.rdE ^ (-(2 * (s : ℝ))) = (D.host.rdE ^ (2 * s))⁻¹ := by
      rw [Real.rpow_neg hrd0.le, ← Real.rpow_natCast]
      push_cast
      rfl
    rw [e, Complex.norm_real, Real.norm_of_nonneg h0, Gz, absDl, absDl, absReal, absReal, s2, ← hs, e2]
    change (‖embS D τ (Dl F0 F'.fl (D.R.rS + 1))‖ * _) ^ 2 - _ * (‖embS D τ (Dl F0 F'.fl D.R.rS)‖ * _) ^ 2 = _
    ring
  simp only [hGz]
  refine (pow_left_inj₀ (Real.sqrt_nonneg _) (Finset.prod_nonneg fun τ _ => by positivity) two_ne_zero).1
    (key.trans ?_)
  have e3 : ∏ a, FractionalIdeal.absNorm (coefI D a) = (FractionalIdeal.absNorm (ddS D) ^ s)⁻¹ := by
    simp only [coefI_eq, map_inv₀, map_pow, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, s1]
  have e4 : |Algebra.norm ℚ ((-1) ^ (D.R.rS + 1) * G)| = |Algebra.norm ℚ G| := by
    rw [map_mul, map_pow, abs_mul, abs_pow, ← map_one (algebraMap ℚ D.host.E), ← map_neg,
      Algebra.norm_algebraMap]
    simp
  rw [Finset.prod_mul_distrib, mul_pow, ← Finset.prod_pow (f := fun τ => ‖embS D τ G‖), hnorm, Finset.prod_const,
    Finset.card_univ, hcard, e4, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, e3]
  push_cast
  rw [hdd]
  ring
end GlobalTheory.LoopC.FrameDet
