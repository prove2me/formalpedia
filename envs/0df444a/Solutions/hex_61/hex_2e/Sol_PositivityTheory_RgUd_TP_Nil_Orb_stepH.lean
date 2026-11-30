-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Orb.stepH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:49:59.254386+00:00
-- url     : https://prove2.me/submissions/354bb0a0-9141-4e4b-9a3c-cb0da1d135d4

import Definitions.hex_22.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusHeights_ContinuousHom
import Definitions.hex_68.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_QuasiOrbits_ModulusHeights_StepModH
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_9a.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_relIndex_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_53.hex_95.Thm_GroundTheory_Automorphic_Whittaker_exists_isCompact_isOpen_between
import Theorems.hex_fa.hex_d6.Thm_GroundTheory_Automorphic_Whittaker_exists_lift_orbit_piece
import Theorems.hex_6a.hex_a7.Thm_GroundTheory_Automorphic_Whittaker_indicator_mul_mem
import Theorems.hex_72.hex_c4.Thm_GroundTheory_Automorphic_Whittaker_isCompact_isOpen_map_conj
import Theorems.hex_43.hex_68.Thm_GroundTheory_Automorphic_Whittaker_isCompact_support
import Theorems.hex_6f.hex_48.Thm_GroundTheory_Automorphic_Whittaker_orbitPiece_subset_orbit
import Theorems.hex_2a.hex_6c.Thm_GroundTheory_Automorphic_Whittaker_relSpan_le_supportedIn
import Theorems.hex_d2.hex_29.Thm_GroundTheory_Automorphic_Whittaker_supportedIn_le_of_base
import Theorems.hex_a3.hex_c6.Thm_GroundTheory_Automorphic_Whittaker_supportedIn_mono
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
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
import Theorems.hex_c7.hex_34.Thm_P2M_PositivityTheory_RgUd_T_Nil_Orb_BStep_lift_on_C__0c586851d2fe
import Theorems.hex_72.hex_37.Thm_P2M_PositivityTheory_RgUd_T_Nil_Orb_BStep_mem_orbit_iff__8ebcb592000a
import Theorems.hex_a2.hex_bd.Thm_PositivityTheory_RgUd_TP_Nil_Orb_comp_hom_mem
import Theorems.hex_da.hex_1b.Thm_PositivityTheory_RgUd_TP_Nil_Orb_hom_act
import Theorems.hex_cf.hex_1b.Thm_PositivityTheory_RgUd_TP_Nil_Orb_piece_countU
import Theorems.hex_d9.hex_bd.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_act_inv_act
import Theorems.hex_9c.hex_97.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_act_snd_ne
import Theorems.hex_e6.hex_62.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_comp_act_memUU
import Theorems.hex_4f.hex_00.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_contSMul
import Theorems.hex_13.hex_eb.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_contSMulH
import Theorems.hex_e4.hex_69.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_count
import Theorems.hex_05.hex_39.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_isCompact_subgroupOf
import Theorems.hex_52.hex_79.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_isOpen_UU
import Theorems.hex_14.hex_81.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_lcH
import Theorems.hex_80.hex_b3.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_lcSp
import Theorems.hex_fa.hex_af.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_relIndex_H
import Theorems.hex_df.hex_ed.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_relIndex_ne_zero
import Theorems.hex_99.hex_d7.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_scH
import Theorems.hex_ae.hex_68.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_t2Sp
import Theorems.hex_69.hex_66.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_tdH
import Theorems.hex_81.hex_6e.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_tdSp
import Theorems.hex_d3.hex_29.Thm_PositivityTheory_RgUd_T_Nil_Orb_BStep_xi_eq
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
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
open Matrix GroundTheory.Automorphic.Whittaker MulAction
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Orb
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BStep
attribute [local instance] t2Sp lcSp tdSp contSMul lcH tdH scH contSMulH
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Nil.Orb
theorem _root_.solution : StepModH k := by
  intro n Z _hZ t p g hg hgp hp2 K hKG hKo hKc L hLo hLK hLn hLn' C U hC hU hUC hCinv hCsig ξ hξ hξC
  classical
  have hξC : PositivityTheory.RgUd.T.Nil.Orb.SuppU ξ C := hξC
  have : T2Space (SpT k n) := t2Sp
  have : LocallyCompactSpace (SpT k n) := lcSp
  have : TotallyDisconnectedSpace (SpT k n) := tdSp
  have : ContinuousSMul (GL (Fin n) k) (SpT k n) := contSMul
  have : LocallyCompactSpace (GzS Z) := lcH Z
  have : TotallyDisconnectedSpace (GzS Z) := tdH Z
  have : SigmaCompactSpace (GzS Z) := scH Z
  have : ContinuousSMul (GzS Z) (SpT k n) := contSMulH Z

  let gH : GzS Z := ⟨g, hg⟩
  set K' : Subgroup (GL (Fin n) k) := K.map (MulAut.conj g).toMonoidHom with hK'def
  have hK'G : K' ≤ GzS Z := by
    rintro _ ⟨x, hx, rfl⟩
    exact (GzS Z).mul_mem ((GzS Z).mul_mem hg (hKG hx)) ((GzS Z).inv_mem hg)
  set KH := K.subgroupOf (GzS Z) with hKHdef
  set K'H := K'.subgroupOf (GzS Z) with hK'Hdef
  set LH := L.subgroupOf (GzS Z) with hLHdef
  have hKHc : IsCompact (KH : Set (GzS Z)) := isCompact_subgroupOf Z hKG hKc
  have hKHo : IsOpen (KH : Set (GzS Z)) := hKo
  have hLHo : IsOpen (LH : Set (GzS Z)) := hLo
  have hK'H : K'H = KH.map (MulAut.conj gH).toMonoidHom := by
    ext x
    simp only [hK'Hdef, hKHdef, Subgroup.mem_subgroupOf, Subgroup.mem_map, hK'def]
    constructor
    · rintro ⟨y, hy, hyx⟩
      refine ⟨⟨y, hKG hy⟩, hy, Subtype.ext ?_⟩
      simpa [MulAut.conj_apply] using hyx
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by simp [MulAut.conj_apply, gH]⟩
  have hK'Hco := isCompact_isOpen_map_conj hKHc hKHo gH
  rw [← hK'H] at hK'Hco
  have hLKH : LH ≤ KH := fun x hx => (hLK hx).1
  have hLK'H : LH ≤ K'H := fun x hx => (hLK hx).2
  have hLHc : IsCompact (LH : Set (GzS Z)) :=
    hKHc.of_isClosed_subset (LH.isClosed_of_isOpen hLHo) hLKH
  have hnK : ∀ j ∈ KH, ∀ a ∈ LH, j * a * j⁻¹ ∈ LH := fun j hj a ha => hLn _ hj _ ha
  have hnK' : ∀ j ∈ K'H, ∀ a ∈ LH, j * a * j⁻¹ ∈ LH := fun j hj a ha => hLn' _ hj _ ha

  let U₁ : Set (Sp k n) := {q | q.2 ≠ 0 ∧ ∃ h ∈ Gz Z, act h q ∈ U}
  have hU₁o : IsOpen U₁ := by
    have e : U₁ = UU ∩ ⋃ h : GzS Z, (fun q => act (h : GL (Fin n) k) q) ⁻¹' U := by
      ext q
      simp only [U₁, UU, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage]
      constructor
      · rintro ⟨h2, h, hh, hq⟩
        exact ⟨h2, ⟨h, hh⟩, hq⟩
      · rintro ⟨h2, h, hq⟩
        exact ⟨h2, h.1, h.2, hq⟩
    rw [e]
    refine isOpen_UU.inter (isOpen_iUnion fun h => hU.preimage ?_)
    exact (continuous_const_smul (h : GL (Fin n) k) : Continuous fun q : SpT k n => (h : GL (Fin n) k) • q)
  have hU₁UU : U₁ ⊆ UU := fun q hq => hq.1
  have hU₁inv : ∀ h : GzS Z, ∀ x : SpT k n, x ∈ (U₁ : Set (SpT k n)) → h • x ∈ (U₁ : Set (SpT k n)) := by
    rintro h x ⟨hx2, h', hh', hx⟩
    refine ⟨act_snd_ne (h : GL (Fin n) k) hx2, h' * (h : GL (Fin n) k)⁻¹,
      (GzS Z).mul_mem hh' ((GzS Z).inv_mem h.2), ?_⟩
    have e : act (h' * (h : GL (Fin n) k)⁻¹) (act (h : GL (Fin n) k) (x : Sp k n)) = act h' x := by
      rw [act_mul]
      exact congrArg (act h') (act_inv_act _ _)
    change act (h' * (h : GL (Fin n) k)⁻¹) (act (h : GL (Fin n) k) (x : Sp k n)) ∈ U
    rw [e]
    exact hx
  have hU₁oT : IsOpen (X := SpT k n) U₁ := hU₁o
  have hCT : IsClosed (X := SpT k n) C := hC
  have horb : orb Z p ⊆ U ∩ C := by rw [hUC]
  have hO₁ : U₁ ∩ C = orb Z p := by
    ext q
    constructor
    · rintro ⟨⟨-, h, hh, hqU⟩, hqC⟩
      have hm : act h q ∈ orb Z p := hUC ▸ ⟨hqU, hCinv h hh q hqC⟩
      obtain ⟨g', hg', e⟩ := hm
      refine ⟨h⁻¹ * g', (GzS Z).mul_mem ((GzS Z).inv_mem hh) hg', ?_⟩
      rw [act_mul, e, act_inv_act]
    · intro hq
      have hq' := horb hq
      obtain ⟨h, _, rfl⟩ := hq
      exact ⟨⟨act_snd_ne h hp2, 1, (GzS Z).one_mem, by rw [act_one]; exact hq'.1⟩, hq'.2⟩
  have hOorb : orbit (GzS Z) (toT p) = orb Z p := Set.ext fun q => mem_orbit_iff' Z (p := p) (q := q)
  have hO₁' : ((U₁ : Set (SpT k n)) ∩ C) = orbit (GzS Z) (toT p) := by rw [hOorb]; exact hO₁
  have hp0 : toT p ∈ orbit (GzS Z) (toT p) := mem_orbit_self (toT p)
  have hlift : ∀ B : Subgroup (GzS Z), IsCompact (B : Set (GzS Z)) → IsOpen (B : Set (GzS Z)) →
      ∃ f ∈ supportedIn U₁, ∀ x ∈ orb Z p, f x = (orbitPiece B (toT p)).indicator 1 (toT x) := by
    intro B hBc hBo
    obtain ⟨f, hf, hfO⟩ := exists_lift_orbit_piece (X := SpT k n) hU₁oT hCT hO₁' hBc hBo hp0
    exact ⟨f, hf, fun x hx => hfO (toT x) (hOorb ▸ hx)⟩
  obtain ⟨f₀, hf₀, hf₀O⟩ := hlift KH hKHc hKHo
  obtain ⟨f₁, hf₁, hf₁O⟩ := hlift K'H hK'Hco.1 hK'Hco.2
  obtain ⟨fL, hfL, hfLO⟩ := hlift LH hLHc hLHo
  have hPsub : ∀ B : Subgroup (GzS Z), ∀ x, toT x ∈ orbitPiece B (toT p) → x ∈ orb Z p := by
    intro B x hx
    exact (mem_orbit_iff' Z).1 (orbitPiece_subset_orbit hp0 hx)

  set m : ℂ := ((modul (stab Z p) K L g : ℝ) : ℂ) with hm
  set ψ := PositivityTheory.RgUd.TP.Nil.pullH t ξ - m • ξ with hψdef
  have hψ : ∀ f, ψ f = ξ (fun q => f (PositivityTheory.RgUd.TP.Nil.hom t q)) - m * ξ f := fun f => rfl

  have hV : ∀ v ∈ supportedIn UU, (∀ q ∈ C, v q = 0) → ψ v = 0 := by
    intro v hv hvC
    rw [hψ, hξC v hv hvC, hξC _ (comp_hom_mem t hv) (fun q hq => hvC _ (hCsig q hq))]
    simp

  have hR : relSpan (X := SpT k n) (1 : GzS Z →* ℂ) U₁ ≤ LinearMap.ker ψ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨h, f, hf, rfl⟩
    have hfUU : f ∈ supportedIn UU := supportedIn_mono hU₁UU hf
    simp only [MonoidHom.one_apply, one_smul]
    change ψ (transl (X := SpT k n) h f - f) = 0
    have e1 : ξ (fun q => f (act ((h⁻¹ : GzS Z) : GL (Fin n) k) q)) = ξ f :=
      hξ _ (h⁻¹).2 f hfUU
    have e2 : ξ (fun q => f (act ((h⁻¹ : GzS Z) : GL (Fin n) k) (PositivityTheory.RgUd.TP.Nil.hom t q))) = ξ (fun q => f (PositivityTheory.RgUd.TP.Nil.hom t q)) := by
      have := hξ _ (h⁻¹).2 (fun q => f (PositivityTheory.RgUd.TP.Nil.hom t q)) (comp_hom_mem t hfUU)
      rw [← this]
      congr 1
      funext q
      rw [hom_act t]
    have key : ψ (fun q => f (act ((h⁻¹ : GzS Z) : GL (Fin n) k) q)) = ψ f := by
      rw [hψ (fun q => f (act ((h⁻¹ : GzS Z) : GL (Fin n) k) q)), hψ f, e1]
      exact congrArg (· - m * ξ f) e2
    have hs : ψ (fun q : Sp k n => f (act ((h⁻¹ : GzS Z) : GL (Fin n) k) q) - f q) =
        ψ (fun q => f (act ((h⁻¹ : GzS Z) : GL (Fin n) k) q)) - ψ f :=
      ψ.map_sub (fun q => f (act ((h⁻¹ : GzS Z) : GL (Fin n) k) q)) f
    change ψ (fun q : Sp k n => f (act ((h⁻¹ : GzS Z) : GL (Fin n) k) q) - f q) = 0
    rw [hs, key, sub_self]

  have hsig_piece : ∀ q : Sp k n, toT (PositivityTheory.RgUd.TP.Nil.hom t q) ∈ orbitPiece KH (toT p) ↔
      toT (act g q) ∈ orbitPiece K'H (toT p) := by
    intro q
    constructor
    · rintro ⟨κ, hκ, e⟩
      change act (κ : GL (Fin n) k) p = PositivityTheory.RgUd.TP.Nil.hom t q at e
      have hq : q = act ((κ : GL (Fin n) k) * g⁻¹) p := by
        have h1 : PositivityTheory.RgUd.TP.Nil.hom t (act ((κ : GL (Fin n) k) * g⁻¹) p) = PositivityTheory.RgUd.TP.Nil.hom t q := by
          rw [hom_act t, ← hgp, ← act_mul,
            inv_mul_cancel_right, e]
        have := congrArg (PositivityTheory.RgUd.TP.Nil.hom t⁻¹) h1
        rw [hom_inv_hom t, hom_inv_hom t] at this
        exact this.symm
      refine ⟨⟨g * (κ : GL (Fin n) k) * g⁻¹, hK'G ⟨κ, hκ, rfl⟩⟩, ⟨κ, hκ, rfl⟩, ?_⟩
      change act (g * (κ : GL (Fin n) k) * g⁻¹) p = act g q
      rw [hq, ← act_mul, mul_assoc]
    · rintro ⟨κ', ⟨κ, hκ, hκe⟩, e⟩
      change act (κ' : GL (Fin n) k) p = act g q at e
      have hκ' : (κ' : GL (Fin n) k) = g * κ * g⁻¹ := by simpa [MulAut.conj_apply] using hκe.symm
      have hq : q = act (κ * g⁻¹) p := by
        have := congrArg (act g⁻¹) e
        rw [act_inv_act, ← act_mul, hκ'] at this
        rw [← this]
        congr 1
        group
      refine ⟨⟨κ, hKG hκ⟩, hκ, ?_⟩
      change act κ p = PositivityTheory.RgUd.TP.Nil.hom t q
      rw [hq, hom_act t, ← hgp, ← act_mul,
        inv_mul_cancel_right]
  have hf₀UU : f₀ ∈ supportedIn UU := supportedIn_mono hU₁UU hf₀
  have hf₁UU : f₁ ∈ supportedIn UU := supportedIn_mono hU₁UU hf₁
  have hX1 : ξ (fun q => f₀ (PositivityTheory.RgUd.TP.Nil.hom t q)) = ξ f₁ := by
    rw [← hξ g hg f₁ hf₁UU]
    refine xi_eq hξC (comp_hom_mem t hf₀UU) (comp_act_memUU g hf₁UU) fun q hq => ?_
    rw [lift_on_C' hO₁ (hPsub KH) hf₀ hf₀O _ (hCsig q hq),
      lift_on_C' hO₁ (hPsub K'H) hf₁ hf₁O _ (hCinv g hg q hq)]
    by_cases h : toT (PositivityTheory.RgUd.TP.Nil.hom t q) ∈ orbitPiece KH (toT p)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hsig_piece q).1 h)]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h ((hsig_piece q).2 h'))]

  have hc0 := piece_countU Z hξ hC hU₁o hU₁UU hCinv hO₁ hξC hKHc hLHo hLKH hnK hf₀ hfL hf₀O hfLO
  have hc1 := piece_countU Z hξ hC hU₁o hU₁UU hCinv hO₁ hξC hK'Hco.1 hLHo hLK'H hnK' hf₁ hfL hf₁O hfLO
  have ha0 : LH.relIndex KH ≠ 0 := relIndex_ne_zero hKHc hLHo
  have ha1 : LH.relIndex K'H ≠ 0 := relIndex_ne_zero hK'Hco.1 hLHo
  have hb0 := right_ne_zero_of_mul ((count KH LH hLKH hnK (toT p)).symm ▸ ha0)
  have hb1 := right_ne_zero_of_mul ((count K'H LH hLK'H hnK' (toT p)).symm ▸ ha1)
  obtain ⟨r0, s0⟩ := relIndex_H Z p (L := L) hKG
  obtain ⟨r1, s1⟩ := relIndex_H Z p (L := L) hK'G
  have hmodul : modul (stab Z p) K L g =
      ((LH.relIndex K'H : ℝ) / ((LH ⊓ stabilizer (GzS Z) (toT p)).relIndex (K'H ⊓ stabilizer (GzS Z) (toT p)) : ℝ)) /
      ((LH.relIndex KH : ℝ) / ((LH ⊓ stabilizer (GzS Z) (toT p)).relIndex (KH ⊓ stabilizer (GzS Z) (toT p)) : ℝ)) := by
    rw [modul, ← hK'def, r0, s0, r1, s1]
  have hP : ψ f₀ = 0 := by
    rw [hψ, hX1, hm, hmodul]
    have ha0' : (LH.relIndex KH : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ha0
    have ha1' : (LH.relIndex K'H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ha1
    have hb0' : ((LH ⊓ stabilizer (GzS Z) (toT p)).relIndex (KH ⊓ stabilizer (GzS Z) (toT p)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 hb0
    have hb1' : ((LH ⊓ stabilizer (GzS Z) (toT p)).relIndex (K'H ⊓ stabilizer (GzS Z) (toT p)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 hb1
    have e0 := eq_div_of_mul_eq hb0' hc0
    have e1 := eq_div_of_mul_eq hb1' hc1
    rw [e0, e1]
    push_cast
    field_simp
    ring

  have hWU : relSpan (X := SpT k n) (1 : GzS Z →* ℂ) U₁ ⊔ Submodule.span ℂ {f₀} ≤ supportedIn (X := SpT k n) U₁ :=
    sup_le (relSpan_le_supportedIn _ hU₁inv) ((Submodule.span_singleton_le_iff_mem _ _).2 hf₀)
  have hle := supportedIn_le_of_base (X := SpT k n) hU₁oT hCT hO₁' hU₁inv (1 : GzS Z →* ℂ) hWU le_sup_left KH hKHc hKHo
    (fun _ _ => rfl) f₀ (fun x hx => hf₀O x (hOorb ▸ hx))
    (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self f₀)))
  have hker : supportedIn (X := SpT k n) U₁ ≤ LinearMap.ker ψ :=
    hle.trans (sup_le (sup_le hR ((Submodule.span_singleton_le_iff_mem _ _).2 hP))
      fun v hv => hV v (supportedIn_mono hU₁UU hv.1) hv.2)

  intro f hf hfCU
  have hKc' : IsCompact (X := SpT k n) (C ∩ Function.support f) := (isCompact_support hf.1).inter_left hC
  have hsub : C ∩ Function.support f ⊆ U₁ := by
    rintro q ⟨hqC, hqf⟩
    have hqU : q ∈ U := by
      by_contra h
      exact hqf (hfCU q ⟨hqC, h⟩)
    have hq : q ∈ orb Z p := hUC ▸ ⟨hqU, hqC⟩
    rw [← hO₁] at hq
    exact hq.1
  obtain ⟨B, hBc, hBo, hKB, hBU⟩ := exists_isCompact_isOpen_between (X := SpT k n) hKc' hU₁oT hsub
  set f₂ : Sp k n → ℂ := fun x => B.indicator 1 (toT x) * f x with hf₂def
  have hf₂ : f₂ ∈ supportedIn (X := SpT k n) U₁ := by
    refine ⟨(indicator_mul_mem (X := SpT k n) ⟨hBc.isClosed, hBo⟩ hf).1, fun x hx => ?_⟩
    have hxB : toT x ∈ B := by
      by_contra h
      have h0 : B.indicator 1 (toT x) = (0 : ℂ) := Set.indicator_of_notMem h _
      exact hx (show B.indicator 1 (toT x) * f x = 0 by rw [h0, zero_mul])
    exact hBU hxB
  have e : f = f₂ + (f - f₂) := by abel
  change ψ f = 0
  rw [e, map_add, hker hf₂, zero_add]
  refine hV _ (Submodule.sub_mem _ hf (supportedIn_mono hU₁UU hf₂)) fun q hq => ?_
  by_cases hfq : f q = 0
  · simp [f₂, hfq]
  · have hqB : toT q ∈ B := hKB ⟨hq, hfq⟩
    simp [f₂, Set.indicator_of_mem hqB]
end PositivityTheory.RgUd.TP.Nil.Orb
