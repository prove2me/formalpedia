-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealMult.Lift.liftInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:23:15.32005+00:00
-- url     : https://prove2.me/submissions/561e1fc6-0db7-4c67-a47d-32e2bd11e05d

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_17.hex_28.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_RhoSurj
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_eb.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEvaluationOfMemAdjoin
import Theorems.hex_d7.hex_21.Thm_GlobalTheory_CompanionTheory_RealMult_Lift_mem_cyclic_span_iff
import Theorems.hex_ff.hex_31.Thm_GlobalTheory_CompanionTheory_RealMult_Lift_evaluation_kappa
import Theorems.hex_87.hex_79.Thm_GlobalTheory_CompanionTheory_RealMult_Lift_cyclic_span_stable_alt
import Theorems.hex_1e.hex_6a.Thm_GlobalTheory_CompanionTheory_RealMult_Lift_exists_evaluation_of_mem_adjoin
import Theorems.hex_12.hex_7b.Thm_GlobalTheory_CompanionTheory_RealMult_Lift_sum_gl
import Theorems.hex_ef.hex_88.Thm_GlobalTheory_CompanionTheory_RealMult_Lift_invLift2
import Theorems.hex_e4.hex_d0.Thm_CompanionTheory_D_DSIC_hHWMap
import Theorems.hex_b7.hex_15.Thm_CompanionTheory_D_DSIC_hLowSpan
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_26.hex_d7.Thm_Formalism_FourierDecayAlt_Q_TInvW_coord
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_89.hex_9c.Thm_GlobalTheory_CompanionTheory_LKDens_ev_psi
import Theorems.hex_b0.hex_e1.Thm_GlobalTheory_CompanionTheory_LKDens_rho_surj
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open Matrix Finset
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.Lift
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
open CompanionTheory.D.LK (ev allT)
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealMult.Lift
theorem _root_.solution : LiftInv := by
  classical
  intro n V _ _ E1 E2 hP hU hF μ v w hv0 hv hw hx
  obtain ⟨x, hx, hxv⟩ := hx
  have hgl : GlRel (kF E1 E2) := sum_gl hP
  have hK : KRel (allT n) (kF E1 E2) := fun a b c d _ _ => hgl a b c d
  have hKU : KUnit (allT n) (kF E1 E2) := fun a b _ x y => hU a b x y
  have hFS : ∀ x : V, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧ KStab (allT n) (kF E1 E2) S ∧ x ∈ S := by
    intro x
    obtain ⟨S, hS, hxS, hSt⟩ := hF x
    exact ⟨S, hS, fun a b _ y hy => hSt a b y hy, hxS⟩
  have hv' : KHighest (allT n) (kF E1 E2) μ v := hv
  have hw' : KHighest (allT n) (kF E1 E2) μ w := hw
  obtain ⟨S, hS, hSt, hvS⟩ := hFS v
  obtain ⟨L, hLS, hvL, hLt, hirr, -, -⟩ :=
    CompanionTheory.D.DSIC.hLowSpan n (allT n) V (kF E1 E2) μ v S hK hKU hv0 hv' hS hSt hvS
  haveI : FiniteDimensional ℂ L := Submodule.finiteDimensional_of_le hLS
  obtain ⟨S', hS', hSt', hwS'⟩ := hFS w
  let EL : Fin n → Fin n → Module.End ℂ L := fun a b => (kF E1 E2 a b).restrict (hLt a b rfl)
  have hEL : ∀ a b (y : L), (EL a b y : V) = kF E1 E2 a b y := fun a b y => by simp [EL]
  obtain ⟨φ, hφv, hφ⟩ := CompanionTheory.D.DSIC.hHWMap n (allT n) L V EL (kF E1 E2) μ ⟨v, hvL⟩ w S'
    (fun a b c d _ _ => by
      ext y
      have := congrArg (fun T : Module.End ℂ V => T y) (hgl a b c d)
      simp only [LinearMap.sub_apply, Module.End.mul_apply, Submodule.coe_sub, hEL] at this ⊢
      rw [this]
      congr 1
      · split_ifs with h
        · subst h; exact (hEL _ _ y).symm
        · rfl
      · split_ifs with h
        · subst h; exact (hEL _ _ y).symm
        · rfl)
    (fun a b _ x y => by
      rw [Submodule.coe_inner, Submodule.coe_inner, hEL, hEL]; exact hU a b x y)
    hK hKU (fun h => hv0 (congrArg Subtype.val h))
    ⟨fun a => Subtype.ext (by rw [hEL]; exact hv.1 a),
      fun a b hab h => Subtype.ext (by rw [hEL]; exact hv.2 a b hab h)⟩ hw' hS' hSt' hwS'
  have hφc : ∀ s, φ s ∈ Cyc2 E1 E2 v := by
    let L' : Submodule ℂ V := ((Cyc2 E1 E2 v).comap φ).map L.subtype
    have h1 : L' = L := by
      refine (hirr L' (Submodule.map_subtype_le _ _) ?_).resolve_left fun hb => hv0 ?_
      · rintro a b h _ ⟨y, hy, rfl⟩
        refine ⟨EL a b y, ?_, hEL a b y⟩
        show φ (EL a b y) ∈ Cyc2 E1 E2 v
        rw [hφ a b rfl]
        exact cyclic_span_stable_alt (E1 := E1) (E2 := E2) a b hy
      · have : v ∈ L' := by
          obtain ⟨a, ha⟩ := exists_evaluation_of_mem_adjoin hx
          exact ⟨⟨v, hvL⟩, by
            show φ ⟨v, hvL⟩ ∈ Cyc2 E1 E2 v
            rw [hφv]
            exact mem_cyclic_span_iff.2 ⟨a, by rw [ha, hxv]⟩, rfl⟩
        simpa [hb] using this
    intro s
    obtain ⟨y, hy, e⟩ : (s : V) ∈ L' := by rw [h1]; exact s.2
    rw [← Subtype.ext e]; exact hy
  have hs := GlobalTheory.CompanionTheory.LKDens.rho_surj (allT n) (kF E1 E2) L hLt hv0 hvL hirr
  let b := Module.finBasis ℂ L
  obtain ⟨a0, ha0⟩ : ∃ a, ∀ s : L, ev2 E1 E2 a s = φ s := by
    choose u hu using fun i => mem_cyclic_span_iff.1 (hφc (b i))
    choose r hr using fun i => hs ((b.coord i).smulRight (⟨v, hvL⟩ : L))
    refine ⟨∑ i, u i * kap (GlobalTheory.CompanionTheory.LKDens.psi (allT n) (r i)), fun s => ?_⟩
    have hk : ∀ i, ev2 E1 E2 (kap (GlobalTheory.CompanionTheory.LKDens.psi (allT n) (r i))) s = (b.repr s i) • v := by
      intro i
      have h1 := GlobalTheory.CompanionTheory.LKDens.ev_psi (allT n) (kF E1 E2) L hLt (r i) s
      rw [hr] at h1
      have h2 : ev2 E1 E2 (kap (GlobalTheory.CompanionTheory.LKDens.psi (allT n) (r i))) =
          ev (kF E1 E2) (GlobalTheory.CompanionTheory.LKDens.psi (allT n) (r i)) := evaluation_kappa _
      rw [h2]
      simpa using h1
    conv_rhs => rw [← b.sum_repr s]
    simp only [map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply, map_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hk i, map_smul, hu i]
  obtain ⟨a, hinv, ha⟩ := invLift2 hP L a0 (fun c d s hs => hLt c d rfl s hs) fun c d s hs => by
    have e1 : ev2 E1 E2 a0 s = φ ⟨s, hs⟩ := ha0 ⟨s, hs⟩
    have e2 : ev2 E1 E2 a0 ((E1 c d + E2 c d) s) = φ (EL c d ⟨s, hs⟩) := by
      have := ha0 (EL c d ⟨s, hs⟩)
      rw [hEL] at this
      exact this
    rw [e1, e2, hφ c d rfl]
    rfl
  refine ⟨a, hinv, ?_⟩
  rw [ha v hvL]
  exact (ha0 ⟨v, hvL⟩).trans hφv
end GlobalTheory.CompanionTheory.RealMult.Lift
