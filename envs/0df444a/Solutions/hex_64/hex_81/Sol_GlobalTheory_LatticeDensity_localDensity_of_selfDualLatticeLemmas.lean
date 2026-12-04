-- Prove2me | solution 1 for GlobalTheory.LatticeDensity.localDensity_of_selfDualLatticeLemmas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:54:28.016522+00:00
-- url     : https://prove2.me/submissions/d07deabe-4861-4edd-b750-bedf34710d59

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_80.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsScaling
import Definitions.hex_8c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualRealMulRealDualEqOne
import Definitions.hex_85.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsResidueEqZeroIff
import Definitions.hex_68.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasureRealValuedLeExp
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FibreMassConstOfNormEqOne
import Definitions.hex_cf.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NcardSumBinaryFormNeZero
import Definitions.hex_20.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqIdOfIsUnramifiedAt
import Definitions.hex_b4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldIffNoResidualRoot
import Definitions.hex_27.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalDensityOfSelfDualLatticeLemmas
import Theorems.hex_73.hex_34.Thm_GlobalTheory_LatticeDensity_exists_generator
import Theorems.hex_b4.hex_9a.Thm_GlobalTheory_LatticeDensity_card_residue
import Theorems.hex_db.hex_96.Thm_GlobalTheory_LatticeDensity_ball_compact_open
import Theorems.hex_74.hex_4b.Thm_GlobalTheory_LatticeDensity_box_compact_open
import Theorems.hex_2a.hex_8e.Thm_GlobalTheory_LatticeDensity_vol_box
import Theorems.hex_7d.hex_61.Thm_GlobalTheory_LatticeDensity_valued_eq_one_iff
import Theorems.hex_47.hex_d0.Thm_GlobalTheory_LatticeDensity_vol_units
import Theorems.hex_8e.hex_2b.Thm_GlobalTheory_LatticeDensity_vol_int
import Theorems.hex_8a.hex_a5.Thm_GlobalTheory_LatticeDensity_density_arith
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_5d.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualUnramifiedPlaces_one_lt_resCard
import Theorems.hex_bd.hex_8c.Thm_GlobalTheory_LatticeDensity_exists_coords
import Theorems.hex_e9.hex_09.Thm_GlobalTheory_LatticeDensity_exists_dual
import Theorems.hex_33.hex_e3.Thm_GlobalTheory_LatticeDensity_exists_norm
import Theorems.hex_54.hex_c3.Thm_GlobalTheory_LatticeDensity_exists_scaling
import Theorems.hex_d6.hex_4f.Thm_GlobalTheory_LatticeDensity_hR_add_left
import Theorems.hex_fe.hex_a6.Thm_GlobalTheory_LocalDensityCompare_continuous_q
import Theorems.hex_4a.hex_4a.Thm_GlobalTheory_LocalDensityCompare_fib_inter
import Theorems.hex_e2.hex_73.Thm_GlobalTheory_LocalDensityCompare_lcs
import Theorems.hex_b8.hex_0f.Thm_GlobalTheory_LocalDensityCompare_modTop
import Theorems.hex_5c.hex_40.Thm_GlobalTheory_LocalDensityCompare_topRing
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_d3.hex_ea.Thm_GlobalTheory_QuadFieldCriterion_isField_iff_no_residual_root
import Theorems.hex_69.hex_80.Thm_GlobalTheory_ResidueBoxVolume_measureReal_residueBox
import Theorems.hex_d6.hex_dd.Thm_GlobalTheory_SelfDualGenus_exists_generator
import Theorems.hex_90.hex_37.Thm_GlobalTheory_SelfDualGenus_finite_residueField_adicCompletionIntegers
import Theorems.hex_1b.hex_ee.Thm_GlobalTheory_fibre_mass_mul_units_eq
import Theorems.hex_36.hex_8e.Thm_GlobalTheory_ncard_sum_binary_form_ne_zero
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
noncomputable section
open GlobalTheory GlobalTheory.LatticeDensity
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.SelfDualLatticeCompare
namespace GlobalTheory.LatticeDensity
theorem _root_.solution (H : SelfDualLatticeActions.SelfDualLatticeLemmas) :
    SelfDualUnramifiedPlaces.LocalDensity := by
  intro F E _ _ _ _ _ σ hσ M hM J hJ v hu ψ _ m hm L hL μ hμ ν hν
  haveI := GlobalTheory.LocalDensityCompare.modTop (E := E) v
  haveI := GlobalTheory.LocalDensityCompare.topRing (E := E) v
  obtain ⟨_, _, _⟩ := GlobalTheory.LocalDensityCompare.lcs (E := E) v
  haveI : BorelSpace (Fv F v) := ⟨rfl⟩
  haveI : BorelSpace (Fv F v ⊗[F] E) := ⟨rfl⟩
  haveI := GlobalTheory.SelfDualGenus.finite_residueField_adicCompletionIntegers v
  haveI := hμ.1
  haveI := hν.1
  let L' : Submodule (SelfDualLatticeActions.OEv E v) (SelfDualLatticeActions.Wv E v M) := L
  have hL' : SelfDualLatticeActions.IsSelfDualLat v σ J L' :=
    ⟨hL.1, hL.2.1, fun y => (hL.2.2 y).trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩⟩
  obtain ⟨w, t, n, hw, hD, ht, hn⟩ := exists_generator v hσ hu
  obtain ⟨e, he1, he2, he3⟩ := exists_coords v hσ hJ hw hD ht hn hL'
    (H F E σ hσ M J hM hJ v hu L' hL').1 hm
  have hbox : {X : Fin 1 → Fin M → Fv F v ⊗[F] E | X 0 ∈ L} = box v e 0 := Set.ext he1
  have hq := SelfDualUnramifiedPlaces.one_lt_resCard F v
  have hN : 0 < SelfDualUnramifiedPlaces.resCard F v ^ m := zpow_pos (zero_lt_one.trans hq) _
  have a1 := vol_box v e μ _ hμ
    (fun x x' y => by
      simp only [BR, Pi.add_apply, hR_add_left, map_add, Finset.sum_add_distrib,
        AddChar.map_add_eq_mul])
    (fun y => by simp [BR, hR, Formalism.UG.hform]) m
    (fun y => (he3 y).trans (forall_congr' fun X => imp_congr_left (he1 X)))
  rw [show (Fintype.card (Fin M × Fin 2) : ℝ) / 2 = M by simp] at a1
  have a2 := vol_int v hm ν hν
  refine ⟨?_, ?_, fun fib hfib => ?_⟩
  · rw [hbox, ← a1, ofReal_measureReal (box_compact_open v e 0).1.measure_lt_top.ne]
  · rw [← a2]
    exact (ofReal_measureReal (ball_compact_open v 0).1.measure_lt_top.ne).symm

  obtain ⟨c, -, h1, h2⟩ := exists_dual v hσ hw hD ht hn
  have hfield := GlobalTheory.QuadFieldCriterion.isField_iff_no_residual_root F v (Fv F v ⊗[F] E) w t n hD (by rw [← ht, ← hn]; ring)
    (fun z => ⟨_, _, h1 z⟩) (fun a b h => by
      have := h2 a b
      rw [h, mul_zero, mul_zero, map_zero] at this
      exact ⟨this.1.symm, this.2.symm⟩)
  have hcount := GlobalTheory.ncard_sum_binary_form_ne_zero _ (IsLocalRing.residue _ t) (IsLocalRing.residue _ n)
    (by simpa only [map_sub, map_mul, map_pow, map_ofNat] using
      (hD.map (IsLocalRing.residue (v.adicCompletionIntegers F))).ne_zero)
    (SelfDualUnramifiedPlaces.eta F E v)
    (fun h => if_neg fun hf => hfield.1 hf h) (fun h => if_pos (hfield.2 h)) M
  have a4 := GlobalTheory.ResidueBoxVolume.measureReal_residueBox F v _ μ _ e {x | ∑ i : Fin M, (x (i, 0) ^ 2 +
    IsLocalRing.residue _ t * x (i, 0) * x (i, 1) + IsLocalRing.residue _ n * x (i, 1) ^ 2) ≠ 0}
  rw [card_residue] at hcount a4
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at a4
  have key : ∀ β : Fv F v, Valued.v β = 1 → fib β (box v e 0) =
      ENNReal.ofReal ((SelfDualUnramifiedPlaces.resCard F v ^ m) ^ ((1 / 2 : ℝ) - (M : ℝ)) *
        (1 - SelfDualUnramifiedPlaces.eta F E v ^ M * (SelfDualUnramifiedPlaces.resCard F v ^ M)⁻¹)) := by
    intro β hβ
    obtain ⟨b1, b2⟩ := GlobalTheory.fibre_mass_mul_units_eq F v _ μ ν _ (GlobalTheory.LocalDensityCompare.continuous_q v σ J) fib
      hfib (box v e 0) (box_compact_open v e 0).1 (box_compact_open v e 0).2 (fun u hu => by
        obtain ⟨a, ha, hN⟩ := exists_norm v hσ hw hD ht hn hu
        obtain ⟨T, t1, t2, t3, t4⟩ := exists_scaling v hσ hJ L' hu ha hN
        exact ⟨T, t1, t2, fun X => (he1 _).symm.trans ((t3 X).trans (he1 _)), t4⟩) β hβ
    rw [← ofReal_measureReal b1]
    congr 1
    refine density_arith hq hN a1 a2 (vol_units v ν) a4 hcount (b2.trans ?_)
    congr 1
    ext X
    have hy : ∀ y : Fin M × Fin 2 → v.adicCompletionIntegers F, (∀ i, e X i = y i) →
        (Valued.v (qR (Fv F v) σ J (X 0)) = 1 ↔ ∑ i : Fin M, (IsLocalRing.residue _ (y (i, 0)) ^ 2 +
          IsLocalRing.residue _ t * IsLocalRing.residue _ (y (i, 0)) *
            IsLocalRing.residue _ (y (i, 1)) +
          IsLocalRing.residue _ n * IsLocalRing.residue _ (y (i, 1)) ^ 2) ≠ 0) := by
      intro y hy
      have := valued_eq_one_iff v
        (∑ i : Fin M, (y (i, 0) ^ 2 + t * y (i, 0) * y (i, 1) + n * y (i, 1) ^ 2))
      simp only [map_sum, map_add, map_mul, map_pow] at this
      rw [← this, he2]
      simp only [hy]
      push_cast
      rfl
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (hy (fun i => ⟨e X i, h1 i⟩) fun _ => rfl).1 h2
      exact ⟨fun i => ⟨e X i, h1 i⟩, fun _ => rfl, h3⟩
    · rintro ⟨y, h1, h2⟩
      exact ⟨fun i => by rw [h1]; exact (y i).2, (hy y h1).2 h2⟩
  intro β hβ
  refine ⟨?_, fun s hs => ?_⟩
  · rw [GlobalTheory.LocalDensityCompare.fib_inter _ _ _ (hfib.1 β), hbox, key β hβ]
  · have hs1 : Valued.v s = 1 := by
      rw [← hβ] at hs ⊢
      exact Valuation.map_eq_of_sub_lt _ hs
    rw [hbox, key β hβ, key s hs1]
end GlobalTheory.LatticeDensity
