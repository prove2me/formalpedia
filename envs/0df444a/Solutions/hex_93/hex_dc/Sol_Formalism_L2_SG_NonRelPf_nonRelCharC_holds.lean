-- Prove2me | solution 1 for Formalism.L2.SG.NonRelPf.nonRelCharC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:45:29.517193+00:00
-- url     : https://prove2.me/submissions/3b0193d7-e44b-43f7-bc4f-72b345cf2057

import Mathlib
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_87.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp
import Definitions.hex_d5.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_NonRelCharCHolds
import Theorems.hex_03.hex_33.Thm_Formalism_L2_SG_NonRelPf_fvec_succ
import Theorems.hex_a2.hex_4d.Thm_Formalism_L2_SG_NonRelPf_nxt_map
import Theorems.hex_7d.hex_6e.Thm_Formalism_L2_SG_NonRelPf_mapFlag_Xa
import Theorems.hex_da.hex_5f.Thm_Formalism_L2_SG_NonRelPf_mapFlag_X
import Theorems.hex_88.hex_97.Thm_Formalism_L2_SG_NonRelPf_mem_map_iff
import Theorems.hex_87.hex_79.Thm_P2M_Formalism_L2_SG_NonRelPf___add_382caae8ea6c
import Theorems.hex_21.hex_1f.Thm_P2M_Formalism_L2_SG_NonRelPf___sum_b6e377df7700
import Theorems.hex_a1.hex_e3.Thm_P2M_Formalism_L2_SG_NonRelPf___star_334ce61a5b76
import Theorems.hex_fb.hex_c8.Thm_P2M_Formalism_L2_SG_NonRelPf___rat_77eab2dce473
import Theorems.hex_04.hex_46.Thm_Formalism_L2_SG_NonRelPf_hTfe
import Theorems.hex_45.hex_14.Thm_Formalism_L2_SG_NonRelPf_psi_rat
import Theorems.hex_9d.hex_40.Thm_P2M_Formalism_L2_SG_NonRelPf___sub_45a4ad2a5147
import Theorems.hex_2f.hex_66.Thm_Formalism_L2_SG_NonRelPf_trace_zero
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_fa.Thm_Formalism_L2_SG_NonRelPf_nexpE_isom
import Theorems.hex_fa.hex_8c.Thm_Formalism_L2_SG_NonRelPf_nexp_Xa
import Theorems.hex_44.hex_12.Thm_Formalism_L2_SG_NonRelPf_nexp_perp
import Theorems.hex_4e.hex_91.Thm_Formalism_L2_SG_NonRelPf_nexp_root
import Theorems.hex_eb.hex_b4.Thm_Formalism_L2_SG_Pf_nLamNinf_holds
import Theorems.hex_e8.hex_f8.Thm_Formalism_L2_SG_Pf_ratPt_holds
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Vanish2 Formalism.L2.SG.Pf.Level
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NonRelPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
open Formalism.L2.SG.TermOp.Vanish
namespace Formalism.L2.SG.NonRelPf
theorem _root_.solution : NonRelCharC := by
  intro D X Yf u u' t ht
  have hiso : t.lin ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := t.rep.2.2.1
  have hisoF : ∀ a b, (VS D).hT (t.lin a) (t.lin b) = (VS D).hT a b := hiso
  set F' := mapFlag t.lin hiso (X.Fu u') with hF'
  have hfr : t.frame = ⟨F', t.lin (X.Fu u').z⟩ := by
    unfold GTerm.frame mapLF; rw [dif_pos hiso]; rfl
  have hnr : ¬ Relevant D.host.F (X.Fu u) F' := by
    intro h; apply ht
    unfold GTerm.relevant TermDef.Term.relevant TermDef.IsRel
    refine ⟨t.frame, ⟨t.rep.2.2.2.2, rfl⟩, ?_⟩
    rw [hfr]; exact h
  unfold Relevant at hnr
  push Not at hnr
  obtain ⟨Y, ⟨hY1, hY2⟩, hne⟩ := hnr
  set ℓ := (X.Fu u).ell Y with hℓ
  set ℓ' := F'.ell Y with hℓ'
  set δ : D.host.E := (ℓ - ℓ') + star (ℓ - ℓ') with hδ
  have hδ0 : δ ≠ 0 := by
    intro h0
    apply hne
    have := trace_zero X h0
    unfold FlagG.dpsi
    rw [map_sub, sub_eq_zero] at this
    exact this
  have hδs : star δ = δ := by rw [hδ, star_add, star_star, add_comm]
  set N := Fintype.card (InfinitePlace X.B.I.F) with hN
  have hNpos : 0 < N := Fintype.card_pos
  have hg0 : (X.B.g : ℚ) ≠ 0 := by
    rw [X.g_eq]; push_cast
    exact mul_ne_zero (by exact_mod_cast (D.host.g_prime 0).ne_zero) (by exact_mod_cast (D.host.g_prime 1).ne_zero)
  set c : ℚ := (X.B.g : ℚ) / (2 * N) with hc
  set s : D.host.E := (c : D.host.E) * δ⁻¹ with hsdef
  have hs : star s = s := by rw [hsdef, star_mul', star_inv₀, hδs, star_ratCast]
  have hsδ : s * δ = c := by rw [hsdef, mul_assoc, inv_mul_cancel₀ hδ0, mul_one]

  set n := nexpE hY1 s with hn
  have hnI : n ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := nexpE_isom hY1 hs
  have hgtop : ∀ m : (VS D).V ≃ₗ[D.host.E] (VS D).V,
      Formalism.HermitianLatticesTheory.gmap m (⊤ : Submodule (𝓞 D.host.E) (VS D).V) = ⊤ := by
    intro m; unfold Formalism.HermitianLatticesTheory.gmap; rw [Submodule.map_top]; exact LinearMap.range_eq_top.2 m.surjective
  have horth : ∀ (G : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (y : (VS D).V),
      y ∈ orth (VS D) G.X → ∀ w ∈ G.X, (VS D).hT w y = 0 := by
    intro G y hy w hw
    simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker] at hy
    exact hy w hw
  have hnN : n ∈ NLam ⊤ (lf D (X.Fu u)) := by
    refine ⟨⟨hnI, hgtop n⟩, fun j x hx => nexp_Xa (s := s) hY1 j hx, fun x hx => nexp_perp (s := s) hY1 ?_⟩
    show ∀ w ∈ (X.Fu u).X, (VS D).hT w x = 0
    intro w hw
    simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    exact hx w hw
  obtain ⟨x, hx⟩ := ratPt_holds D X n hnI
  have hr1 : x.1 ∈ X.NinfU u := nLamNinf_holds D X u ⊤ x n hx hnN
  have hx' : RatLink X (t.pt⁻¹ * x * t.pt) (t.lin⁻¹ * n * t.lin) :=
    Vanish.ratLink_mul X (Vanish.ratLink_mul X (Vanish.ratLink_inv X t.rep.2.1) hx) t.rep.2.1
  set n' := t.lin⁻¹ * n * t.lin with hn'
  have hn'app : ∀ y, n' y = t.lin.symm (n (t.lin y)) := fun y => rfl
  have hsub : ∀ y, n' y - y = t.lin.symm (nexp Y s (t.lin y) - t.lin y) := by
    intro y; rw [hn'app, map_sub, LinearEquiv.symm_apply_apply]; rfl
  have hn'N : n' ∈ NLam ⊤ (lf D (X.Fu u')) := by
    refine ⟨⟨?_, hgtop n'⟩, fun j y hy => ?_, fun y hy => ?_⟩
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hiso) hnI) hiso
    · have h1 : t.lin y ∈ F'.Xa (j + 1) := by
        rw [hF', mapFlag_Xa]; exact Submodule.mem_map_of_mem hy
      have h2 := nexp_Xa (s := s) hY2 j h1
      rw [hF', mapFlag_Xa, mem_map_iff] at h2
      rw [hsub]; exact h2
    · have h1 : t.lin y ∈ perpS (VS D) F'.X := by
        show ∀ w ∈ F'.X, (VS D).hT w (t.lin y) = 0
        intro w hw
        rw [hF', mapFlag_X, mem_map_iff] at hw
        have := horth (X.Fu u') y hy _ hw
        rw [← hisoF (t.lin.symm w) y, LinearEquiv.apply_symm_apply] at this
        exact this
      have h2 := nexp_perp (s := s) hY2 h1
      rw [hF', mapFlag_X, mem_map_iff] at h2
      rw [hsub]; exact h2
  have hr2 : (t.pt⁻¹ * x * t.pt).1 ∈ X.NinfU u' := nLamNinf_holds D X u' ⊤ _ n' hx' hn'N
  refine ⟨x.1, ⟨hr1, hr2⟩, ?_⟩
  show X.psiInfU u x.1 ≠ X.psiInfU u' (t.pt⁻¹ * x * t.pt).1
  rw [psi_rat X u hx, psi_rat X u' hx']

  have key : ∀ a, (VS D).hT (X.fY a) (n (nxt X.eX (X.zu u) a)) = s * (X.Fu u).coefX (Y ((X.Fu u).fvec a.succ)) a := by
    intro a
    have e : nxt X.eX (X.zu u) a = (X.Fu u).fvec a.succ := by rw [fvec_succ, X.Fu_e, X.flagZVector]
    rw [e]
    exact nexp_root hY1 (X.fY a) a (fun b => by rw [X.Fu_e]; exact hTfe X a b)
      (by rw [X.flagZVector]; exact (X.zu_orth u a).2)
  have key' : ∀ a, (VS D).hT (X.fY a) (n' (nxt X.eX (X.zu u') a)) = s * F'.coefX (Y (F'.fvec a.succ)) a := by
    intro a
    have e : t.lin (nxt X.eX (X.zu u') a) = F'.fvec a.succ := by
      rw [fvec_succ, nxt_map t.lin, hF']
      simp only [mapFlag, X.Fu_e, X.flagZVector]
    rw [hn'app, ← hisoF (X.fY a), LinearEquiv.apply_symm_apply, e]
    exact nexp_root hY2 (t.lin (X.fY a)) a
      (fun b => by
        show (VS D).hT (t.lin (X.fY a)) (t.lin ((X.Fu u').e b)) = _
        rw [hisoF, X.Fu_e]; exact hTfe X a b)
      (by
        show (VS D).hT (t.lin (X.fY a)) (t.lin (X.Fu u').z) = 0
        rw [hisoF, X.flagZVector]; exact (X.zu_orth u' a).2)
  have hsum : ∀ (cf : Fin D.R.rS → D.host.E) (v : InfinitePlace X.B.I.F),
      (∑ a, (Φ X v (s * cf a) + star (Φ X v (s * cf a)))) = Φ X v (s * ((∑ a, cf a) + star (∑ a, cf a))) := by
    intro cf v
    simp_rw [← Φ_star, ← Φ_add]
    rw [← Φ_sum]
    congr 1
    rw [star_sum, Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [star_mul', hs]
  have hA : ∀ v, (∑ a, (Φ X v (s * (X.Fu u).coefX (Y ((X.Fu u).fvec a.succ)) a) +
      star (Φ X v (s * (X.Fu u).coefX (Y ((X.Fu u).fvec a.succ)) a)))) = Φ X v (s * (ℓ + star ℓ)) :=
    fun v => hsum (fun a => (X.Fu u).coefX (Y ((X.Fu u).fvec a.succ)) a) v
  have hA' : ∀ v, (∑ a, (Φ X v (s * F'.coefX (Y (F'.fvec a.succ)) a) +
      star (Φ X v (s * F'.coefX (Y (F'.fvec a.succ)) a)))) = Φ X v (s * (ℓ' + star ℓ')) :=
    fun v => hsum (fun a => F'.coefX (Y (F'.fvec a.succ)) a) v
  simp_rw [key, key']
  simp only [hA, hA']
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  intro heq
  have hd : (∑ v, 2 * (Real.pi : ℂ) * Complex.I * (Φ X v (s * (ℓ + star ℓ)) / (X.B.g : ℂ))) -
      (∑ v, 2 * (Real.pi : ℂ) * Complex.I * (Φ X v (s * (ℓ' + star ℓ')) / (X.B.g : ℂ))) =
      (Real.pi : ℂ) * Complex.I := by
    rw [← Finset.sum_sub_distrib]
    have hv : ∀ v, 2 * (Real.pi : ℂ) * Complex.I * (Φ X v (s * (ℓ + star ℓ)) / (X.B.g : ℂ)) -
        2 * (Real.pi : ℂ) * Complex.I * (Φ X v (s * (ℓ' + star ℓ')) / (X.B.g : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * ((c : ℂ) / (X.B.g : ℂ)) := by
      intro v
      have hΦ : Φ X v (s * (ℓ + star ℓ)) - Φ X v (s * (ℓ' + star ℓ')) = (c : ℂ) := by
        rw [← Φ_sub X, ← mul_sub]
        have : (ℓ + star ℓ) - (ℓ' + star ℓ') = δ := by rw [hδ, star_sub]; ring
        rw [this, hsδ, Φ_rat]
      rw [← mul_sub, ← sub_div, hΦ]
    rw [Finset.sum_congr rfl fun v _ => hv v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, hc]
    have hg0' : (X.B.g : ℂ) ≠ 0 := by exact_mod_cast hg0
    have hN0' : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    push_cast
    field_simp
  have h1 : Complex.exp ((Real.pi : ℂ) * Complex.I) = 1 := by
    rw [← hd, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_pi_mul_I] at h1
  norm_num at h1
end Formalism.L2.SG.NonRelPf
