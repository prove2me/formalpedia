-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.quotRaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:45:27.269618+00:00
-- url     : https://prove2.me/submissions/a0a2e4ba-7ff1-4fc9-a548-7260c350bf30

import Mathlib
import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
import Theorems.hex_96.hex_16.Thm_Formalism_L2_SG_Pf_WFL_fix_one
import Theorems.hex_7f.hex_15.Thm_Formalism_L2_SG_Pf_WFL_fix_mul
import Theorems.hex_1c.hex_40.Thm_Formalism_L2_SG_Pf_WFL_fix_inv
import Theorems.hex_bd.hex_82.Thm_Formalism_L2_SG_Pf_WFL_HNset_eq_NH
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.L2.SG.SplitPrimeNormLemmas
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution (hQK : QuotProdK) (hHN : LocHNProps) (hNU : NUnimodLoc) {ι : Type} [Fintype ι]
    {ε : ι → Fin (2 * r + k + 1) → Bool} (e f : ι → Fin r → Fin (2 * r + k + 1) → ℂ)
    (z : ι → Fin (2 * r + k + 1) → ℂ) (wf : ι → Fin k → Fin (2 * r + k + 1) → ℂ) {T : ℝ} (hT : 0 < T)
    (hF : ∀ v, IsFrameJ (ε v) (e v) (f v) (wf v) (z0v T (z v)))
    (muN muH nuQ : Measure (∀ v, Formalism.REAL.UJ (ε v)))
    (hN : SigmaFinite muN ∧ muN ≠ 0 ∧ muN {s | ∀ v, InN (ε v) (e v) (z v) (uMat (s v))}ᶜ = 0 ∧
      ∀ s ∈ {s : ∀ v, Formalism.REAL.UJ (ε v) | ∀ v, InN (ε v) (e v) (z v) (uMat (s v))}, muN.map (fun x => s * x) = muN)
    (hH : SigmaFinite muH ∧ muH ≠ 0 ∧ muH {s : ∀ v, Formalism.REAL.UJ (ε v) | ∀ v, (∀ a, uMat (s v) *ᵥ e v a = e v a) ∧
        (∀ a, uMat (s v) *ᵥ f v a = f v a) ∧ uMat (s v) *ᵥ z v = z v}ᶜ = 0 ∧
      ∀ s ∈ {s : ∀ v, Formalism.REAL.UJ (ε v) | ∀ v, (∀ a, uMat (s v) *ᵥ e v a = e v a) ∧
        (∀ a, uMat (s v) *ᵥ f v a = f v a) ∧ uMat (s v) *ᵥ z v = z v}, muH.map (fun x => s * x) = muH)
    (hW : ∀ F : (∀ v, Formalism.REAL.UJ (ε v)) → ENNReal, Measurable F →
      ∫⁻ x, F x ∂(Measure.pi fun v => Formalism.REAL.muG (ε v)) =
        ∫⁻ x, (∫⁻ s, F (s * x) ∂((muN.prod muH).map (fun p => p.1 * p.2))) ∂nuQ) :
    ∃ (μS νl : ∀ v, Measure (Formalism.REAL.UJ (ε v))) (C : ENNReal), C ≠ 0 ∧ C ≠ ⊤ ∧
      (∀ v, IsLocHaar (HNset (ε v) (e v) (f v) (wf v) (z0v T (z v)) (zBv k r T)) (μS v) ∧ IsLocQuot (μS v) (νl v)) ∧
      ∀ F : ∀ v, Formalism.REAL.UJ (ε v) → ENNReal, (∀ v, Measurable (F v)) →
        (∀ v, ∀ s ∈ HNset (ε v) (e v) (f v) (wf v) (z0v T (z v)) (zBv k r T), ∀ x, F v (s * x) = F v x) →
        ∫⁻ x, ∏ v, F v (x v) ∂nuQ = C * ∏ v, ∫⁻ y, F v y ∂(νl v) := by
  have hc : (((Real.sqrt T)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    have : (Real.sqrt T)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hT).ne'
    exact_mod_cast this
  set N : ∀ v, Set (Formalism.REAL.UJ (ε v)) := fun v => {g | InN (ε v) (e v) (z v) (uMat g)} with hNdef
  set H : ∀ v, Set (Formalism.REAL.UJ (ε v)) := fun v => {g | (∀ a, uMat g *ᵥ e v a = e v a) ∧
    (∀ a, uMat g *ᵥ f v a = f v a) ∧ uMat g *ᵥ z v = z v} with hHdef
  have hP := fun v => hHN k r (ε v) (e v) (f v) (wf v) (z0v T (z v)) (z v) _ (hF v) hc rfl
  have hpiN : Set.pi Set.univ N = {s : ∀ v, Formalism.REAL.UJ (ε v) | ∀ v, InN (ε v) (e v) (z v) (uMat (s v))} := by
    ext s; simp [Set.mem_pi, hNdef]
  have hpiH : Set.pi Set.univ H = {s : ∀ v, Formalism.REAL.UJ (ε v) | ∀ v, (∀ a, uMat (s v) *ᵥ e v a = e v a) ∧
      (∀ a, uMat (s v) *ᵥ f v a = f v a) ∧ uMat (s v) *ᵥ z v = z v} := by
    ext s; simp [Set.mem_pi, hHdef]
  have hN' := hN; rw [← hpiN] at hN'
  have hH' := hH; rw [← hpiH] at hH'
  obtain ⟨μS, νl, C, hC0, hCt, hloc, hK⟩ := hQK ι (fun _ => 2 * r + k + 1) ε N H
    (fun v => (hP v).1) (fun v => (hP v).2.1) (fun v => (hP v).2.2.1)
    (fun v => ⟨fix_one, fun a ha b hb => fix_mul ha hb, fun a ha => fix_inv ha⟩)
    (fun v h hh m hm => (hP v).2.2.2 h hh m hm)
    (fun v μ h1 h2 h3 h4 => hNU k r (ε v) (e v) (f v) (wf v) (z0v T (z v)) (z v) _ (hF v) hc rfl μ h1 h2 h3 h4)
    muN muH nuQ hN' hH' hW
  have hset : ∀ v, {s : Formalism.REAL.UJ (ε v) | ∃ m ∈ N v, ∃ h ∈ H v, s = m * h} =
      HNset (ε v) (e v) (f v) (wf v) (z0v T (z v)) (zBv k r T) := by
    intro v; ext s; exact (HNset_eq_NH hHN hT (hF v) s).symm
  refine ⟨μS, νl, C, hC0, hCt, fun v => ?_, fun F hFm hFi => hK F hFm fun v m hm h hh x => ?_⟩
  · obtain ⟨⟨h1, h2, h3, h4⟩, hq⟩ := hloc v
    rw [hset v] at h3 h4
    exact ⟨⟨h1, h2, h3, h4⟩, hq⟩
  · refine hFi v (m * h) ?_ x
    rw [← hset v]; exact ⟨m, hm, h, hh, rfl⟩
end Formalism.L2.SG.Pf.WFL
