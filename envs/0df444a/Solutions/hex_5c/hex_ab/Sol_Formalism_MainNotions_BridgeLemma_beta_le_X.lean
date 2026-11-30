-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.beta_le_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:31:46.631699+00:00
-- url     : https://prove2.me/submissions/e8cfa055-dd6d-454a-bb6b-f01685155376

import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_b5.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaBoundOnBoundary
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Theorems.hex_dc.hex_95.Thm_Formalism_FourierDecayAlt_P_Sz1_prod_split
import Theorems.hex_43.hex_17.Thm_Formalism_FourierDecayAlt_P_Sz7_edge_bound
import Theorems.hex_52.hex_1e.Thm_Formalism_FourierDecayAlt_P_Sz7_prod_split
import Theorems.hex_6f.hex_7d.Thm_Formalism_FourierDecayAlt_P_Sz7_prodb_pos
import Theorems.hex_c4.hex_26.Thm_Formalism_FourierDecayAlt_P_Sz7_rho_nonneg
import Theorems.hex_bd.hex_9f.Thm_Formalism_FourierDecayAlt_P_betaFactorisation
import Theorems.hex_68.hex_5e.Thm_Formalism_FourierDecayAlt_P_edgeFactorBound
import Theorems.hex_fc.hex_b1.Thm_Formalism_FourierDecayAlt_P_nodeBound
import Theorems.hex_66.hex_70.Thm_Formalism_FourierDecayAlt_P_positionAfter
import Theorems.hex_13.hex_7e.Thm_Formalism_FourierDecayAlt_P_positionsBefore
import Theorems.hex_fd.hex_e1.Thm_Formalism_FourierDecayAlt_P_slotAt_true
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (c : Sz.Cfg) (de de' : ℕ → ℝ) (ka g T T' Y : ℝ) (l : ℕ) (h : c.Ok)
    (hw : Sz.IsWord c.k de) (hw' : Sz.IsWord c.k de') (hka0 : 0 < ka) (hg0 : 0 < g) (hT : 0 < T) (hT' : 0 < T')
    (hl : 1 ≤ l) (hlk : l + 2 ≤ c.k) (hne : de l ≠ de' l) (hY : Y ∈ c.cutI l) :
    0 < c.aeff ∧ g ^ c.m * c.be ka de de' T T' Y ≤
      (g ^ c.m * (ka ^ (c.m - 1))⁻¹ * c.prodb / c.aeff) *
        ((Real.sqrt (T * T'))⁻¹ * Real.exp c.vth * 8 * 3.3 * Real.sqrt c.k * Real.sqrt (14 / 5) *
          Real.sqrt ((c.v l + Y) / c.Del)) := by
  obtain ⟨_, _, _, hbe⟩ := P.betaFactorisation c de de' ka T T' Y l h hw hw' hT hT' hl hlk hne hY
  have hk4 : (4 : ℝ) ≤ c.k := by exact_mod_cast h.hk
  have hD := h.hDel
  have hD0 : 0 < c.Del := by linarith
  have hpb := P.Sz7.prodb_pos c h
  obtain ⟨hae, hUE⟩ := P.Sz7.edge_bound c de de' Y l h hw hw' hl hlk hY
  refine ⟨hae, ?_⟩
  have hNd := P.nodeBound c Y l h hl hlk hY
  have hNd0 : 0 ≤ c.Nd (-Y) := by
    simp only [Sz.Cfg.Nd]; exact prod_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hA := P.positionsBefore c de de' Y l h hw hw' hl hlk hY
  have hA0' : 0 ≤ ∏ i ∈ Ico 1 l, c.rho de de' (-Y) i :=
    prod_nonneg (fun i _ => P.Sz7.rho_nonneg c de de' Y l i h hlk hY)
  obtain ⟨-, hB⟩ := P.slotAt_true c de de' Y l h hw hw' hl hlk hne hY
  have hB0 := P.Sz7.rho_nonneg c de de' Y l l h hlk hY
  have hC : ∏ i ∈ Ico (l + 1) (c.k - 1), c.rho de de' (-Y) i ≤ 1 := by
    apply prod_le_one
    · intro i _; exact P.Sz7.rho_nonneg c de de' Y l i h hlk hY
    · intro i hi
      rw [mem_Ico] at hi
      exact P.positionAfter c de de' Y l i h hw hw' hl (by omega) (by omega) (Or.inl (by omega)) hY
  have hC0 : 0 ≤ ∏ i ∈ Ico (l + 1) (c.k - 1), c.rho de de' (-Y) i :=
    prod_nonneg (fun i _ => P.Sz7.rho_nonneg c de de' Y l i h hlk hY)
  have hE0 := P.Sz7.rho_nonneg c de de' Y l (c.k - 1) h hlk hY
  obtain ⟨hU0, -, -⟩ := P.edgeFactorBound c Y l h hl hlk hY
  have hd0 : 0 ≤ (c.v l + Y) / c.Del := by
    have := hY.1; apply div_nonneg <;> linarith
  have hsq : Real.sqrt (14 * (c.v l + Y) / (5 * c.Del)) =
      Real.sqrt (14 / 5) * Real.sqrt ((c.v l + Y) / c.Del) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; field_simp
  rw [hsq] at hB
  have hsd0 := Real.sqrt_nonneg ((c.v l + Y) / c.Del)
  rw [hbe, P.Sz7.prod_split _ c.k l hl hlk]
  generalize (∏ i ∈ Ico 1 l, c.rho de de' (-Y) i) = A at *
  generalize (∏ i ∈ Ico (l + 1) (c.k - 1), c.rho de de' (-Y) i) = Cc at *
  generalize c.rho de de' (-Y) l = B at *
  generalize c.rho de de' (-Y) (c.k - 1) = E at *
  generalize c.Nd (-Y) = Nd at *
  generalize c.U1 (-Y) = U at *
  generalize Real.sqrt ((c.v l + Y) / c.Del) = sd at *
  have hS : 0 < Real.sqrt (T * T') := Real.sqrt_pos.mpr (mul_pos hT hT')
  generalize Real.sqrt (T * T') = S at *
  have hsk : 0 ≤ Real.sqrt (c.k : ℝ) := Real.sqrt_nonneg _
  have hs145 : 0 ≤ Real.sqrt (14 / 5 : ℝ) := Real.sqrt_nonneg _
  have heth : 0 < Real.exp c.vth := Real.exp_pos _
  generalize Real.sqrt (c.k : ℝ) = sk at *
  generalize Real.sqrt (14 / 5 : ℝ) = s145 at *
  generalize Real.exp c.vth = eth at *
  have step : Nd * U * (A * (B * (Cc * E))) ≤
      (eth * c.prodb) * (8 / c.aeff) * (3.3 * sk) * (s145 * sd) := by
    have p1 : Nd * (U * E) ≤ (eth * c.prodb) * (8 / c.aeff) :=
      mul_le_mul hNd hUE (mul_nonneg hU0.le hE0) (by positivity)
    have p2 : Nd * (U * E) * A ≤ (eth * c.prodb) * (8 / c.aeff) * (3.3 * sk) :=
      mul_le_mul p1 hA hA0' (by positivity)
    have p3 : Nd * (U * E) * A * B ≤ (eth * c.prodb) * (8 / c.aeff) * (3.3 * sk) * (s145 * sd) :=
      mul_le_mul p2 hB hB0 (by positivity)
    have p4 : Nd * (U * E) * A * B * Cc ≤ Nd * (U * E) * A * B * 1 :=
      mul_le_mul_of_nonneg_left hC
        (mul_nonneg (mul_nonneg (mul_nonneg hNd0 (mul_nonneg hU0.le hE0)) hA0') hB0)
    calc Nd * U * (A * (B * (Cc * E))) = Nd * (U * E) * A * B * Cc := by ring
      _ ≤ _ := by linarith
  calc g ^ c.m * ((ka ^ (c.m - 1))⁻¹ * S⁻¹ * Nd * U * (A * (B * (Cc * E))))
      = g ^ c.m * (ka ^ (c.m - 1))⁻¹ * S⁻¹ * (Nd * U * (A * (B * (Cc * E)))) := by ring
    _ ≤ g ^ c.m * (ka ^ (c.m - 1))⁻¹ * S⁻¹ *
          ((eth * c.prodb) * (8 / c.aeff) * (3.3 * sk) * (s145 * sd)) :=
        mul_le_mul_of_nonneg_left step (by positivity)
    _ = _ := by ring
end Formalism.MainNotions.BridgeLemma
