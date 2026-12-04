-- Prove2me | solution 1 for GlobalTheory.CellRed.amp_at_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:24:49.769334+00:00
-- url     : https://prove2.me/submissions/212820d1-05fc-40bd-8fe6-bec51e9a7d89

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_cc.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitalSquareEqHilbertSchmidtNormalisedVector
import Definitions.hex_4f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentHaarMeasureRatioStatement
import Definitions.hex_48.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutoffComputesBesselQuotientIntegral
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudesRelevantCellMonomialRep
import Theorems.hex_5f.hex_78.Thm_GlobalTheory_CellRed_inv_mem
import Theorems.hex_d2.hex_fb.Thm_GlobalTheory_CellRed_mul_mem
import Theorems.hex_83.hex_ae.Thm_GlobalTheory_CellRed_bessel_unip
import Theorems.hex_7f.hex_99.Thm_GlobalTheory_CellRed_gf_inv
import Theorems.hex_d8.hex_41.Thm_GlobalTheory_CellRed_monomial_of_pt
import Theorems.hex_c7.hex_7b.Thm_GlobalTheory_CellRed_relevant
import Theorems.hex_62.hex_68.Thm_GlobalTheory_CellRed_continuous_conj
import Theorems.hex_2a.hex_87.Thm_GlobalTheory_CellRed_conj_inv_conj
import Theorems.hex_98.hex_72.Thm_GlobalTheory_CellRed_quot_map
import Theorems.hex_aa.hex_a5.Thm_GlobalTheory_CellRed_haar_conj
import Theorems.hex_07.hex_51.Thm_GlobalTheory_CellRed_root_haar
import Theorems.hex_59.hex_c0.Thm_GlobalTheory_CellRed_exists_orbQuot
import Theorems.hex_5f.hex_c1.Thm_GlobalTheory_CellRed_psi_ne
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_73.hex_73.Thm_Formalism_FourierDecayAlt_P_C2x7_N_sub_S
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_ca.hex_d3.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_sigmaF
import Theorems.hex_82.hex_ee.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_N_sub_S
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ee.hex_f8.Thm_Formalism_QuantumDeterminants_dInv
import Theorems.hex_46.hex_8c.Thm_Formalism_QuantumDeterminants_gInv
import Theorems.hex_55.hex_a2.Thm_Formalism_QuantumDeterminants_gNonneg
import Theorems.hex_f6.hex_6e.Thm_Formalism_QuantumDeterminants_nSubgroup
import Theorems.hex_35.hex_6e.Thm_GlobalTheory_Amp_CutQuot_measurable_G
import Theorems.hex_41.hex_64.Thm_GlobalTheory_Amp_CutQuot_mul_mem_iff
import Theorems.hex_23.hex_33.Thm_GlobalTheory_Amp_CutQuot_null_of_stable
import Theorems.hex_0d.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_cloud
import Theorems.hex_ab.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_node
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_cloud
import Theorems.hex_a3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_node
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_node
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_node
attribute [local simp] PI.QnWCellW.cN_val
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
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.MainNotions.S Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellRed
variable {k r : ℕ}
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Finset
namespace GlobalTheory.CellRed
theorem _root_.solution : ∀ (D : D7) τ w w' θ (W : LocW D.R.k D.R.rS) (hW : GoodW D τ w w' θ W) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A₀ : LocS W) (hA : GoodS D lam0 A₀) (hT : 0 < Tr D w) (hT' : 0 < Tr D w'), 0 < θ → 0 < D.host.ka / gg D → ∀ γ p, RelPt D W.z W.z' γ p → ∀ θ' : ℝ, 0 < θ' → ∀ νR, RMeas D W γ θ' νR → ∃ (g₀ : MatKR D.R.k D.R.rS) (μR ν₀ : Measure (Mt D.R.k D.R.rS)) (ν : Measure (PairSp D.R.k D.R.rS)) (s : ℂ), CellData (toBessel D τ w w' θ W lam0 A₀ hW hA hT hT') W.μG g₀ μR ν₀ ν ∧ ν₀ {x | Matrix.of x ∉ UH (Hpk D.R.k D.R.rS)} = 0 ∧ (∀ l, DminN W.z W.z' γ l = DminN W.z W.z' g₀ l) ∧ ∀ (lam : Fin (2 * D.R.rS + D.R.k + 1) → ℝ) (A : LocS W), GoodS D lam A → A.J νR γ = s • A.J ν₀ g₀ := by
  intro D τ w w' θ W hW lam0 A₀ hA hT hT' _ hka γ p hp θ' hθ' νR hν
  obtain ⟨q, μ', ⟨n, hn, n', hn', g, rfl, hZ, μ₀, h0, h1, rfl⟩, hq⟩ := hν
  obtain ⟨hγ, -, hGf⟩ := hp
  have hk : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  set L := toBessel D τ w w' θ W lam0 A₀ hW hA hT hT' with hL
  have hz : inWb _ _ W.z := L.hz.1
  have hz' : inWb _ _ W.z' := L.hz'.1
  have hTz : 0 < Tz _ _ W.z := L.hz.2
  have hTz' : 0 < Tz _ _ W.z' := L.hz'.2
  have hG : IsHaarOn (UH (Hpk D.R.k D.R.rS)) W.μG := hW.2.2.2.2.2.2.1
  have hg : g ∈ UH (Hpk D.R.k D.R.rS) := by
    have e : g = n⁻¹ * (n * g * n') * n'⁻¹ := by
      rw [Matrix.mul_assoc n, Matrix.nonsing_inv_mul_cancel_left _ _ (unit_det hn.1),
        Matrix.mul_nonsing_inv_cancel_right _ _ (unit_det hn'.1)]
    rw [e]
    exact mul_mem (mul_mem (inv_mem hn.1) hγ) (inv_mem hn'.1)
  have hS := Formalism.FourierDecayAlt.P.Dx2.Rad.N_sub_S W.z hn
  have hS' := Formalism.FourierDecayAlt.P.Dx2.Rad.N_sub_S W.z' hn'
  rw [gInv _ _ _ _ hz hz' _ hS _ hS'] at hGf
  have hpos : 0 < Gf _ _ W.z W.z' g := lt_of_le_of_ne (gNonneg _ _ _ _ hz hz' hTz hTz' g hg) hGf.symm
  obtain ⟨⟨d, hd, hm⟩, d', hd', hm'⟩ := monomial_of_pt hg hZ
  have hii : g⁻¹⁻¹ = g := Matrix.nonsing_inv_nonsing_inv _ (unit_det hg)
  set μ : Measure (Mt D.R.k D.R.rS) := ENNReal.ofReal θ' • μ₀ with hμ
  have hc : 0 < (2 * D.host.ka / gg D / (2 * Real.pi)) ^ (rootPat q).card := by
    rw [mul_div_assoc 2 D.host.ka]; positivity
  obtain ⟨hH, hI⟩ := root_haar (μ := μ)
    (c := ENNReal.ofReal θ' * ENNReal.ofReal ((2 * D.host.ka / gg D / (2 * Real.pi)) ^ (rootPat q).card))
    hk hz' hz hTz' hTz (inv_mem hg) (by rw [gf_inv _ _ hg]; exact hpos) hd' hm'
    (mul_ne_zero (by simpa using hθ') (by simpa using hc))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (by
      have : μ₀ {x | Matrix.of x ∉ C6.Rset g⁻¹} = 0 := by
        unfold C6.Rset
        rw [hii]
        exact h0
      rw [hμ, Measure.smul_apply, this, smul_zero])
    (by rw [hμ, Measure.map_smul, h1, smul_smul])
  obtain ⟨ν, hν⟩ := exists_orbQuot L ENNReal.ofReal_ne_top hg hH (by positivity) hI
  have hR := haar_conj hg hH
  have hq₀ : IsQuotMeas W.μG μ (νR.map (lmulEquiv hn'.1)) := by
    have e1 : (fun x : Mt D.R.k D.R.rS => fun i j => (n'⁻¹ * Matrix.of x * n') i j) = conjM n'⁻¹ := by
      funext x
      unfold conjM
      rw [Matrix.nonsing_inv_nonsing_inv _ (unit_det hn'.1)]
    have e2 : (conjM n' ∘ conjM n'⁻¹ : Mt D.R.k D.R.rS → _) = id := by
      funext x
      have := conj_inv_conj (inv_mem hn'.1) x
      rwa [Matrix.nonsing_inv_nonsing_inv _ (unit_det hn'.1)] at this
    have := quot_map hn'.1 hG hq
    rwa [e1, Measure.map_smul, Measure.map_map (continuous_conj _).measurable (continuous_conj _).measurable, e2,
      Measure.map_id] at this
  have hconc : νR.map (lmulEquiv hn'.1) {x | Matrix.of x ∉ UH (Hpk D.R.k D.R.rS)} = 0 :=
    CutQuot.null_of_stable (R := {x | Matrix.of x ∈ C6.Rset g⁻¹})
      (T := fun s x => fun i j => (Matrix.of s * Matrix.of x) i j) hH.conc hH.ne_zero hq₀
      (CutQuot.measurable_G _ _).compl
      (fun s hs x hx h => hx ((CutQuot.mul_mem_iff hs.1.1 (Matrix.of x)).1 h)) hG.2.2.1
  refine ⟨g, μ.map (conjM g), νR.map (lmulEquiv hn'.1), ν,
    (psiS D W.z n / psiS D W.z 1) * star (psiS D W.z' n'⁻¹ / psiS D W.z' 1),
    ⟨hg, hpos, ⟨_, d, hd, hm⟩, relevant hz hz' hg hZ _, ⟨Formalism.FourierDecayAlt.P.Dx2.OrbJ.sigmaF hR, hR.ne_zero, hR.conc, hR.left⟩,
      hν, ?_⟩, hconc, fun l => ?_, fun lam A hA => ?_⟩
  · have e1 : (fun x : Mt D.R.k D.R.rS => fun i j => (g⁻¹ * Matrix.of x * g) i j) = conjM g⁻¹ := by
      funext x
      unfold conjM
      rw [hii]
    have e2 : (conjM g⁻¹ ∘ conjM g : Mt D.R.k D.R.rS → _) = id := funext (conj_inv_conj hg)
    rw [e1, Measure.map_map (continuous_conj _).measurable (continuous_conj _).measurable, e2, Measure.map_id]
    exact hq₀
  · unfold DminN
    split_ifs
    · exact dInv _ _ _ _ hz hz' _ hS _ hS' _ _
    · rfl
  · obtain ⟨-, hds, hB, hB', hv, -⟩ := hA
    have hae : ∀ᵐ x ∂νR, Matrix.of (lmulEquiv hn'.1 x) ∈ UH (Hpk D.R.k D.R.rS) :=
      (MeasurableEquiv.measurableEmbedding _).ae_map_iff.1 hconc
    unfold LocS.J ampJ
    rw [integral_map_equiv, smul_comm]
    congr 1
    refine Eq.trans (integral_congr_ae ?_) (integral_smul _ _)
    filter_upwards [hae] with x hx
    set y : MatKR D.R.k D.R.rS := Matrix.of (lmulEquiv hn'.1 x) with hy
    have ey : y = n' * Matrix.of x := rfl
    have ex : Matrix.of x = n'⁻¹ * y := by rw [ey, Matrix.nonsing_inv_mul_cancel_left _ _ (unit_det hn'.1)]
    have e1 : A.Φ (n * g * n' * Matrix.of x) = (psiS D W.z n / psiS D W.z 1) • A.Φ (g * y) := by
      rw [show n * g * n' * Matrix.of x = n * (g * y) by rw [ey]; simp only [Matrix.mul_assoc]]
      exact bessel_unip hds hB (psi_ne _ _ _) hv hn (mul_mem hg hx)
    have e2 : A.Φ' (Matrix.of x) = (psiS D W.z' n'⁻¹ / psiS D W.z' 1) • A.Φ' y := by
      rw [ex]
      exact bessel_unip hds hB' (psi_ne _ _ _) hv ((nSubgroup _ _).2.2 _ hn') hx
    rw [e1, e2]
    ext u
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, _root_.smul_apply,
      inner_smul_left, smul_smul, Complex.star_def]
    congr 1
    ring
end GlobalTheory.CellRed
