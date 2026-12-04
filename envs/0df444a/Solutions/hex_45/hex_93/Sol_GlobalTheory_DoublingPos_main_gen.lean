-- Prove2me | solution 1 for GlobalTheory.DoublingPos.main_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:18:59.763735+00:00
-- url     : https://prove2.me/submissions/68fe02b8-c653-4332-a255-69d9478cb4f5

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FiniteDimKStableSubspaceKFiniteLie
import Definitions.hex_1c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticOnNhdOrbitPolStatement
import Definitions.hex_64.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverUpqClosureExpTopAndCartanStatement
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_57.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStableStatement
import Definitions.hex_d6.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerExpJointHarmPosStatement
import Definitions.hex_b8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructureStatement
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_c1.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirCentralAndOnHighestWeightStatement
import Definitions.hex_c2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesIntegrableCoefficientProjectorStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockModelDualPairCasimirApplyStatement
import Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasimirNumberIdentityDualPair
import Definitions.hex_a9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbedsOfLowestTypeStatement
import Definitions.hex_e5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypesJointHarmonicShapeStatement
import Definitions.hex_d3.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleCoverUpqKsetGeneratedByExpStatement
import Definitions.hex_cb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairKEquivariantOfLieAlgebraCompatStatement
import Definitions.hex_ce.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoublingCoefficientsVanishOfOneVanishesStatement
import Definitions.hex_68.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfPositiveCoeffOrthogonalEmbeddingsStatement
import Definitions.hex_07.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjointStatement
import Definitions.hex_d7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnerEqOfIrreducibleStatement
import Definitions.hex_12.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnalyticOnNhdOrbitOfDerivSeqNormEqStatement
import Definitions.hex_cf.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InnerCoeffEqOfIsometricAnalyticModulesStatement
import Definitions.hex_5f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoublingIntegralJointHarmonicPos
import Theorems.hex_86.hex_88.Thm_GlobalTheory_DoublingPos_inner_opE
import Theorems.hex_88.hex_70.Thm_GlobalTheory_DoublingPos_continuous_mcoef
import Theorems.hex_ef.hex_ec.Thm_GlobalTheory_DoublingPos_continuous_eFun
import Theorems.hex_31.hex_f8.Thm_GlobalTheory_DoublingPos_integrable_mcoef
import Theorems.hex_27.hex_12.Thm_GlobalTheory_DoublingPos_exists_coeff_ne_zero
import Theorems.hex_52.hex_d2.Thm_GlobalTheory_DoublingPos_fock_der
import Theorems.hex_d5.hex_01.Thm_GlobalTheory_DoublingPos_fock_analytic
import Theorems.hex_b0.hex_0f.Thm_GlobalTheory_DoublingPos_analytic_of_isom
import Theorems.hex_3a.hex_ab.Thm_GlobalTheory_DoublingPos_exists_isHW
import Theorems.hex_2e.hex_c5.Thm_GlobalTheory_DoublingPos_casimir_compact
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5b.hex_29.Thm_GlobalTheory_CoefProjector_continuous_eFun
import Theorems.hex_cb.hex_93.Thm_GlobalTheory_CoefProjector_inner_opE
import Theorems.hex_33.hex_d8.Thm_GlobalTheory_DSProj_continuous_eFun
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_94.hex_09.Thm_GlobalTheory_FockEmbExp_smul_mem
import Theorems.hex_34.hex_d0.Thm_GlobalTheory_HolDS_InU_mul
import Theorems.hex_06.hex_35.Thm_GlobalTheory_T_coverUpq_closure_exp_top_and_cartan
import Theorems.hex_77.hex_0d.Thm_GlobalTheory_T_discreteSeries_integrableCoefficient_projector
import Theorems.hex_30.hex_4e.Thm_GlobalTheory_T_exists_injective_intertwiner_of_lowest_type
import Theorems.hex_d2.hex_b4.Thm_GlobalTheory_T_fockHarmonics_graded_compactStable
import Theorems.hex_0a.hex_f8.Thm_GlobalTheory_T_fockModel_dualPair_casimir_apply
import Theorems.hex_38.hex_a0.Thm_GlobalTheory_T_fockOperators_lie_representation_commute
import Theorems.hex_55.hex_0b.Thm_GlobalTheory_T_inner_act_eq_inner_act_adjZ_of_hasDerivAt
import Theorems.hex_d6.hex_be.Thm_GlobalTheory_T_inner_coeff_eq_of_isometric_analytic_modules
import Theorems.hex_8d.hex_b3.Thm_GlobalTheory_T_inner_eq_of_irrGK_of_inner_hw_eq
import Theorems.hex_13.hex_01.Thm_GlobalTheory_T_inner_expt_jointHarm_real_pos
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MeasureTheory Matrix
open GlobalTheory.RealPar.KStabLie
noncomputable section
open GlobalTheory GlobalTheory.DoublingPos
variable {p q r s : ℕ}
variable {T0 : GrpData (p * r + q * s) (p * s + q * r)} {T1 : GrpData p q} {T2 : GrpData r s}
namespace GlobalTheory.DoublingPos
theorem _root_.solution (X : ProvA) (H2 : admH2 X) (DS1 : DiscreteSeriesBlattner X) (DualityBasisChange : DiscreteSeriesPositivity X) (Q5 : admQ5 X)
    (Q6 : CoverHaarIntegration X) (Q7 : admQ7) (Q8 : admQ8) (lam : Ix p q → ℚ) (lam' : Ix r s → ℚ) (hn : 1 ≤ p + q)
    (hl : IsParam lam) (hl' : IsParam lam') (hJ : JointShape p q r s (blattner lam) (blattner lam'))
    (hge : GapGe lam (rangeOfSeventhSum p q)) (hgt : GapGt lam (((p + q : ℕ) : ℝ) ^ 3))
    (hnum : normSq lam' - rhoSq (r + s) = normSq lam - rhoSq (p + q) -
      ((p + q : ℕ) : ℚ) * ((r + s : ℕ) : ℚ) * (((r + s : ℕ) : ℚ) - ((p + q : ℕ) : ℚ)) / 4) :
    ARi X lam lam' := by
  set F := X.fock p q r s with hF
  set D := X.ds p q lam with hD
  obtain ⟨hsp, hK1, -, -⟩ := GlobalTheory.T.fockHarmonics_graded_compactStable p q r s (jointHarm p q r s) (Or.inr (Or.inr rfl))
  have hspm : ∀ P, P ∈ Submodule.span ℂ (jointHarm p q r s) → P ∈ jointHarm p q r s := fun P hP => by
    rw [← hsp]; exact hP
  constructor
  · obtain ⟨P, hP, hP0⟩ := exists_isHW (((H2 p q r s).2.2.2.2.1 _ _).1 hJ)
    have hn0 : ‖F.ι P‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      exact fun h => hP0 (F.ι_inj (by rw [h, map_zero]))
    have hc : ((‖F.ι P‖⁻¹ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast inv_ne_zero hn0
    have hQ := Submodule.smul_mem _ ((‖F.ι P‖⁻¹ : ℝ) : ℂ) hP
    refine ⟨((‖F.ι P‖⁻¹ : ℝ) : ℂ) • P, hspm _ hQ.2, ⟨smul_ne_zero hc hP0, hQ.1.1⟩,
      ⟨smul_ne_zero hc hP0, hQ.1.2⟩, ?_⟩
    rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hn0
  intro Φ v hΦ hv
  obtain ⟨hint, hproj⟩ := GlobalTheory.T.discreteSeries_integrableCoefficient_projector X DualityBasisChange Q6 p q lam hl _ hge le_rfl v hv
  obtain ⟨hproj, -⟩ := hproj (fockRep F)
  have hm := integrable_mcoef D v hint
  have hd : (D.fdeg : ℂ) ≠ 0 := by exact_mod_cast D.fdeg_pos.ne'
  have hop : ∀ z, inner ℂ z (opE (X.grp p q) (fockRep F).π (eFun D v) (F.ι Φ)) =
      (D.fdeg : ℂ) * ∫ g, inner ℂ z ((fockRep F).π g (F.ι Φ)) * star (mcoef D v g) ∂(X.grp p q).haar := by
    intro z
    rw [inner_opE _ (fockRep F) hint (continuous_eFun D v), ← integral_const_mul]
    congr 1
    funext g
    simp only [eFun]
    ring
  set x₀ := opE (X.grp p q) (fockRep F).π (eFun D v) (F.ι Φ) with hx₀
  have horth : inner ℂ x₀ (F.ι Φ - x₀) = 0 := (hproj (F.ι Φ)).2 _ (hproj (F.ι Φ)).1
  have hin : inner ℂ (F.ι Φ) x₀ = ((‖x₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_sub_right, sub_eq_zero] at horth
    rw [← inner_conj_symm, horth, inner_self_eq_norm_sq_to_K]
    simp
  have hZ : ∫ g, inner ℂ (F.ι Φ) ((fockRep F).π g (F.ι Φ)) * star (mcoef D v g) ∂(X.grp p q).haar =
      ((‖x₀‖ ^ 2 / D.fdeg : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, ← hin, hop, mul_div_cancel_left₀ _ hd]
  have hΦ0 : F.ι Φ ≠ 0 := by
    intro h
    have := hΦ.2.2.2
    rw [h, norm_zero] at this
    exact zero_ne_one this
  refine ⟨?_, hZ, ?_, fun hc => ?_⟩
  · refine Integrable.mono' hm.norm
      ((continuous_const.inner ((fockRep F).cont (F.ι Φ))).mul (continuous_mcoef D v).star).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => ?_)
    rw [norm_mul, norm_star]
    refine mul_le_of_le_one_left (norm_nonneg _) ((norm_inner_le_norm _ _).trans ?_)
    have := (fockRep F).isom g (F.ι Φ)
    rw [show ‖F.π (g, 1) (F.ι Φ)‖ = ‖F.ι Φ‖ from this, hΦ.2.2.2, mul_one]
  · change 0 < ‖x₀‖
    rw [norm_pos_iff]
    intro h0
    refine exists_coeff_ne_zero hn (X.grp p q) (fockRep F) D.U (polMod p q r s) D.HK F.ι D.ι D.ι_inj
      (fock_der F) D.der hΦ.2.1 hv.1 hΦ0 (Submodule.span ℂ (jointHarm p q r s))
      (Submodule.subset_span hΦ.1) hK1 (fun Y hY w hw => ?_)
      (fun Y hY w hw => (DualityBasisChange p q lam hl _ hge le_rfl).1 Y hY _ ⟨w, hw, rfl⟩) hm (fun z => ?_)
    · by_cases hw0 : w = 0
      · simp [hw0]
      · have := GlobalTheory.T.inner_expt_jointHarm_real_pos p q r s _ _ _ F Y hY w (hspm w hw) hw0
        exact ⟨this.1, this.2.le⟩
    · have := hop z
      rw [h0, inner_zero_right] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hd
  · obtain ⟨hr', hc', -⟩ := DS1 r s lam' hl'
    obtain ⟨hr, hcD, -⟩ := DS1 p q lam hl
    obtain ⟨w, hw, hw0⟩ := exists_isHW hr'
    have h2 : casimir (fockAct2 p q r s) Φ = _ := casimir_compact hc (fockAct2 p q r s) _
      (GlobalTheory.T.fockOperators_lie_representation_commute p q r s).2.2.1 (X.ds r s lam').HK.lie hΦ.2.2.1.2 hw hw0 (hc' w)
    have h1 : casimir (fockAct1 p q r s) Φ = (((normSq lam - rhoSq (p + q) : ℚ)) : ℂ) • Φ := by
      rw [GlobalTheory.T.fockModel_dualPair_casimir_apply, sub_eq_iff_eq_add, ← add_smul, hnum] at h2
      rw [h2]
      congr 1
      push_cast
      ring
    have hirr : IrrGK D.HK :=
      (((Q5 p q hn).1 D.U ⟨D.nontriv, D.irred⟩).2.2 D.HK D.ι ⟨D.ι_inj, D.ι_range, D.der⟩).2
    obtain ⟨e, -, hev, he⟩ := GlobalTheory.T.exists_injective_intertwiner_of_lowest_type Q7 Q8 p q lam hl hgt
      (ugk _ (fockRep F) (polMod p q r s) F.ι F.ι_inj (fock_der F)) (ugk _ D.U D.HK D.ι D.ι_inj D.der)
      Φ v hΦ.2.1 hv.1 h1 (hcD v) hirr
    let e' : D.HK.V →ₗ[ℂ] Pol p q r s := e
    have hev' : e' v = Φ := hev
    have he' : ∀ Z x, e' (D.HK.act Z x) = fockAct1 p q r s Z (e' x) := he
    let j : D.HK.V →ₗ[ℂ] (fockRep F).H := F.ι ∘ₗ e'
    have hj : ∀ x, j x = F.ι (e' x) := fun _ => rfl
    have hdj : ∀ Y ∈ upq p q, ∀ x, HasDerivAt (fun t : ℝ => (fockRep F).π ((X.grp p q).expt (t • Y)) (j x))
        (j (D.HK.act Y x)) 0 := by
      intro Y hY x
      rw [hj, hj, he']
      exact fock_der F Y hY _
    have hiso := GlobalTheory.T.inner_eq_of_irrGK_of_inner_hw_eq p q D.HK _ _ j D.ι (GlobalTheory.T.inner_act_eq_inner_act_adjZ_of_hasDerivAt p q _ _ D.HK j hdj)
      (GlobalTheory.T.inner_act_eq_inner_act_adjZ_of_hasDerivAt p q _ _ D.HK D.ι D.der) D.ι_inj hirr _ v hv.1 hr (by
        rw [hj, hev', inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hΦ.2.2.2, hv.2])
    have han : ∀ Y ∈ upq p q, ∀ x, AnalyticOnNhd ℝ
        (fun t : ℝ => (fockRep F).π ((X.grp p q).expt (t • Y)) (j x)) Set.univ :=
      fun Y hY x => fock_analytic F hY _
    have hco := GlobalTheory.T.inner_coeff_eq_of_isometric_analytic_modules p q _ (GlobalTheory.T.coverUpq_closure_exp_top_and_cartan p q hn _).1 (fockRep F) D.U D.HK j D.ι hdj D.der han
      (analytic_of_isom _ (fockRep F) D.U D.HK j D.ι hdj D.der han hiso) hiso
    have hZ1 : ∫ g, inner ℂ (F.ι Φ) ((fockRep F).π g (F.ι Φ)) * star (mcoef D v g) ∂(X.grp p q).haar =
        (((D.fdeg)⁻¹ : ℝ) : ℂ) := by
      have h3 := (D.schur (D.ι v) (D.ι v)).2
      rw [hv.2] at h3
      rw [show (D.fdeg)⁻¹ = 1 ^ 2 * 1 ^ 2 / D.fdeg by simp, ← h3, ← integral_complex_ofReal]
      congr 1
      funext g
      have := hco g v v
      rw [hj, hev'] at this
      rw [this, mcoef, Complex.star_def, Complex.mul_conj']
      simp
    refine ⟨?_, hZ1⟩
    change x₀ = F.ι Φ
    have hx1 : ‖x₀‖ ^ 2 = 1 := by
      rw [hZ1] at hZ
      have h4 : (D.fdeg)⁻¹ = ‖x₀‖ ^ 2 / D.fdeg := by exact_mod_cast hZ
      have := D.fdeg_pos.ne'
      field_simp at h4
      exact h4.symm
    rw [eq_comm, ← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, horth, inner_sub_right, hin,
      hx1, inner_self_eq_norm_sq_to_K, hΦ.2.2.2]
    simp
end GlobalTheory.DoublingPos
