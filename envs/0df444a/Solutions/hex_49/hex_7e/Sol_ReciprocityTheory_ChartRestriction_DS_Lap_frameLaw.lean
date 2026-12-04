-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.frameLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:46:07.921988+00:00
-- url     : https://prove2.me/submissions/28d7e9a9-9047-4d09-983f-d09a89c669f2

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_b4.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDeriv
import Definitions.hex_8c.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_GapNeed
import Definitions.hex_bd.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_LFSingleNe
import Definitions.hex_7f.hex_12.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_FrameForm
import Definitions.hex_97.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SIntEquiv
import Definitions.hex_66.hex_aa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_HaarUp
import Definitions.hex_4b.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HaarRightStatement
import Theorems.hex_32.hex_83.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_perEquiv
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_08.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_per_gap
import Theorems.hex_19.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_block_embedding_single
import Theorems.hex_a4.hex_e8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_block_embedding_skew_hermitian
import Theorems.hex_3a.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_conj_lie
import Theorems.hex_c6.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_exists_derived
import Theorems.hex_90.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_exp_conj_frame
import Theorems.hex_68.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_exp_embed
import Theorems.hex_3d.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_frame_mem_UW
import Theorems.hex_1d.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_lieN_facts
import Theorems.hex_03.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_parts
import Theorems.hex_ae.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_per_deriv
import Theorems.hex_37.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_per_lin
import Theorems.hex_c5.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_psiC_ne
import Theorems.hex_69.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_psiC_parts
import Theorems.hex_e5.hex_38.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_psiC_zero
import Theorems.hex_57.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_st_mem
import Theorems.hex_66.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecDeriv_decDeriv
import Theorems.hex_af.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_det
import Theorems.hex_c4.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_gapNeed
import Theorems.hex_82.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_hcTypeW_uRep
import Theorems.hex_74.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmC_good_genSub
import Theorems.hex_3c.hex_51.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_psiGen_mul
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
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution : FrameLawStatement := by
  intro k r ε u lam h H _ _ _ σ D E V T μ ι hσ hD _ _ _ hμ hcoef hp hq hgap hHC hGap z c Vp _ _ _ π μW μN
    P hP hB x₀ w ξ g hx₀ hg
  obtain ⟨hq0, hneed⟩ := gapNeed k r ε h hp hq hgap
  have hdd := S0.DecDeriv.decDeriv _ ε lam h T μ hHC hGap hneed hq0 hμ
  have hb := CurveContinuity.per_gap hgap
  have hh0 : 0 ≤ h := by
    have h1 := hgap.1
    have : 0 ≤ 3 * ((2 * r + k + 1 : ℕ) : ℝ) / 2 := by positivity
    have := le_max_left (3 * ((2 * r + k + 1 : ℕ) : ℝ) / 2)
      (1 + ((2 * r + k + 1 : ℕ) : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ))
    linarith
  have ha0 : 0 ≤ aExp ε h := div_nonneg hh0 (by positivity)
  have hgood : ∀ m : D, m ∈ genSub E V → TmGood ε σ x₀ ((w : D) : H) (aExp ε h) (m : H) :=
    fun m hm => tmC_good_genSub hσ hD hμ hcoef ha0 (fun wd v₁ v₂ => hdd wd v₁ v₂) hx₀ w hm
  have hT := hB.2.1
  obtain ⟨g₀, hg₀, hρ⟩ := hB.2.2.2.1
  obtain ⟨dρ, hdρ, hcap⟩ := EvaluationEquivalence.exists_derived _ hρ
  set l : D → Vp := fun m => coefL P μW μN (Formalism.MainNotions.S.psiGen k r z c) π σ x₀ ((w : D) : H) ξ g (m : H)
    with hl
  have hact : ∀ X : Mat k r, ∀ m ∈ genSub E V, actM E X m ∈ genSub E V := fun X m hm => by
    simp only [actM, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _
      (Submodule.mem_sInf.mpr fun S hS => hS.2 a b _ (Submodule.mem_sInf.mp hm S hS))
  let Λ : Mat k r → Module.End ℂ D := fun Z => actM E ((g * P⁻¹)⁻¹ * (g₀ * Z * g₀⁻¹) * (g * P⁻¹))
  have hΛ : ∀ Y1 Y2 : Mat k r, ∀ m ∈ genSub E V,
      l (Λ (Y1 + Complex.I • Y2) m) = l (Λ Y1 m) + Complex.I • l (Λ Y2 m) := fun Y1 Y2 m hm => by
    have e : Λ (Y1 + Complex.I • Y2) m = Λ Y1 m + Complex.I • Λ Y2 m := by
      simp only [Λ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, actM,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
        LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    rw [e]
    exact EvaluationEquivalence.per_lin hP hB hg hb ξ (hgood _ (hact _ m hm)) (hgood _ (hact _ m hm)) _
  have hfr : ∀ i j, frameE (g₀⁻¹ * g * P⁻¹) E i j = Λ (Matrix.single i j 1) := fun i j => by
    have e : (g * P⁻¹)⁻¹ * (g₀ * Matrix.single i j 1 * g₀⁻¹) * (g * P⁻¹) =
        (g₀⁻¹ * g * P⁻¹)⁻¹ * Matrix.single i j 1 * (g₀⁻¹ * g * P⁻¹) := by
      rw [Matrix.mul_assoc g₀⁻¹, Matrix.mul_inv_rev g₀⁻¹,
        Matrix.nonsing_inv_nonsing_inv _ (TransportGeo.uh_det hg₀.1)]
      simp only [Matrix.mul_assoc]
    simp only [Λ, e, frameE, actM]
    generalize g₀⁻¹ * g * P⁻¹ = Q
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]
  have hder : ∀ Y : Mat k r, Yᴴ * Formalism.QuantumDeterminants.Hpk k r + Formalism.QuantumDeterminants.Hpk k r * Y = 0 → ∀ m ∈ genSub E V,
      HasDerivAt (fun t : ℝ => per P μW μN (Formalism.MainNotions.S.psiGen k r z c) π (coefX σ x₀ ((w : D) : H) (m : H)) ξ
        (g₀ * NormedSpace.exp ((t : ℂ) • Y) * g₀⁻¹ * g)) (l (Λ Y m)) 0 := fun Y hY m hm => by
    have := EvaluationEquivalence.per_deriv hσ hD hx₀ hP hB hg hb ξ (EvaluationEquivalence.conj_lie hg₀.1 hY) m (hgood m hm)
      (hgood _ (hact _ m hm))
    simp only [EvaluationEquivalence.exp_conj_frame hg₀.1] at this
    exact this
  have h1W : (1 : Mat k r) ∈ Formalism.QuantumDeterminants.UWset k r z := (Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z).one_mem
  have h1N : (1 : Mat k r) ∈ Formalism.QuantumDeterminants.Nset k r := (Formalism.FourierDecayAlt.P.unipotent_radical_closed k r).one_mem
  have hπ := hcTypeW_uRep k r z u Vp π hB.1 hT hB.2.2.2.1
  have hN : ∀ Y : Mat k r, Y ∈ Base.N.levF (Base.levB k r) 0 →
      Formalism.QuantumDeterminants.Hpk k r * Yᴴ * Formalism.QuantumDeterminants.Hpk k r = -Y → ∀ m ∈ genSub E V,
      l (Λ Y m) = (Complex.I * ((EvaluationEquivalence.LF z c Y).re : ℂ)) • l m := fun Y h1 h2 m hm => by
    obtain ⟨hY, hf⟩ := EvaluationEquivalence.lieN_facts c hg₀ hT h1 h2
    refine (hder Y hY m hm).unique ?_
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * (Complex.I * ((EvaluationEquivalence.LF z c Y).re : ℂ))))
        (Complex.I * ((EvaluationEquivalence.LF z c Y).re : ℂ)) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const
        (Complex.I * ((EvaluationEquivalence.LF z c Y).re : ℂ)) (x := (0 : ℝ))).cexp
    refine (h3.smul_const (l m)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    have h4 := perEquiv k r u z c Vp π μW μN P hB (coefX σ x₀ ((w : D) : H) (m : H)) ξ g 1 h1W _ (hf t).1
    rw [Matrix.one_mul, (hf t).2, hπ.1.1] at h4
    exact h4
  have hW : ∀ A : Matrix (Fin k) (Fin k) ℂ, Aᴴ = -A → ∀ m ∈ genSub E V,
      l (Λ (EvaluationEquivalence.emb0 k r A) m) = dρ A (l m) := fun A hA m hm => by
    refine (hder _ (EvaluationEquivalence.block_embedding_skew_hermitian hA) m hm).unique ?_
    refine (hdρ A hA (l m)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    have hu : NormedSpace.exp ((t : ℂ) • A) ∈ Matrix.unitaryGroup (Fin k) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
        conjTranspose_smul, hA, Complex.star_def, Complex.conj_ofReal, smul_neg,
        ← Matrix.exp_add_of_commute _ _ (Commute.refl ((t : ℂ) • A)).neg_left, neg_add_cancel, NormedSpace.exp_zero]
    have h4 := perEquiv k r u z c Vp π μW μN P hB (coefX σ x₀ ((w : D) : H) (m : H)) ξ g _
      (EvaluationEquivalence.frame_mem_UW hg₀ hT hu) 1 h1N
    have h5 : Formalism.MainNotions.S.psiGen k r z c (1 : Mat k r) = 1 := by
      have h6 := Mult1.S0.A.psiGen_mul hB.1 c h1N h1N
      have h7 : Formalism.MainNotions.S.psiGen k r z c (1 : Mat k r) ≠ 0 := Complex.exp_ne_zero _
      rw [Matrix.one_mul] at h6
      exact (mul_right_eq_self₀.mp h6.symm).resolve_right h7
    rw [Matrix.mul_one, h5, one_smul] at h4
    simp only []
    rw [← map_smul, EvaluationEquivalence.exp_embed]
    exact h4
  refine ⟨g₀, fun i j => dρ (Matrix.single i j 1),
    fun a b => EvaluationEquivalence.psiC z c (Matrix.single (capIdx k r a) (capIdx k r b) 1), hg₀,
    fun a b hab m hm => ?_, fun a b _ hs => EvaluationEquivalence.psiC_zero z c hs, fun _ => ?_, fun i j m hm => ?_, hcap⟩
  · set Z : Mat k r := Matrix.single (capIdx k r a) (capIdx k r b) 1 with hZ
    have hZ1 : Z ∈ Base.N.levF (Base.levB k r) 0 := fun i j hij => by
      rw [hZ, Matrix.single_apply, if_neg]
      rintro ⟨rfl, rfl⟩
      have h8 : Base.levB k r (capIdx k r a) < Base.levB k r (capIdx k r b) := hab
      omega
    have hZ2 : Formalism.QuantumDeterminants.Hpk k r * Zᴴ * Formalism.QuantumDeterminants.Hpk k r ∈ Base.N.levF (Base.levB k r) 0 :=
      EvaluationEquivalence.st_mem hZ1
    obtain ⟨p1, p2, p3⟩ := EvaluationEquivalence.parts Z
    have m1 : ∀ s t : ℂ, s • (Z + t • (Formalism.QuantumDeterminants.Hpk k r * Zᴴ * Formalism.QuantumDeterminants.Hpk k r)) ∈
        Base.N.levF (Base.levB k r) 0 := fun s t i j hij => by
      simp only [Matrix.smul_apply, Matrix.add_apply, hZ1 i j hij, hZ2 i j hij, smul_zero, add_zero]
    show l (frameE _ E _ _ m) = _ • l m
    rw [hfr, ← hZ]
    conv_lhs => rw [p3]
    rw [hΛ _ _ m hm, hN _ (m1 _ _) p1 m hm, hN _ (m1 _ _) p2 m hm, smul_smul, ← add_smul,
      EvaluationEquivalence.psiC_parts]
    rfl
  · refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b _ => ?_
    split_ifs with hs
    · exact EvaluationEquivalence.psiC_ne hB.2.2.1 hT hs
    · exact one_ne_zero
  · set A : Matrix (Fin k) (Fin k) ℂ := Matrix.single i j 1 with hA
    have e1 : A = (1 / 2 : ℂ) • (A - Aᴴ) + Complex.I • ((-Complex.I / 2) • (A + Aᴴ)) := by
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      linear_combination (A a b + Aᴴ a b) / 2 * Complex.I_mul_I
    have s1 : ((1 / 2 : ℂ) • (A - Aᴴ))ᴴ = -((1 / 2 : ℂ) • (A - Aᴴ)) := by
      rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, ← smul_neg, neg_sub]; simp
    have s2 : ((-Complex.I / 2) • (A + Aᴴ))ᴴ = -((-Complex.I / 2) • (A + Aᴴ)) := by
      rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm, ← neg_smul]
      congr 1; simp; ring
    show l (frameE _ E _ _ m) = dρ A (l m)
    have e2 : (Matrix.single (capIdx k r (Capelli.wIdx k r i)) (capIdx k r (Capelli.wIdx k r j)) 1 : Mat k r) =
        EvaluationEquivalence.emb0 k r A := (EvaluationEquivalence.block_embedding_single i j).symm
    rw [hfr, e2]
    conv_lhs => rw [e1, map_add, map_smul _ Complex.I]
    rw [hΛ _ _ m hm, hW _ s1 m hm, hW _ s2 m hm]
    conv_rhs => rw [e1, map_add, map_smul _ Complex.I]
    rfl
end ReciprocityTheory.ChartRestriction.DS.Lap
