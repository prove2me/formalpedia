-- Prove2me | solution 1 for GlobalTheory.SectionLocal.exists_local_families
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T00:58:32.603875+00:00
-- url     : https://prove2.me/submissions/a0c11386-9448-4ef2-9eaf-d6f5699cedf1

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_0c.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderStatement
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_c4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsLinearIndependentDIffTrdegAdjoinEq
import Definitions.hex_63.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AeEvalCircleMapNeZero
import Definitions.hex_38.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AemeasurableFinsumSection
import Definitions.hex_1b.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AlgebraicCurves_AlgebraicIndependentFreeVar
import Definitions.hex_1e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IntegralAndRationalOfPolynomialGrowth
import Definitions.hex_52.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ContDiffEvalFun
import Definitions.hex_49.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsContinuousOnEmbeddings
import Theorems.hex_76.hex_f4.Thm_GlobalTheory_SectionLocal_exists_continuousOn_embeddings
import Theorems.hex_a9.hex_e7.Thm_GlobalTheory_SectionSum_bijOn_restrict
import Theorems.hex_ca.hex_7f.Thm_GlobalTheory_SectionSum_exists_ae_cons
import Theorems.hex_15.hex_d1.Thm_GlobalTheory_SectionSum_liftS_algebraMap
import Theorems.hex_32.hex_80.Thm_GlobalTheory_SectionSum_liftS_finite
import Theorems.hex_82.hex_c3.Thm_GlobalTheory_SectionSum_sImg_indep_finite
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_a0.hex_ec.Thm_GlobalTheory_coe_sphereRotation
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_79.hex_eb.Thm_GlobalTheory_existsUnique_ringHom_OmS
import Theorems.hex_e4.hex_a8.Thm_GlobalTheory_exists_linearIndependent_D_iff_trdeg_adjoin_eq
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_e5.hex_e4.Thm_P2M_GlobalTheory_ae_eval__ne_zero_pi_toSphere_2dc8d527f9ca
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_countable_mvPoly
import Theorems.hex_c5.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_succ
import Theorems.hex_0a.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_gpt_zero
import Theorems.hex_b2.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_succ
import Theorems.hex_94.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_T0_NPB_hImg_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.coe_sphereRotation
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.gpt_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_succ
attribute [local simp] ReciprocityTheory.ChartRestriction.G.T0.NPB.hImg_zero



set_option autoImplicit false
open GlobalTheory
open GlobalTheory.SectionLocal
open Filter Topology
open MeasureTheory ReciprocityTheory.ChartRestriction.G.T0 SectionSum
namespace GlobalTheory.SectionLocal
theorem _root_.solution (K Ω : Type) [Field K] [CharZero K] [Countable K] [Field Ω]
    [Algebra K Ω] (D N : ℕ) (j₀ : Fin (N + 1)) (w : Fin (N + 1) → Ω) (hw : w j₀ = 1)
    (hfg : (⊤ : IntermediateField K Ω).FG) (htr : Algebra.trdeg K Ω = D)
    (hw' : Algebra.trdeg K (IntermediateField.adjoin K (Set.range w)) = D) (sg : K →+* ℂ) :
    ∃ S : Set (Fin D → Metric.sphere (0 : EuclideanSpace ℂ (Fin (N + 1))) 1),
      MeasurableSet S ∧
      Measure.pi (fun _ => (volume : Measure (EuclideanSpace ℂ (Fin (N + 1)))).toSphere) S = 0 ∧
      ∀ t0 ∈ Sᶜ, ∃ U ∈ 𝓝 t0, ∃ (n : ℕ)
        (Q : Fin n → (Fin D → Metric.sphere (0 : EuclideanSpace ℂ (Fin (N + 1))) 1) → (Ω →+* ℂ)),
        (∀ k (a : Ω), ContinuousOn (fun t => Q k t a) (U ∩ Sᶜ)) ∧
        ∀ t ∈ U ∩ Sᶜ, Function.Injective (fun k => Q k t) ∧
          Set.range (fun k => Q k t) = {P : Ω →+* ℂ | P ∈ PT sg ∧ ∀ i, ∑ j,
            (t i : EuclideanSpace ℂ (Fin (N + 1))) j * P (w j) = 0} := by
  let x : Fin N → Ω := fun k => w (j₀.succAbove k)
  have hadj : IntermediateField.adjoin K (Set.range w) = IntermediateField.adjoin K (Set.range x) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove j₀ j
      · rw [hw]; exact one_mem _
      · exact IntermediateField.subset_adjoin K _ ⟨k, rfl⟩
    · apply IntermediateField.adjoin.mono
      rintro _ ⟨k, rfl⟩
      exact ⟨_, rfl⟩
  rw [hadj] at hw'
  have hJ := (exists_linearIndependent_D_iff_trdeg_adjoin_eq htr x).2 hw'
  obtain ⟨hinj, hfin⟩ := sImg_indep_finite K Ω D N j₀ x hfg htr hJ
  letI : Algebra (FractionRing (MvPolynomial (TVar D N) K)) (OmS Ω D N) := (liftS hinj).toAlgebra
  haveI := liftS_finite hinj hfin
  obtain ⟨s₀, hs₀⟩ := exists_ae_cons _ (Measure.toSphere_ne_zero _) D _
    (ae_eval₂_ne_zero_pi_toSphere K sg (D + 1) N)
  let F : (Fin D → Metric.sphere (0 : EuclideanSpace ℂ (Fin (N + 1))) 1) → TVar D N → ℂ :=
    fun t q =>
      ((Fin.cons s₀ t : Fin (D + 1) → Metric.sphere (0 : EuclideanSpace ℂ (Fin (N + 1))) 1) q.1 :
        EuclideanSpace ℂ (Fin (N + 1))) q.2
  have hF : Continuous F := by
    refine continuous_pi fun q => ?_
    obtain ⟨i, j⟩ := q
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [F, Fin.cons_zero]
      exact continuous_const
    · simp only [F, Fin.cons_succ]
      fun_prop
  let G : Set (TVar D N → ℂ) :=
    {τ | ∀ p : MvPolynomial (TVar D N) K, p ≠ 0 → MvPolynomial.eval₂ sg τ p ≠ 0}
  have hGm : MeasurableSet G := by
    haveI := NPB.countable_mvPoly (σ := TVar D N) (R := K)
    have : G = ⋂ p : MvPolynomial (TVar D N) K, ⋂ _ : p ≠ 0,
        {τ | MvPolynomial.eval τ (MvPolynomial.map sg p) ≠ 0} := by
      ext τ
      simp only [G, Set.mem_setOf_eq, Set.mem_iInter, MvPolynomial.eval_map]
    rw [this]
    exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ =>
      (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const).measurableSet
  refine ⟨(F ⁻¹' G)ᶜ, (hF.measurable hGm).compl, hs₀, ?_⟩
  rw [compl_compl]
  intro t0 ht0
  obtain ⟨U, hU, n, Q, hQc, hQ⟩ := exists_continuousOn_embeddings K (TVar D N) (OmS Ω D N) sg G
    (fun _ h => h) (F t0) ht0
  refine ⟨F ⁻¹' U, hF.continuousAt hU, n,
    fun k t => (Q k (F t)).comp (algebraMap Ω (OmS Ω D N)), fun k a => ?_, fun t ht => ?_⟩
  · exact (hQc k (algebraMap Ω (OmS Ω D N) a)).comp hF.continuousOn fun t ht => ht
  have hb := bijOn_restrict (K := K) j₀ x sg (F t) (fun Q hQ hrel => by
    letI : Algebra K ℂ := sg.toAlgebra
    let φ : Ω →ₐ[K] ℂ := { Q with commutes' := fun r => DFunLike.congr_fun hQ r }
    refine existsUnique_ringHom_OmS K Ω ℂ D N j₀ x (F t) φ htr ?_ hrel
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra h0
    exact ht.2 p h0 hp)
  obtain ⟨hQi, hQr⟩ := hQ (F t) ht
  have hset : Set.range (fun k => Q k (F t)) = {P | ∀ p : MvPolynomial (TVar D N) K,
      P (sHom (K := K) j₀ x p) = MvPolynomial.eval₂ sg (F t) p} := by
    rw [hQr]
    ext P
    refine forall_congr' fun p => ?_
    rw [← liftS_algebraMap hinj p]
    rfl
  rw [← hset] at hb
  refine ⟨fun k l hkl => hQi (hb.injOn ⟨k, rfl⟩ ⟨l, rfl⟩ hkl), ?_⟩
  have := hb.image_eq
  rw [← Set.range_comp] at this
  refine Eq.trans this ?_
  ext P
  simp only [Set.mem_setOf_eq, F, Fin.cons_succ]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [Fin.sum_univ_succAbove _ j₀, hw, map_one, mul_one]
end GlobalTheory.SectionLocal
