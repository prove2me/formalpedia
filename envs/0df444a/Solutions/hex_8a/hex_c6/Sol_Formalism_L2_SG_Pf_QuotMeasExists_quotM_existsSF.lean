-- Prove2me | solution 1 for Formalism.L2.SG.Pf.QuotMeasExists.quotM_existsSF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:28:15.279076+00:00
-- url     : https://prove2.me/submissions/42d47fb2-6738-430d-801b-ae1ad6ee1475

import Mathlib
import Definitions.hex_01.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_WeilIndicatorMeasures_MeasurableUnitMulIndicator
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
import Theorems.hex_d8.hex_97.Thm_Formalism_L2_SG_Pf_QuotMeasExists_isClosed_Hs
import Theorems.hex_b2.hex_dd.Thm_Formalism_L2_SG_Pf_QuotMeasExists_continuous_mulQ
import Theorems.hex_2f.hex_fb.Thm_Formalism_L2_SG_Pf_QuotMeasExists_continuous_lmulQ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d0.hex_d9.Thm_Formalism_L2_SG_Pf_Weil_QuotInt_exists_fib_eq_one
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_18.hex_0d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_ModW_continuous_lmulQ
import Theorems.hex_af.hex_2f.Thm_PI_QuotSetU_UnitaryGroupMassFormula_ModW_isClosedEmbedding_val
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
open MeasureTheory Topology
open scoped ENNReal
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.QuotMeasExists
variable {m : ℕ}
variable {G S : Set (Matrix (Fin m) (Fin m) ℂ)}
namespace Formalism.L2.SG.Pf.QuotMeasExists
theorem _root_.solution (hG : PI.IsMatGroup G) (hS : PI.IsMatGroup S) (hSG : S ⊆ G)
    {μG μS : Measure (PI.MtM m)} (hμG : PI.IsHaarOnM G μG) (hμS : PI.IsHaarOnM S μS) :
    ∃ ν : Measure (PI.MtM m), SFinite ν ∧ PI.IsQuotM μG μS ν := by
  classical
  have : Fact (PI.IsMatGroup G) := ⟨hG⟩
  obtain ⟨hGsf, -, hGcon, hGinv⟩ := hμG
  obtain ⟨hSsf, hSne, hScon, hSinv⟩ := hμS
  have := hGsf
  have := hSsf
  set H := Hs G S hS hSG with hH
  have hHc : IsClosed (H : Set (Gt G)) := isClosed_Hs G S hS hSG
  have : LocallyCompactSpace H := hHc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology _
  have : SigmaCompactSpace H := sigmaCompactSpace_of_locallyCompact_secondCountable
  let e : H → PI.MtM m := fun h => h.1.1
  have hce : IsClosedEmbedding e := (isClosedEmbedding_val G).comp hHc.isClosedEmbedding_subtypeVal
  have he : MeasurableEmbedding e := hce.measurableEmbedding
  have hrange : Set.range e = {x | Matrix.of x ∈ S} := by
    ext x
    constructor
    · rintro ⟨h, rfl⟩
      exact h.2
    · intro hx
      exact ⟨⟨⟨x, hSG hx⟩, hx⟩, rfl⟩
  have hae : ∀ᵐ x ∂μS, x ∈ Set.range e := by
    rw [hrange, ae_iff]
    simpa using hScon
  set κ : Measure H := μS.comap e with hκ
  have hκmap : κ.map e = μS := by rw [hκ, he.map_comap, Measure.restrict_eq_self_of_ae_mem hae]
  have : SigmaFinite κ := SigmaFinite.of_map κ he.measurable.aemeasurable (by rw [hκmap]; exact hSsf)
  have hκinv : ∀ g : H, κ.map (g * ·) = κ := by
    intro g
    have hcomm : e ∘ (g * ·) = PI.lmulQ (mat G g.1) ∘ e := by
      funext h
      rfl
    rw [← he.comap_map (κ.map (g * ·)), Measure.map_map he.measurable (measurable_const_mul g), hcomm,
      ← Measure.map_map (continuous_lmulQ _).measurable he.measurable, hκmap, hSinv _ g.2, hκ]
  have : κ.IsMulLeftInvariant := ⟨fun g => hκinv g⟩
  set lam : Measure H := Measure.haar with hlam
  obtain ⟨K, hKc, hK1⟩ := exists_compact_mem_nhds (1 : H)
  have hK0 : lam K ≠ 0 := (Measure.measure_pos_of_mem_nhds lam hK1).ne'
  have hKt : lam K ≠ ⊤ := hKc.measure_lt_top.ne
  have hκeq : κ = (κ K / lam K) • lam := measure_eq_div_smul κ lam hK0 hKt
  set c : ℝ≥0∞ := κ K / lam K with hc
  have hc0 : c ≠ 0 := by
    intro h0
    apply hSne
    rw [← hκmap, hκeq, h0, zero_smul, Measure.map_zero]
  have hct : c ≠ ⊤ := by
    intro ht
    have hnull : ∀ n, lam (spanningSets κ n) = 0 := fun n => by
      have h1 := measure_spanningSets_lt_top κ n
      generalize spanningSets κ n = A at h1 ⊢
      rw [hκeq, ht, Measure.smul_apply, smul_eq_mul] at h1
      by_contra hne
      rw [ENNReal.top_mul hne] at h1
      exact lt_irrefl _ h1
    have h2 : lam Set.univ = 0 := by
      rw [← iUnion_spanningSets κ]
      exact measure_iUnion_null hnull
    exact hK0 (measure_mono_null (Set.subset_univ K) h2)
  obtain ⟨β, hβm, hβ1⟩ := Formalism.L2.SG.Pf.Weil.QuotInt.exists_fib_eq_one hHc lam
  let φ : PI.MtM m → ℝ≥0∞ := fun y => if hy : Matrix.of y ∈ G then β (mk G (Matrix.of y) hy)⁻¹ else 0
  have hGm : MeasurableSet {y : PI.MtM m | Matrix.of y ∈ G} := (isClosed_set G).measurableSet
  have hφm : Measurable φ := by
    refine measurable_of_restrict_of_restrict_compl hGm ?_ ?_
    · have e1 : Set.domRestrict {y | Matrix.of y ∈ G} φ = fun y => β (mk G (Matrix.of y.1) y.2)⁻¹ := by
        funext y
        exact dif_pos y.2
      rw [e1]
      refine hβm.comp (measurable_inv.comp ?_)
      exact (continuous_mk G (f := fun y : {y : PI.MtM m | Matrix.of y ∈ G} => Matrix.of y.1)
        continuous_subtype_val fun y => y.2).measurable
    · have e2 : Set.domRestrict {y | Matrix.of y ∈ G}ᶜ φ = fun _ => 0 := by
        funext y
        exact dif_neg y.2
      rw [e2]
      exact measurable_const
  refine ⟨μG.withDensity (fun y => c⁻¹ * φ y), inferInstance, fun f hf => ?_⟩
  have hF2 : Measurable fun p : PI.MtM m × PI.MtM m => f (fun i j => (Matrix.of p.2 * Matrix.of p.1) i j) :=
    hf.comp (continuous_mulQ.comp continuous_swap).measurable
  have hin : Measurable fun x : PI.MtM m => ∫⁻ s : PI.MtM m, f (fun i j => (Matrix.of s * Matrix.of x) i j) ∂μS :=
    Measurable.lintegral_prod_right' hF2
  have hfib : ∀ x : PI.MtM m, Measurable fun s : PI.MtM m => f (fun i j => (Matrix.of s * Matrix.of x) i j) :=
    fun x => hf.comp (continuous_mulQ.comp (continuous_id.prodMk continuous_const)).measurable
  have hGae : ∀ᵐ y ∂μG, Matrix.of y ∈ G := by
    rw [ae_iff]
    simpa using hGcon

  have hsub : ∀ h : H, ∫⁻ x, c⁻¹ * φ x * f (fun i j => (Matrix.of (e h) * Matrix.of x) i j) ∂μG =
      ∫⁻ y, c⁻¹ * φ (PI.lmulQ (mat G (h⁻¹ : H).1) y) * f y ∂μG := by
    intro h
    have ha : mat G h.1 ∈ G := hSG h.2
    have hmap := hGinv _ ha
    have hFm : Measurable fun y => c⁻¹ * φ (PI.lmulQ (mat G (h⁻¹ : H).1) y) * f y :=
      (measurable_const.mul (hφm.comp (continuous_lmulQ _).measurable)).mul hf
    calc ∫⁻ x, c⁻¹ * φ x * f (fun i j => (Matrix.of (e h) * Matrix.of x) i j) ∂μG
        = ∫⁻ x, c⁻¹ * φ (PI.lmulQ (mat G (h⁻¹ : H).1) (PI.lmulQ (mat G h.1) x)) *
            f (PI.lmulQ (mat G h.1) x) ∂μG := by
          refine lintegral_congr fun x => ?_
          have hx : PI.lmulQ (mat G (h⁻¹ : H).1) (PI.lmulQ (mat G h.1) x) = x := by
            show (mat G (h⁻¹ : H).1 * (mat G h.1 * Matrix.of x) : Matrix (Fin m) (Fin m) ℂ) = x
            rw [← Matrix.mul_assoc, Subgroup.coe_inv, mat_inv, inv_mul_of G ha, Matrix.one_mul]
            rfl
          rw [hx]
          rfl
      _ = ∫⁻ y, c⁻¹ * φ (PI.lmulQ (mat G (h⁻¹ : H).1) y) * f y ∂(μG.map (PI.lmulQ (mat G h.1))) :=
          (lintegral_map hFm (continuous_lmulQ _).measurable).symm
      _ = ∫⁻ y, c⁻¹ * φ (PI.lmulQ (mat G (h⁻¹ : H).1) y) * f y ∂μG := by rw [hmap]

  have hone : ∀ y, ∀ hy : Matrix.of y ∈ G, ∫⁻ h, φ (PI.lmulQ (mat G (h⁻¹ : H).1) y) ∂κ = c := by
    intro y hy
    have hval : ∀ h : H, φ (PI.lmulQ (mat G (h⁻¹ : H).1) y) = β ((mk G (Matrix.of y) hy)⁻¹ * h.1) := by
      intro h
      have hm : Matrix.of (PI.lmulQ (mat G (h⁻¹ : H).1) y) ∈ G :=
        hG.2.2.1 _ (mat_mem G _) _ hy
      have hk : mk G (Matrix.of (PI.lmulQ (mat G (h⁻¹ : H).1) y)) hm = (h⁻¹ : H).1 * mk G (Matrix.of y) hy :=
        ext_mat G (by rw [mat_mk, mat_mul, mat_mk]; rfl)
      show (if hy' : Matrix.of (PI.lmulQ (mat G (h⁻¹ : H).1) y) ∈ G then
        β (mk G (Matrix.of (PI.lmulQ (mat G (h⁻¹ : H).1) y)) hy')⁻¹ else 0) = _
      rw [dif_pos hm, hk, mul_inv_rev, Subgroup.coe_inv, inv_inv]
    simp_rw [hval]
    rw [hκeq, lintegral_smul_measure]
    have := hβ1 (mk G (Matrix.of y) hy)⁻¹
    unfold Formalism.L2.SG.Pf.Weil.QuotInt.fib at this
    rw [this, smul_eq_mul, mul_one]
  symm
  have hden : Measurable fun y => c⁻¹ * φ y := measurable_const.mul hφm
  refine (lintegral_withDensity_eq_lintegral_mul μG hden hin).trans ?_
  simp only [Pi.mul_apply]
  calc ∫⁻ x, c⁻¹ * φ x * ∫⁻ s, f (fun i j => (Matrix.of s * Matrix.of x) i j) ∂μS ∂μG
      = ∫⁻ x, ∫⁻ s, c⁻¹ * φ x * f (fun i j => (Matrix.of s * Matrix.of x) i j) ∂μS ∂μG :=
        lintegral_congr fun x => (lintegral_const_mul _ (hfib x)).symm
    _ = ∫⁻ s, ∫⁻ x, c⁻¹ * φ x * f (fun i j => (Matrix.of s * Matrix.of x) i j) ∂μG ∂μS := by
        refine lintegral_lintegral_swap ?_
        exact ((measurable_const.mul (hφm.comp measurable_fst)).mul hF2).aemeasurable
    _ = ∫⁻ h, ∫⁻ x, c⁻¹ * φ x * f (fun i j => (Matrix.of (e h) * Matrix.of x) i j) ∂μG ∂κ := by
        rw [← hκmap, he.lintegral_map]
    _ = ∫⁻ h, ∫⁻ y, c⁻¹ * φ (PI.lmulQ (mat G (h⁻¹ : H).1) y) * f y ∂μG ∂κ := lintegral_congr hsub
    _ = ∫⁻ y, ∫⁻ h, c⁻¹ * φ (PI.lmulQ (mat G (h⁻¹ : H).1) y) * f y ∂κ ∂μG := by
        refine lintegral_lintegral_swap ?_
        have hc2 : Continuous fun p : H × PI.MtM m => PI.lmulQ (mat G (p.1⁻¹ : H).1) p.2 := by
          have h1 : Continuous fun p : H × PI.MtM m => (mat G (p.1⁻¹ : H).1) :=
            (continuous_mat G).comp (continuous_subtype_val.comp (continuous_inv.comp continuous_fst))
          refine continuous_pi fun i => continuous_pi fun j => ?_
          simp only [PI.lmulQ, Matrix.mul_apply, Matrix.of_apply]
          exact continuous_finsetSum _ fun l _ =>
            ((continuous_apply l).comp ((continuous_apply i).comp h1)).mul
              ((continuous_apply j).comp ((continuous_apply l).comp continuous_snd))
        exact ((measurable_const.mul (hφm.comp hc2.measurable)).mul (hf.comp measurable_snd)).aemeasurable
    _ = ∫⁻ y, f y ∂μG := by
        refine lintegral_congr_ae ?_
        filter_upwards [hGae] with y hy
        have hmeas : Measurable fun h : H => φ (PI.lmulQ (mat G (h⁻¹ : H).1) y) := by
          refine hφm.comp (Continuous.measurable ?_)
          have h1 : Continuous fun h : H => (mat G (h⁻¹ : H).1) :=
            (continuous_mat G).comp (continuous_subtype_val.comp continuous_inv)
          refine continuous_pi fun i => continuous_pi fun j => ?_
          simp only [PI.lmulQ, Matrix.mul_apply, Matrix.of_apply]
          exact continuous_finsetSum _ fun l _ =>
            ((continuous_apply l).comp ((continuous_apply i).comp h1)).mul continuous_const
        calc ∫⁻ h, c⁻¹ * φ (PI.lmulQ (mat G (h⁻¹ : H).1) y) * f y ∂κ
            = (c⁻¹ * ∫⁻ h, φ (PI.lmulQ (mat G (h⁻¹ : H).1) y) ∂κ) * f y := by
              have hmeas2 : Measurable fun h : H => c⁻¹ * φ (PI.lmulQ (mat G (h⁻¹ : H).1) y) :=
                measurable_const.mul hmeas
              rw [lintegral_mul_const (f y) hmeas2, lintegral_const_mul _ hmeas]
          _ = f y := by rw [hone y hy, ENNReal.inv_mul_cancel hc0 hct, one_mul]
end Formalism.L2.SG.Pf.QuotMeasExists
