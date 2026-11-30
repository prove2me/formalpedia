-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.unifInt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:59:40.25084+00:00
-- url     : https://prove2.me/submissions/538bec44-a585-4b61-81a9-ebfedca8adc4

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_fc.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_OfListTailLog
import Definitions.hex_78.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassZero
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_76.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceStatementHoldsStatement
import Definitions.hex_04.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedMeasureConvergenceSncStatement
import Definitions.hex_2b.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_WeakConvergenceOffZeroSetStatement
import Definitions.hex_0d.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_UniformIntegrabilityStatementHolds
import Theorems.hex_47.hex_a3.Thm_GlobalTheory_CompanionTheory_Ar_Giv_maMeasure_bdry_null_any
import Theorems.hex_d0.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Giv_tailBound_holds
import Theorems.hex_95.hex_6d.Thm_GlobalTheory_T_convergence_statement_holds
import Theorems.hex_93.hex_2e.Thm_GlobalTheory_T_mixed_measure_convergence_snc
import Theorems.hex_d3.hex_82.Thm_GlobalTheory_T_weak_convergence_off_zero_set
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_ff.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ArgumentConvergenceC2_full_4ad254e6484d
import Theorems.hex_0e.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BoundingKaehler_full_0cf692359dda
import Theorems.hex_fb.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_full_623b9f4def13
import Theorems.hex_ad.hex_14.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_CoefficientLimit_full_da7af2f67abb
import Theorems.hex_6a.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceRate_full_ccb4425305d0
import Theorems.hex_68.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceSigned_full_ceee044a6fbb
import Theorems.hex_3a.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Convergence_full_14a4700c11f1
import Theorems.hex_2e.hex_20.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_full_99e2d55520c1
import Theorems.hex_ed.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergyStep_full_53ba66544960
import Theorems.hex_dc.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergySum_full_9b71f9bfb205
import Theorems.hex_61.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GluedLocal_full_51f2942cf274
import Theorems.hex_ec.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_full_fa419761903f
import Theorems.hex_31.hex_39.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_full_7cc72cb62e03
import Theorems.hex_ae.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassStep_full_67cf88d0483f
import Theorems.hex_14.hex_72.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassZero_full_b3b87a5f75ec
import Theorems.hex_0d.hex_09.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_KaehlerBound_full_7c9aaf9aaadf
import Theorems.hex_c6.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LinearWeights_full_8bd60ca3c879
import Theorems.hex_5c.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListProductMass_full_dffa5b942199
import Theorems.hex_32.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_PolynomialInWeights_full_60da7c58dc60
import Theorems.hex_77.hex_56.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_PropertyF_full_e007faf540c1
import Theorems.hex_c4.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularisedMonotone_full_37ae1453b676
import Theorems.hex_7f.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularizedMaxConvergenceC2_full_a734cf60b7c5
import Theorems.hex_76.hex_23.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemPullback_full_3edd5257ccf4
import Theorems.hex_1c.hex_81.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TelescopingFamily_full_2003903f1098
import Theorems.hex_d8.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Telescoping_full_7905c8f8e61c
import Theorems.hex_9f.hex_81.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_UniformIntegrability_full_a4e1fea282db
import Theorems.hex_f6.hex_29.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_full_4d4b42707e60
import Theorems.hex_11.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_continuous_secNorm_6443d14f47d2
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_27.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Regular_CutoffsExist_full_b72b8c5abd7e
import Theorems.hex_7a.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_Regular_GlueRegularised_full_df930b4dcf3b
import Theorems.hex_7c.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_Regular_KernelPositive_full_d0178664207b
import Theorems.hex_d1.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Regular_MollifiedLowerBound_full_c3e604badf01
import Theorems.hex_29.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Regular_PolyMaxOscillation_full_d24d8bc940bf
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_c4.hex_d7.Thm_ReciprocityTheory_AnForm_P_rW_ge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : UnifIntStatement := by
  intro e X _ _ _ _ _ A Θ L s n m W hΘ hΘpos hL hs hsnc hsle L' v Dg hL' hv hvsnc hsvsnc hvle
    th ph phT C₅ C t₀ hsing hreg hC2
  dsimp only
  have hconv := GlobalTheory.T.convergence_statement_holds A Θ L s m W hΘ hΘpos hL hs hsnc hsle th ph phT C₅ C t₀ hsing hreg hC2
  have hlog1 : ∀ y, 1 ≤ Real.log (rW L s y) := by
    intro y
    have h := rW_ge L s hsle y
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (rW L s y) := Real.log_le_log (Real.exp_pos 1) h
  have hunif : ∀ g : X → ℝ,
      TendstoLocallyUniformlyOn (fun (_ : ℝ) => g) g (𝓝[>] (0 : ℝ)) (bdry s)ᶜ := by
    intro g u hu x _
    exact ⟨Set.univ, Filter.univ_mem,
      Filter.Eventually.of_forall fun _ y _ => refl_mem_uniformity hu⟩
  have hweak : ∀ (g : X → ℝ) (B : ℝ), Continuous g → (∀ y, |g y| ≤ B) →
      Tendsto (fun t => ∫ y, g y ∂maMeasure A (fun i => th i + LocPot.ofFun (phT i t) + Θ))
        (𝓝[>] 0) (𝓝 (∫ y, g y ∂maMeasure A (fun i => th i + LocPot.ofFun (ph i) + Θ))) := by
    intro g B hg hB
    have hb : ∀ (t : ℝ) (y : X), y ∉ bdry s →
        |(fun (_ : ℝ) => g) t y| ≤ B * Real.log (rW L s y) := by
      intro t y _
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y)
      calc |g y| ≤ B := hB y
        _ = B * 1 := (mul_one B).symm
        _ ≤ B * Real.log (rW L s y) := mul_le_mul_of_nonneg_left (hlog1 y) hB0
    have h := hconv g (fun _ => g) B (fun _ => hg.continuousOn) hb (hunif g)
    dsimp only at h
    exact h.2.2.2.2
  have hone : ∀ (t : ℝ) (y : X), y ∉ bdry s →
      |(fun (_ : ℝ) (_ : X) => (1 : ℝ)) t y| ≤ 1 * Real.log (rW L s y) := by
    intro t y _
    simpa using hlog1 y
  have h1 := hconv (fun _ => 1) (fun _ _ => 1) 1 (fun _ => continuousOn_const) hone (hunif _)
  dsimp only at h1
  have hμfin : IsFiniteMeasure (maMeasure A (fun i => th i + LocPot.ofFun (ph i) + Θ)) := h1.1
  have hμTfin : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      IsFiniteMeasure (maMeasure A (fun i => th i + LocPot.ofFun (phT i t) + Θ)) := by
    filter_upwards [h1.2.2.2.1] with t ht
    exact (integrable_const_iff.1 ht).resolve_left one_ne_zero
  have hzero : {y | GroundTheory.Heights₂.Heights.AnalyticLimit.secNorm L' v y = 0} = bdry v := by
    ext y
    simp [GroundTheory.Heights₂.Heights.AnalyticLimit.secNorm, bdry, Real.exp_ne_zero]
  have hnull : ∀ Φ : Fin e → LocPot X,
      maMeasure A Φ {y | GroundTheory.Heights₂.Heights.AnalyticLimit.secNorm L' v y = 0} = 0 := by
    intro Φ
    rw [hzero]
    exact maMeasure_bdry_null_any A L' v ![1] ![Dg] hv hvsnc Φ
  have hbd : ∀ y, 0 ≤ GroundTheory.Heights₂.Heights.AnalyticLimit.secNorm L' v y ∧
      GroundTheory.Heights₂.Heights.AnalyticLimit.secNorm L' v y ≤ 1 := by
    intro y
    have h0 : 0 ≤ GroundTheory.Heights₂.Heights.AnalyticLimit.secNorm L' v y :=
      mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    refine ⟨h0, ?_⟩
    by_contra hlt
    have hpos := Real.log_pos (not_le.1 hlt)
    have h2 : logNormSec L' v y = Real.log (GroundTheory.Heights₂.Heights.AnalyticLimit.secNorm L' v y) := rfl
    linarith [hvle y]
  cases e with
  | zero =>
    have hfin : Finite X := by
      have hsub : ∀ j, (A.chart j).source.Subsingleton := fun j x hx y hy =>
        (A.chart j).injOn hx hy (Subsingleton.elim _ _)
      have hU : (⋃ j, (A.chart j).source).Finite := Set.finite_iUnion fun j => (hsub j).finite
      have hcov : (Set.univ : Set X) ⊆ ⋃ j, (A.chart j).source := fun x _ =>
        Set.mem_iUnion.2 (A.cover x)
      exact Set.finite_univ_iff.1 (hU.subset hcov)
    have hμeq : ∀ t, maMeasure A (fun i => th i + LocPot.ofFun (phT i t) + Θ) =
        maMeasure A (fun i => th i + LocPot.ofFun (ph i) + Θ) := fun t =>
      congrArg _ (Subsingleton.elim _ _)
    have hint : Integrable (fun y => -logNormSec L' v y)
        (maMeasure A (fun i => th i + LocPot.ofFun (ph i) + Θ)) := Integrable.of_finite
    simp only [hμeq]
    exact ⟨hint, Filter.Eventually.of_forall fun _ => hint, tendsto_const_nhds⟩
  | succ e =>
    have hsmall := GlobalTheory.T.mixed_measure_convergence_snc GroundTheory.Heights₂.Heights.AnalyticLimit.UniformIntegrability.full
      GlobalTheory.CompanionTheory.Ar.Giv.tailBound_holds A Θ L s m W hΘ hΘpos hL hs hsnc hsle L' v Dg hL' hv hvsnc
      hsvsnc th ph phT C₅ C t₀ hsing hreg
    exact GlobalTheory.T.weak_convergence_off_zero_set (maMeasure A (fun i => th i + LocPot.ofFun (ph i) + Θ))
      (fun t => maMeasure A (fun i => th i + LocPot.ofFun (phT i t) + Θ))
      (GroundTheory.Heights₂.Heights.AnalyticLimit.secNorm L' v) hμfin hμTfin
      (GroundTheory.Heights₂.Heights.AnalyticLimit.continuous_secNorm A L' v hL' hv) hbd (hnull _)
      (Filter.Eventually.of_forall fun t => hnull _) hweak hsmall
end GlobalTheory.CompanionTheory.Ar.Giv
