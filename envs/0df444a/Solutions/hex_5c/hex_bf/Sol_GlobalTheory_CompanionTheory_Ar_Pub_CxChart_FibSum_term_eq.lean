-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Pub.CxChart.FibSum.term_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:26:43.175292+00:00
-- url     : https://prove2.me/submissions/b98a507b-98a5-4bc6-8e8f-2b17d874b4bd

import Mathlib
import Definitions.hex_17.hex_d9.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelong_e61d89ea90cf58ae
import Definitions.hex_cd.hex_cd.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__SheetDensityEqSetSheetDensity_cb85824e9bfdd8ba
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_d5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxPosDens
import Definitions.hex_a5.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxSimple
import Definitions.hex_6e.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_SegreChartProjObjects
import Definitions.hex_95.hex_99.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MemChartComponents
import Definitions.hex_71.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsSegreChartFibreSum
import Definitions.hex_37.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartDensityIntegrable
import Theorems.hex_de.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_FibSum_isSheet_bot_of_isSetSheet
import Theorems.hex_84.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_FibSum_mem_setFibre_of_chart
import Theorems.hex_8a.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_FibSum_chart_of_mem_setFibre
import Theorems.hex_d6.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_FibSum_chartLift_of_chartSet
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_da.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_exists_minimalPrime_of_mem_zeroSet_bec41c23127d
import Theorems.hex_f2.hex_52.Thm_P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_exists_poly_of_not_mem_430eeba38b88
import Theorems.hex_b9.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_isClosed_zeroSet_810ad2b926e3
import Theorems.hex_b1.hex_81.Thm_P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_isSectionOn_ofWeight_one_92d497fd4c70
import Theorems.hex_c4.hex_21.Thm_P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_logNorm_ofWeight_one_dd061637f25d
import Theorems.hex_eb.hex_90.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_isClosed_zeroSet_b1e5ce62660e
import Theorems.hex_40.hex_57.Thm_P2M_GroundTheory_Heights__Heights_TubeFormComparison_isClosed_zeroSet_fca0401c6138
import Theorems.hex_5a.hex_41.Thm_P2M_GroundTheory_Heights__Heights_chartLift_segre_apply_6eeb1c8817f9
import Theorems.hex_f3.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_chartProjMatrix_mulVec_44e4e5c17922
import Theorems.hex_e4.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_chartWeight_of_coord_6d29224d3334
import Theorems.hex_19.hex_83.Thm_P2M_GroundTheory_Heights__Heights_segre_chartLift_cde5bc6f2110
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_8a.hex_1c.Thm_ReciprocityTheory_AnForm_Osgood_osgood
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_70.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_density_eq
import Theorems.hex_c9.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_Geo_osgood
import Theorems.hex_f2.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sheet_analyticAt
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
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Pub.CxInt GlobalTheory.CompanionTheory.Ar.Pub.CxComp Filter Topology
open ReciprocityTheory.AnForm.R (conePts)
open GlobalTheory.CompanionTheory.Ar.Pub.CxChart (chartSet chartComponents chartSection domCell absLogNorm)
open GroundTheory.Heights₂.Heights (chartProjMatrix chartWeight chartPot chartDens chartAbsDens)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.CxChart GlobalTheory.CompanionTheory.Ar.Pub.CxChart.FibSum
open scoped Matrix
open GroundTheory.Heights₂.Heights (chartLift chartProjMatrix_mulVec chartWeight_of_coord segre_chartLift
  chartLift_segre_apply IsSheetAt sheetSum)
open GroundTheory.Heights₂.Heights.ComplexSets (zeroSet IsFiniteProjection)
open GroundTheory.Heights₂.Heights.PtsSegreChartFibreSum (isClosed_zeroSet exists_minimalPrime_of_mem_zeroSet
  exists_poly_of_not_mem logNorm_ofWeight_one isSectionOn_ofWeight_one)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable [DecidableEq K]
namespace GlobalTheory.CompanionTheory.Ar.Pub.CxChart.FibSum
theorem _root_.solution {e m : ℕ} {Q : Ideal (MRingOver ℂ ι)} {σ : Fin m ≃ ((k : K) → ι k)} {i : (k : K) → ι k}
    {L : Fin e → HermLine ι} {g : ((Σ k, ι k) → ℂ) → ℝ}
    {Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)}
    (hMH : IsMultiHomogIdeal Q) (hL : ∀ j, IsSmoothHerm (L j))
    (hg : ∀ (c : K → ℂ) (z : (Σ k, ι k) → ℂ), (∀ k, c k ≠ 0) → g (fun p => c p.1 * z p) = g z)
    (hΨ0 : ∀ w, Ψ w 0 = w i)
    (hsub : ∀ J ∈ chartComponents (conePts Q) σ i, zeroSet J ⊆ chartSet (conePts Q) σ i)
    (hcov : ∀ x ∈ chartSet (conePts Q) σ i, ∃ J ∈ chartComponents (conePts Q) σ i, x ∈ zeroSet J)
    {J : Ideal (MvPolynomial (Fin m) ℂ)} (hJ : J ∈ chartComponents (conePts Q) σ i)
    {y : Fin e → ℂ} {x : Fin m → ℂ}
    (hx : x ∈ GroundTheory.Heights₂.Heights.ComplexSets.fibre J (chartProjMatrix σ Ψ) y)
    (hsep : ∀ J' ∈ chartComponents (conePts Q) σ i, J' ≠ J → x ∉ zeroSet J')
    (hsh : ∃ s, IsSheetAt J (chartProjMatrix σ Ψ) x s) :
    chartWeight σ i g x * ReciprocityTheory.AnForm.maDens (fun k => chartPot σ i L k ∘ hsh.choose) y =
      setSheetDensity (conePts Q) Ψ (pot L) g y (fun i' => x (σ.symm i')) := by
  classical
  obtain ⟨U, hUo, hxU, hsd, hsx, hsU, V, hV, hloc⟩ := hsh.choose_spec
  generalize hsh.choose = s at hsd hsx hsU hloc ⊢
  have hxy : chartProjMatrix σ Ψ *ᵥ x = y := hx.2
  rw [hxy] at hxU hsx
  have hxC : x ∈ chartSet (conePts Q) σ i := hsub J hJ hx.1
  have hx1 : x (σ.symm i) = 1 := by
    obtain ⟨z, -, hzi, rfl⟩ := hxC
    simpa using hzi
  set w : ((k : K) → ι k) → ℂ := fun i' => x (σ.symm i') with hw
  have hγ' : IsSetSheet (conePts Q) Ψ y w (fun y' => chartLift σ i (s y')) := by
    refine ⟨?_, ?_⟩
    · show segre (chartLift σ i (s y)) = w
      rw [hsx]
      exact (chartLift_of_chartSet hMH hxC).2
    · filter_upwards [hUo.mem_nhds hxU] with y' hy'
      have hsy' := hsU y' hy'
      have hC' := hsub J hJ hsy'.2
      refine ⟨?_, (chartLift_of_chartSet hMH hC').1, ?_⟩
      · have hd : DifferentiableAt ℂ s y' := hsd.differentiableAt (hUo.mem_nhds hy')
        refine differentiableAt_pi.2 fun p => ?_
        exact differentiableAt_pi.1 hd (σ.symm (Function.update i p.1 p.2))
      · rw [(chartLift_of_chartSet hMH hC').2]
        have hf := mem_setFibre_of_chart (Ψ := Ψ) hΨ0 hC'
        rw [hsy'.1] at hf
        obtain ⟨_, _, _, h⟩ := hf
        exact h
  have hex : ∃ γ, IsSetSheet (conePts Q) Ψ y w γ := ⟨_, hγ'⟩
  unfold setSheetDensity
  rw [dif_pos hex]
  set γ := hex.choose with hγ_def
  have hγ : IsSetSheet (conePts Q) Ψ y w γ := hex.choose_spec
  have hγan := sheet_analyticAt osgood (isSheet_bot_of_isSetSheet hγ)
  have hγ'an := sheet_analyticAt osgood (isSheet_bot_of_isSetSheet hγ')
  have hcseg : Continuous fun z : (Σ k, ι k) → ℂ => fun a : Fin m => segre z (σ a) := by
    refine continuous_pi fun a => ?_
    simp only [segre]
    exact continuous_finsetProd _ fun k _ => continuous_apply _
  have hxy0 : (fun a => segre (γ y) (σ a)) = x := by
    funext a
    rw [hγ.1]
    simp [hw]
  have ht : Tendsto (fun y' => fun a => segre (γ y') (σ a)) (𝓝 y) (𝓝 x) := by
    have h2 := (hcseg.continuousAt.comp hγan.continuousAt).tendsto
    simp only [Function.comp_def] at h2
    rwa [hxy0] at h2
  have hE4 : ∀ᶠ y' in 𝓝 y, ∀ J' ∈ chartComponents (conePts Q) σ i, J' ≠ J →
      (fun a => segre (γ y') (σ a)) ∉ zeroSet J' := by
    refine (eventually_all_finset _).2 fun J' hJ' => ?_
    by_cases hJJ : J' = J
    · exact Eventually.of_forall fun _ h => absurd hJJ h
    · exact Filter.Eventually.mono (p := fun y' => (fun a => segre (γ y') (σ a)) ∈ (zeroSet J')ᶜ)
        (ht ((isClosed_zeroSet J').isOpen_compl.mem_nhds (hsep J' hJ' hJJ))) fun _ h _ => h
  have hseg : (fun y' => segre (γ y')) =ᶠ[𝓝 y] fun y' => segre (chartLift σ i (s y')) := by
    filter_upwards [hγ.2, hUo.mem_nhds hxU, ht hV, hE4] with y' hy' hyU hxV h4
    obtain ⟨-, hmc, hΨy⟩ := hy'
    have hzi : segre (γ y') i = 1 := by
      have h := hΨ0 (segre (γ y'))
      rw [hΨy, Fin.cons_zero] at h
      exact h.symm
    have hC : (fun a => segre (γ y') (σ a)) ∈ chartSet (conePts Q) σ i := ⟨γ y', hmc, hzi, rfl⟩
    have hAx : chartProjMatrix σ Ψ *ᵥ (fun a => segre (γ y') (σ a)) = y' :=
      (chart_of_mem_setFibre (Ψ := Ψ) hΨ0 ⟨γ y', hmc, rfl, hΨy⟩).2
    obtain ⟨J', hJ', hxJ'⟩ := hcov _ hC
    have hJJ : J' = J := by
      by_contra h
      exact h4 J' hJ' h hxJ'
    have hxJ : (fun a => segre (γ y') (σ a)) ∈ zeroSet J := hJJ ▸ hxJ'
    have hxs : (fun a => segre (γ y') (σ a)) = s y' := by
      have h := hloc _ ⟨hxJ, hxV⟩ (by rw [hAx]; exact hyU)
      rwa [hAx] at h
    rw [← hxs]
    exact (segre_chartLift σ i (γ y') hzi).symm
  have hy0 : ∀ k, ∃ j, γ y ⟨k, j⟩ ≠ 0 := hγ.2.self_of_nhds.2.1.1
  have hde := density_eq hL (isSectionOn_ofWeight_one (P := (⊥ : Ideal (MRing ι))) Ideal.isPrime_bot g hg)
    hγan hγ'an hy0 hseg
  rw [logNorm_ofWeight_one, logNorm_ofWeight_one] at hde
  rw [hde, chartWeight_of_coord g hx1, hsx]
  rfl
end GlobalTheory.CompanionTheory.Ar.Pub.CxChart.FibSum
