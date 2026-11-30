-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_core_bdd10c7b7062
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:23:03.112196+00:00
-- url     : https://prove2.me/submissions/c0f5b1ec-6a66-4621-afc5-27facfe8bb61

import Mathlib
import Definitions.hex_f6.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSetSmooth
import Definitions.hex_47.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StStokesOnChart
import Definitions.hex_a3.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLogNormGradDensNonneg
import Definitions.hex_04.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StMaDensChain
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_1b.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartMassCompact
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_b5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StokesOffDiscriminantWindow
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_c5.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_SliceCut
import Definitions.hex_d0.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceLevelSetSmooth
import Theorems.hex_52.hex_83.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_continuous_prim_08219d253371
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_deriv_prim_f3629db25bef
import Theorems.hex_56.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_deriv_pot_3c36d32102be
import Theorems.hex_ab.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_contDiff_pot_2b7645c96774
import Theorems.hex_75.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_pot_eq_zero_0e3868acfc75
import Theorems.hex_1b.hex_92.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_abs_prim_le_462589c099d8
import Theorems.hex_0f.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_maDens_cons_const_36eea57c9942
import Theorems.hex_14.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_sheet_eq_40d627fef276
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_bd.hex_b1.Thm_GroundTheory_Arith_Toric_LowerBound_mono
import Theorems.hex_c8.hex_75.Thm_GroundTheory_Arith_Toric_LowerBound_neg
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_96.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_integrable_chartDens_a8487f280a6d
import Theorems.hex_82.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_CutOffBoundaryBound_measurable_chartDens_139c3ef937de
import Theorems.hex_1e.hex_25.Thm_P2M_GroundTheory_Heights__Heights_CutOffDominated_sheetSum_eq_sum_7191afe3cbd4
import Theorems.hex_e3.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_fibre_finite_20785c71949c
import Theorems.hex_56.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_smoothNear_of_contDiff_4853c0abca34
import Theorems.hex_43.hex_92.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_abs_chartDens_le_add_0998039b1cbf
import Theorems.hex_62.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_SliceCutChain_sheetSum_combo_574e727968cb
import Theorems.hex_86.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_smoothNear_of_contDiff_8ca53b5543f3
import Theorems.hex_c3.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_vecCons_comp_613af14c7f72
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceLevelSetSmooth
variable {ψ : ℝ → ℝ}
namespace GroundTheory.Heights₂.Heights.SliceLevelSetSmooth
theorem _root_.solution {n e : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin (e + 1)) (Fin n) ℂ}
    (hS : StokesOnChart.Statement) (hchain : MaDensChain.Statement) (hCM : ChartMassCompact.Statement)
    (hI : I.IsPrime) (hdim : ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) = (e + 1 : ℕ))
    (hA : IsFiniteProjection I A) (L : (Fin n → ℂ) → ℝ) (hL : SmoothNear (zeroSet I) L)
    (hLK : ∀ c : ℝ, ∃ K : Set (Fin n → ℂ), IsCompact K ∧ ∀ x ∉ K, c < L x)
    (hpos : ∀ y x s, x ∈ fibre I A y → IsSheetAt I A x s →
      0 ≤ gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y)
    (hMint : Integrable (chartAbsDens I A (fun _ => 1) (fun _ => L)))
    (ψ : ℝ → ℝ) (hψs : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ r, 0 ≤ ψ r) :
    Integrable (fun y => sheetSum I A (fun x s =>
        |ψ (L x) * gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y|) y) ∧
      (∫ y, sheetSum I A (fun x s =>
        |ψ (L x) * gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y|) y) ≤
        (∫ y, chartAbsDens I A (fun _ => 1) (fun _ => L) y) * ∫ r, |ψ r| := by
  have hψcont := hψs.continuous
  have hψint : Integrable ψ := hψcont.integrable_of_hasCompactSupport hψc
  obtain ⟨b, hb⟩ := hψc.isCompact.bddAbove
  have hψz : ∀ r, b + 1 ≤ r → ψ r = 0 := fun r hr =>
    image_eq_zero_of_notMem_tsupport fun hmem => by linarith [hb hmem]
  obtain ⟨U, hU, hSU, hLU⟩ := hL
  have hLc : ContinuousOn L (zeroSet I) := hLU.continuousOn.mono hSU
  have hΦ : ContDiff ℝ ∞ (pot ψ (b + 1)) := contDiff_pot hψs (b + 1)
  have hΦ2 : ContDiff ℝ 2 (pot ψ (b + 1)) := hΦ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hf : SmoothNear (zeroSet I) (pot ψ (b + 1) ∘ L) := ⟨U, hU, hSU, hΦ.comp_contDiffOn hLU⟩
  have hfc : HasCompactSupport (pot ψ (b + 1) ∘ L) := by
    obtain ⟨K, hK, hKL⟩ := hLK (b + 1)
    exact HasCompactSupport.intro hK fun x hx => pot_eq_zero hψz (hKL x hx).le
  have hsm : ∀ i, SmoothNear (zeroSet I) ((fun _ => L : Fin e → (Fin n → ℂ) → ℝ) i) :=
    fun _ => ⟨U, hU, hSU, hLU⟩
  have hsm' : ∀ i, SmoothNear (zeroSet I)
      ((vecCons (pot ψ (b + 1) ∘ L) fun _ => L : Fin (e + 1) → (Fin n → ℂ) → ℝ) i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hf
    · exact ⟨U, hU, hSU, hLU⟩
  have hfin : ∀ y, (fibre I A y).Finite := fun y => IndefiniteRowSideFullHecke.ComplexSets.fibre_finite hA y

  have ha : Integrable (chartDens I A (fun _ => 1) (vecCons (pot ψ (b + 1) ∘ L) fun _ => L)) :=
    CutOffBoundaryBound.integrable_chartDens hCM hI hdim hA continuousOn_const hsm' (Or.inr ⟨0, hfc⟩)

  have hPc : ContinuousOn (prim ψ (b + 1) ∘ L) (zeroSet I) :=
    (continuous_prim hψcont (b + 1)).comp_continuousOn hLc
  have hbm : Measurable (chartDens I A (prim ψ (b + 1) ∘ L) fun _ => L) :=
    CutOffBoundaryBound.measurable_chartDens hI hdim hA hPc fun _ => ⟨U, hU, hSU, hLU⟩
  have hbpt : ∀ y, |chartDens I A (prim ψ (b + 1) ∘ L) (fun _ => L) y| ≤
      (∫ r, |ψ r|) * chartAbsDens I A (fun _ => 1) (fun _ => L) y := by
    intro y
    have hle := SliceCutChain.abs_chartDens_le_add hfin (prim ψ (b + 1) ∘ L) (fun _ => 0) (fun _ => 1)
      (fun _ => L) (∫ r, |ψ r|) (fun y x _ s _ => by
        simp only [Function.comp_apply, zero_mul, abs_zero, one_mul, zero_add, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_prim_le hψint _ _) (abs_nonneg _)) y
    have h0 : chartAbsDens I A (fun _ => (0 : ℝ)) (fun _ => L) y = 0 := by
      simp [chartAbsDens, sheetSum]
    rwa [h0, zero_add] at hle
  have hbi : Integrable (chartDens I A (prim ψ (b + 1) ∘ L) fun _ => L) :=
    (hMint.const_mul _).mono' hbm.aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hbpt y)

  have hpt : ∀ y, sheetSum I A (fun x s =>
        |ψ (L x) * gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y|) y =
      chartDens I A (fun _ => 1) (vecCons (pot ψ (b + 1) ∘ L) fun _ => L) y -
        chartDens I A (prim ψ (b + 1) ∘ L) (fun _ => L) y := by
    intro y
    have hc := SliceCutChain.sheetSum_combo (hfin y) 1 0
      (fun x s => (fun _ => (1 : ℝ)) x *
        maDens (fun k => (vecCons (pot ψ (b + 1) ∘ L) fun _ => L : Fin (e + 1) → (Fin n → ℂ) → ℝ) k ∘ s) y)
      (fun x s => (prim ψ (b + 1) ∘ L) x *
        maDens (fun k => (fun _ => L : Fin (e + 1) → (Fin n → ℂ) → ℝ) k ∘ s) y)
      (fun x s => |ψ (L x) * gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y|)
      (fun _ _ => 0) (fun _ _ => 0) (fun x hx s hs => by
        beta_reduce
        rw [sheet_eq hchain hΦ2 L ⟨U, hU, hSU, hLU⟩ hx hs, deriv_pot hψcont, deriv_prim hψcont,
          abs_of_nonneg (mul_nonneg (hψ0 _) (hpos y x s hx hs))]
        simp only [Function.comp_apply]
        ring)
    unfold chartDens
    linarith [hc]

  have hStk := hS n e I A (pot ψ (b + 1) ∘ L) (fun _ => 1) (fun _ => L) hI hdim hA hf
    (smoothNear_of_contDiff contDiff_const) hsm (Or.inl hfc)
  have hzero : chartInt I A (pot ψ (b + 1) ∘ L) (vecCons (fun _ => 1) fun _ => L) = 0 := by
    have h0 : chartDens I A (pot ψ (b + 1) ∘ L) (vecCons (fun _ => 1) fun _ => L) = fun _ => 0 := by
      funext y
      unfold chartDens
      rw [CutOffDominated.sheetSum_eq_sum _ (hfin y)]
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with hs
      · rw [vecCons_comp]
        exact mul_eq_zero_of_right _ (maDens_cons_const 1 _ _)
      · rfl
    unfold chartInt
    rw [h0, integral_zero]
  have haint : ∫ y, chartDens I A (fun _ => 1) (vecCons (pot ψ (b + 1) ∘ L) fun _ => L) y = 0 := by
    have := hStk.symm.trans hzero
    exact this
  refine ⟨(ha.sub hbi).congr (Eventually.of_forall fun y => by
    simp only [Pi.sub_apply]; exact (hpt y).symm), ?_⟩
  have hT : (∫ y, sheetSum I A (fun x s =>
        |ψ (L x) * gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y|) y) =
      ∫ y, (chartDens I A (fun _ => 1) (vecCons (pot ψ (b + 1) ∘ L) fun _ => L) y -
        chartDens I A (prim ψ (b + 1) ∘ L) (fun _ => L) y) :=
    integral_congr_ae (Eventually.of_forall hpt)
  rw [hT, integral_sub ha hbi, haint, zero_sub, ← integral_neg]
  calc (∫ y, -chartDens I A (prim ψ (b + 1) ∘ L) (fun _ => L) y)
      ≤ ∫ y, (∫ r, |ψ r|) * chartAbsDens I A (fun _ => 1) (fun _ => L) y :=
        integral_mono hbi.neg (hMint.const_mul _) fun y => (neg_le_abs _).trans (hbpt y)
    _ = (∫ y, chartAbsDens I A (fun _ => 1) (fun _ => L) y) * ∫ r, |ψ r| := by
        rw [integral_const_mul, mul_comm]
end GroundTheory.Heights₂.Heights.SliceLevelSetSmooth
