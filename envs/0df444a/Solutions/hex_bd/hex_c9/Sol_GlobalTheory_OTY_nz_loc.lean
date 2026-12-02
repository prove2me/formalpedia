-- Prove2me | solution 1 for GlobalTheory.OTY.nz_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:07:17.038009+00:00
-- url     : https://prove2.me/submissions/003bb8c0-dacb-46d9-81ba-29a4d47bcf9f

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_82.hex_f0.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatNullB
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_41.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2ExtensionAcrossDenseNonvanishing
import Theorems.hex_1e.hex_51.Thm_GlobalTheory_OTY_nz_isOpen_of_isSec
import Theorems.hex_cb.hex_d0.Thm_GlobalTheory_OTY_nz_coeff_diff
import Theorems.hex_98.hex_59.Thm_P2M_GlobalTheory_OTY_nz_coeff_ne_iff__9474fc55560c
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub
import Theorems.hex_bd.hex_56.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_contOn_ph
import Theorems.hex_e9.hex_1b.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_contOn_sec
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_3b.hex_1f.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_lint
import Theorems.hex_63.hex_c6.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_nsq_eq
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open GlobalTheory GlobalTheory.OTY
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y Set
open scoped ENNReal ContDiff
noncomputable section
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι La : Type} [AddCommGroup La]
  (A : WeightedAtlas n Y ι La) {Λ : La} {τ : ι → Y → ℂ}
namespace GlobalTheory.OTY
theorem _root_.solution (hτ : A.IsSec Λ τ) {la : La} {F : ι → Y → ℂ}
    (hFs : A.IsSecOn la (nz A τ) F)
    (hloc : ∀ y, ∃ U ∈ 𝓝 y, ∫⁻ x in U ∩ nz A τ, ENNReal.ofReal (A.nsq la F x) ∂A.mu < ⊤)
    (i : ι) {v : V n} (hv : v ∈ (A.chart i).target) :
    ∃ r > 0, Metric.ball v r ⊆ (A.chart i).target ∧
      ∫⁻ u in Metric.ball v r \ {u | (τ i ∘ (A.chart i).symm) u = 0},
        ENNReal.ofReal (‖F i ((A.chart i).symm u)‖ ^ 2) < ⊤ := by
  have hMo : IsOpen (nz A τ) := nz_isOpen_of_isSec A hτ
  obtain ⟨U, hU, hfin⟩ := hloc ((A.chart i).symm v)
  obtain ⟨U', hU'U, hU'o, hyU'⟩ := mem_nhds_iff.1 hU
  have hTo : IsOpen ((A.chart i).target ∩ (A.chart i).symm ⁻¹' U') :=
    (A.chart i).isOpen_inter_preimage_symm hU'o
  obtain ⟨r0, hr0, hB0⟩ := Metric.isOpen_iff.1 hTo v ⟨hv, hyU'⟩
  have hK : Metric.closedBall v (r0 / 2) ⊆ (A.chart i).target ∩ (A.chart i).symm ⁻¹' U' :=
    (Metric.closedBall_subset_ball (by linarith)).trans hB0
  have hqc : ContinuousOn (fun u => Real.exp (A.ph la i ((A.chart i).symm u) -
      A.ph A.kap i ((A.chart i).symm u))) (Metric.closedBall v (r0 / 2)) :=
    (Real.continuous_exp.comp_continuousOn
      ((A.smooth_ph la i).continuousOn.sub (A.smooth_ph A.kap i).continuousOn)).mono
      (hK.trans inter_subset_left)
  obtain ⟨C, hC⟩ := (isCompact_closedBall v (r0 / 2)).exists_bound_of_continuousOn hqc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC v (Metric.mem_closedBall_self (by linarith)))
  have hBt : Metric.ball v (r0 / 2) ⊆ (A.chart i).target :=
    (Metric.ball_subset_closedBall.trans hK).trans inter_subset_left
  refine ⟨r0 / 2, by linarith, hBt, ?_⟩
  have hSm : MeasurableSet ((A.chart i).source ∩ nz A τ ∩ U') :=
    (((A.chart i).open_source.inter hMo).inter hU'o).measurableSet
  have hgc : ContinuousOn (fun x => ENNReal.ofReal (‖F i x‖ ^ 2 * Real.exp (-A.ph la i x)))
      ((A.chart i).source ∩ nz A τ ∩ U') :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (((fn_contOn_sec A hFs i).mono inter_subset_left).norm.pow 2 |>.mul
        (Real.continuous_exp.comp_continuousOn
          ((fn_contOn_ph A la i).mono (inter_subset_left.trans inter_subset_left)).neg))
  have hmg : Measurable (((A.chart i).source ∩ nz A τ ∩ U').indicator
      (fun x => ENNReal.ofReal (‖F i x‖ ^ 2 * Real.exp (-A.ph la i x)))) := by
    classical
    rw [← Set.piecewise_eq_indicator]
    exact hgc.measurable_piecewise continuousOn_const hSm
  have hmeas : MeasurableSet (Metric.ball v (r0 / 2) \ {u | (τ i ∘ (A.chart i).symm) u = 0}) := by
    have : IsOpen (Metric.ball v (r0 / 2) ∩ (τ i ∘ (A.chart i).symm) ⁻¹' {0}ᶜ) :=
      ((nz_coeff_diff A hτ i).continuousOn.mono hBt).isOpen_inter_preimage Metric.isOpen_ball
        isOpen_compl_singleton
    exact this.measurableSet
  calc ∫⁻ u in Metric.ball v (r0 / 2) \ {u | (τ i ∘ (A.chart i).symm) u = 0},
        ENNReal.ofReal (‖F i ((A.chart i).symm u)‖ ^ 2)
      ≤ ∫⁻ u in Metric.ball v (r0 / 2) \ {u | (τ i ∘ (A.chart i).symm) u = 0},
        ENNReal.ofReal C * (fnRho A i u * ((A.chart i).source ∩ nz A τ ∩ U').indicator
          (fun x => ENNReal.ofReal (‖F i x‖ ^ 2 * Real.exp (-A.ph la i x))) ((A.chart i).symm u)) := by
        refine setLIntegral_mono' hmeas fun u hu => ?_
        have hut : u ∈ (A.chart i).target := hBt hu.1
        have hsu : (A.chart i).symm u ∈ (A.chart i).source := (A.chart i).map_target hut
        have hM : (A.chart i).symm u ∈ nz A τ := (nz_coeff_ne_iff' A hτ hut).1 hu.2
        have hU' : (A.chart i).symm u ∈ U' := (hK (Metric.ball_subset_closedBall hu.1)).2
        have hmem : (A.chart i).symm u ∈ (A.chart i).source ∩ nz A τ ∩ U' := ⟨⟨hsu, hM⟩, hU'⟩
        rw [Set.indicator_of_mem (s := (A.chart i).source ∩ nz A τ ∩ U') hmem]
        unfold fnRho
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hC0]
        apply ENNReal.ofReal_le_ofReal
        have hq := hC u (Metric.ball_subset_closedBall hu.1)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hq
        have e0 : Real.exp (A.ph la i ((A.chart i).symm u) - A.ph A.kap i ((A.chart i).symm u)) *
            Real.exp (A.ph A.kap i ((A.chart i).symm u)) *
            Real.exp (-A.ph la i ((A.chart i).symm u)) = 1 := by
          rw [← Real.exp_add, ← Real.exp_add]; simp
        calc ‖F i ((A.chart i).symm u)‖ ^ 2
            = Real.exp (A.ph la i ((A.chart i).symm u) - A.ph A.kap i ((A.chart i).symm u)) *
              (Real.exp (A.ph A.kap i ((A.chart i).symm u)) *
                (‖F i ((A.chart i).symm u)‖ ^ 2 * Real.exp (-A.ph la i ((A.chart i).symm u)))) := by
              linear_combination (-‖F i ((A.chart i).symm u)‖ ^ 2) * e0
          _ ≤ _ := mul_le_mul_of_nonneg_right hq (by positivity)
    _ ≤ ∫⁻ u in (A.chart i).target,
        ENNReal.ofReal C * (fnRho A i u * ((A.chart i).source ∩ nz A τ ∩ U').indicator
          (fun x => ENNReal.ofReal (‖F i x‖ ^ 2 * Real.exp (-A.ph la i x))) ((A.chart i).symm u)) :=
        lintegral_mono_set (sdiff_subset.trans hBt)
    _ = ENNReal.ofReal C * ∫⁻ x in (A.chart i).source, ((A.chart i).source ∩ nz A τ ∩ U').indicator
          (fun x => ENNReal.ofReal (‖F i x‖ ^ 2 * Real.exp (-A.ph la i x))) x ∂A.mu := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, fn_lint A i hmg]
    _ ≤ ENNReal.ofReal C * ∫⁻ x in U ∩ nz A τ, ENNReal.ofReal (A.nsq la F x) ∂A.mu := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        calc _ ≤ ∫⁻ x, ((A.chart i).source ∩ nz A τ ∩ U').indicator
              (fun x => ENNReal.ofReal (‖F i x‖ ^ 2 * Real.exp (-A.ph la i x))) x ∂A.mu :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ x in (A.chart i).source ∩ nz A τ ∩ U',
              ENNReal.ofReal (‖F i x‖ ^ 2 * Real.exp (-A.ph la i x)) ∂A.mu := lintegral_indicator hSm _
          _ = ∫⁻ x in (A.chart i).source ∩ nz A τ ∩ U',
              ENNReal.ofReal (A.nsq la F x) ∂A.mu :=
              setLIntegral_congr_fun hSm fun x hx => by rw [fn_nsq_eq A hFs hx.1.1 hx.1.2]
          _ ≤ _ := lintegral_mono_set fun x (hx : x ∈ (A.chart i).source ∩ nz A τ ∩ U') =>
              (⟨hU'U hx.2, hx.1.2⟩ : x ∈ U ∩ nz A τ)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
end GlobalTheory.OTY
