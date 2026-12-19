-- Prove2me | solution 1 for UnstructuredDemand.case2_bias_corrected_limit_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:07:58.148387+00:00
-- url     : https://prove2.me/submissions/12ffd92d-7d3a-4a3f-8b72-b205b59b0cb3

import Mathlib
import Definitions.hex_a8.hex_2d.Def_UnstructuredDemand_Case2Influence
import Theorems.hex_c1.hex_79.Thm_UnstructuredDemand_C2_zeta_version
import Theorems.hex_c1.hex_81.Thm_UnstructuredDemand_C2_case2_linear_expansion
import Theorems.hex_4f.hex_3b.Thm_UnstructuredDemand_S_exists_std_gaussian
import Theorems.hex_31.hex_79.Thm_UnstructuredDemand_S_stable_of_charFun
import Theorems.hex_dd.hex_f8.Thm_UnstructuredDemand_S_stable_slutsky

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.C2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
/-- i.i.d. CLT in characteristic-function form, for a sequence a.e. equal to the
normalized sums. -/
theorem cf_clt (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hXm : ∀ k, Measurable (X k)) (hind : iIndepFun X μ)
    (hid : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hL2 : MemLp (X 0) 2 μ)
    (h0 : ∫ w, X 0 w ∂μ = 0) (v : ℝ) (hv : ∫ w, X 0 w ^ 2 ∂μ = v)
    (S : ℕ → Ω → ℝ) (hS : ∀ n, S n =ᵐ[μ] fun w => (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, X k w)
    (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ w, Complex.exp (((t * S n w : ℝ) : ℂ) * Complex.I) ∂μ) atTop
      (𝓝 ((Real.exp (-(v * t ^ 2) / 2) : ℝ) : ℂ)) := by
  have hVar : Var[X 0; μ] = v := by
    rw [variance_eq_integral (hXm 0).aemeasurable]
    have : μ[X 0] = 0 := h0
    simp only [this, sub_zero]
    exact hv
  have hv0 : 0 ≤ v := hVar ▸ variance_nonneg _ _
  have : IsProbabilityMeasure (gaussianReal 0 (Var[X 0; μ]).toNNReal) := inferInstance
  have hY : HasLaw (id : ℝ → ℝ) (gaussianReal 0 (Var[X 0; μ]).toNNReal)
      (gaussianReal 0 (Var[X 0; μ]).toNNReal) := HasLaw.id
  have hT := tendstoInDistribution_inv_sqrt_mul_sum_sub hY hL2 hind hid
  have hcf := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hT.tendsto) t
  simp only [ProbabilityMeasure.coe_mk] at hcf
  have h0' : μ[X 0] = 0 := h0
  have heq : ∀ n : ℕ, ∫ w, Complex.exp (((t * S n w : ℝ) : ℂ) * Complex.I) ∂μ =
      charFun (μ.map (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X k ω - n * μ[X 0]))) t := by
    intro n
    rw [charFun_apply_real, integral_map (hT.forall_aemeasurable n) (by fun_prop)]
    refine integral_congr_ae ?_
    filter_upwards [hS n] with w hw
    rw [hw, h0']
    simp only [mul_zero, sub_zero]
    congr 1
    push_cast
    ring
  simp_rw [heq]
  convert hcf using 2
  rw [Measure.map_id, charFun_gaussianReal]
  rw [hVar, Real.coe_toNNReal _ hv0]
  push_cast
  congr 1
  ring
end UnstructuredDemand.C2
open MeasureTheory ProbabilityTheory Filter Topology
namespace UnstructuredDemand.C2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}
theorem zeta_charFun (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA3 : Case2Assumption3 E μ) :
    (∀ n : ℕ, AEMeasurable (fun w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, zeta E μ i w) μ) ∧
    ∀ t : ℝ, Tendsto (fun n : ℕ => ∫ w, Complex.exp
        (((t * ((Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, zeta E μ i w)) : ℝ) * Complex.I) ∂μ)
      atTop (𝓝 ((Real.exp (-(case2Variance E μ * t ^ 2) / 2) : ℝ) : ℂ)) := by
  obtain ⟨X, hXm, hind, hid, hL2, h0, hv, hzae⟩ := zeta_version E μ hA3
  have hSae : ∀ n : ℕ, (fun w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, zeta E μ i w) =ᵐ[μ]
      fun w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i w := by
    intro n
    filter_upwards [ae_all_iff.2 hzae] with w hw
    simp only [hw]
  refine ⟨fun n => ?_, fun t => cf_clt μ X hXm hind hid hL2 h0 _ hv _ hSae t⟩
  have hm : Measurable (fun w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i w) :=
    (Finset.measurable_sum _ fun i _ => hXm i).const_mul _
  exact hm.aemeasurable.congr (hSae n).symm
theorem g5_of_expansion (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA3 : Case2Assumption3 E μ)
    (hexp : StochLittleO μ (fun n w ↦ Real.sqrt n * (case2BiasCorrected E n w - case2Kappa0 E μ) -
      (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, zeta E μ i w) (fun _ ↦ 1)) :
    ∃ Z : Ω → ℝ,
      InDistribution_v2 μ
        (fun n w ↦ Real.sqrt n * (case2BiasCorrected E n w - case2Kappa0 E μ)) Z ∧
      IsCenteredNormal μ Z (case2Variance E μ) := by
  obtain ⟨X, hXm, hind, hid, hL2, h0, hv, hzae⟩ := zeta_version E μ hA3
  obtain ⟨hSm, hcf⟩ := zeta_charFun E μ hA3
  set v := case2Variance E μ with hvdef
  set Sn : ℕ → Ω → ℝ := fun n w => (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, zeta E μ i w with hSn
  have hv0 : 0 ≤ v := by rw [← hv]; exact integral_nonneg fun w => sq_nonneg _
  rcases hv0.eq_or_lt with hv0 | hvpos
  ·
    have hX0 : X 0 =ᵐ[μ] 0 := by
      have : ∫ w, X 0 w ^ 2 ∂μ = 0 := by rw [hv, ← hv0]
      have h2 := (integral_eq_zero_iff_of_nonneg (fun w => sq_nonneg (X 0 w))
        hL2.integrable_sq).1 this
      filter_upwards [h2] with w hw
      simpa using hw
    have hXk : ∀ k, X k =ᵐ[μ] 0 := by
      intro k
      have hm := (hid k).measure_mem_eq (measurableSet_singleton (0:ℝ)).compl
      have h0' : μ (X 0 ⁻¹' {0}ᶜ) = 0 := by
        rw [Filter.EventuallyEq, ae_iff] at hX0; exact hX0
      rw [Filter.EventuallyEq, ae_iff]
      exact hm.trans h0'
    have hS0 : ∀ n, Sn n =ᵐ[μ] 0 := by
      intro n
      filter_upwards [ae_all_iff.2 hzae, ae_all_iff.2 hXk] with w h1 h2
      simp [hSn, h1, h2]
    refine ⟨fun _ => 0, ?_, ?_⟩
    · have hst : StableInDistribution_v2 μ ⊥ (fun _ _ => (0:ℝ)) (fun _ => 0) :=
        ⟨bot_le, measurable_const, fun z _ A _ => tendsto_const_nhds⟩
      refine UnstructuredDemand.S.stable_slutsky μ _ _ _ ?_ ⊥ hst
      refine TendstoInMeasure.congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl hexp
      filter_upwards [hS0 n] with w hw
      simp only [hSn] at hw
      simp [hw]
    · refine ⟨measurable_const, le_of_eq hv0, fun t => ?_⟩
      simp [← hv0]
  ·
    have hq0 : 0 < μ {w | X 0 w ≤ 0} := by
      rw [pos_iff_ne_zero]
      intro h
      · 
        have hpos : ∀ᵐ w ∂μ, 0 < X 0 w := by
          rw [ae_iff]; simpa [not_lt] using h
        have : 0 < ∫ w, X 0 w ∂μ := by
          rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun w hw => hw.le)
            (hL2.integrable (by norm_num))]
          have hsupp : Function.support (X 0) =ᵐ[μ] (Set.univ : Set Ω) := by
            filter_upwards [hpos] with w hw
            show (w ∈ Function.support (X 0)) = (w ∈ Set.univ)
            simp [Function.mem_support, hw.ne']
          rw [measure_congr hsupp]; simp
        linarith
    have hq1 : μ {w | X 0 w ≤ 0} < 1 := by
      refine lt_of_le_of_ne prob_le_one fun h => ?_
      have hle : ∀ᵐ w ∂μ, X 0 w ≤ 0 := by
        have hm : MeasurableSet {w | X 0 w ≤ 0} := measurableSet_le (hXm 0) measurable_const
        have : μ {w | X 0 w ≤ 0}ᶜ = 0 := by rw [prob_compl_eq_zero_iff hm]; exact h
        rw [ae_iff]; rw [Set.compl_ofPred] at this; simpa [not_le] using this
      have hz : (fun w => -X 0 w) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (hle.mono fun w hw => by simpa using hw)
          (hL2.integrable (by norm_num)).neg).1 (by
            show ∫ w, -X 0 w ∂μ = 0
            rw [integral_neg, h0, neg_zero])
      have : ∫ w, X 0 w ^ 2 ∂μ = 0 := by
        rw [integral_eq_zero_of_ae]
        filter_upwards [hz] with w hw
        simp only [Pi.zero_apply, neg_eq_zero] at hw
        simp [hw]
      linarith
    obtain ⟨G, hGm', hGlaw⟩ := UnstructuredDemand.S.exists_std_gaussian μ X hXm hind hid 0 hq0 hq1
    have hGm : Measurable G := hGm'.mono (iSup_le fun k => (hXm k).comap_le) le_rfl
    have hcf' : ∀ A : Set Ω, MeasurableSet[⊥] A → ∀ t : ℝ,
        Tendsto (fun n => ∫ w in A, Complex.exp (((t * Sn n w : ℝ) : ℂ) * Complex.I) ∂μ) atTop
          (𝓝 (∫ w in A, ((Real.exp (-((fun _ => v) w * t ^ 2) / 2) : ℝ) : ℂ) ∂μ)) := by
      intro A hA t
      rcases MeasurableSpace.measurableSet_bot_iff.1 hA with rfl | rfl
      · simp
      · simp only [Measure.restrict_univ, integral_const, probReal_univ, one_smul]
        exact hcf t
    obtain ⟨hst, hmix⟩ := UnstructuredDemand.S.stable_of_charFun μ G hGm hGlaw Sn hSm ⊥ bot_le
      (indep_bot_left _) (fun _ => v) measurable_const (fun _ => hv0) hcf'
    refine ⟨_, UnstructuredDemand.S.stable_slutsky μ Sn _ _ hexp ⊥ hst, hst.2.1, hv0, fun t => ?_⟩
    have := hmix.2.2.2.2 Set.univ MeasurableSet.univ t
    simp only [Measure.restrict_univ, integral_const, probReal_univ, one_smul] at this
    exact this
theorem g5_final (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA3 : Case2Assumption3 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (inversePowerRate (1 / 4))) :
    ∃ Z : Ω → ℝ,
      InDistribution_v2 μ
        (fun n w ↦ Real.sqrt n * (case2BiasCorrected E n w - case2Kappa0 E μ)) Z ∧
      IsCenteredNormal μ Z (case2Variance E μ) :=
  g5_of_expansion E μ hA3 (case2_linear_expansion E μ hA3 hγ)
end UnstructuredDemand.C2

open UnstructuredDemand

open MeasureTheory


theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (dγ J dθ de dObs : ℕ)
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA3 : Case2Assumption3 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0)
      (inversePowerRate (1 / 4))) :
    ∃ Z : Ω → ℝ,
      InDistribution_v2 μ
        (fun n w ↦ Real.sqrt n * (case2BiasCorrected E n w - case2Kappa0 E μ)) Z ∧
      IsCenteredNormal μ Z (case2Variance E μ) := by
  exact UnstructuredDemand.C2.g5_final E μ hA3 hγ


