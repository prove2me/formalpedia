-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P16.lemma3_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T06:48:33.362559+00:00
-- url     : https://prove2.me/submissions/64ed1d0e-f837-48c6-acd5-8d2f69dfb2b0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_13.hex_cd.Thm_QAlgorithms_Papers_Independent_Next46_P16_lemma2_1
import Definitions.hex_3e.hex_71.Def_QAlgorithms_Papers_Independent_Next46_P16
noncomputable section

open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open scoped BigOperators ENNReal Topology
open QAlgorithms.Papers.Independent.Next46.P16
namespace SchwartzLift

variable {n : ℕ}

lemma test_zero (f : Schwartz n) : testAction 0 0 f = f := by
  have h (A : Fin n → Schwartz n →L[ℂ] Schwartz n) (g : Schwartz n) :
      multiAction A 0 g = g := by
    unfold multiAction
    induction List.finRange n with
    | nil => rfl
    | cons i l ih => simp
  rw [testAction, h, h]

abbrev inc (n : ℕ) : Schwartz n →L[ℂ] CanonicalHilbert n :=
  SchwartzMap.toLpCLM ℂ ℂ 2 volume

lemma scaled_form (T : CanonicalOperator n) (x : CanonicalHilbert n) (M : ℝ)
    (h : ∀ g : Schwartz n, ‖inc n g‖ ≤ 1 → ‖inner ℂ x (T (inc n g))‖ ≤ M)
    (v : CanonicalHilbert n) : ‖inner ℂ x (T v)‖ ≤ M * ‖v‖ := by
  have dense : DenseRange (inc n) := SchwartzMap.denseRange_toLpCLM (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  refine dense.induction_on v (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro g
  by_cases hg : inc n g = 0
  · simp [hg]
  have hn := norm_pos_iff.mpr hg
  have ha := h ((‖inc n g‖ : ℂ)⁻¹ • g) (by
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact le_of_eq (inv_mul_cancel₀ hn.ne'))
  rw [map_smul, map_smul, inner_smul_right, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), inv_mul_eq_div] at ha
  exact (div_le_iff₀ hn).mp ha

lemma vector_bound (T : CanonicalOperator n) (a b : MultiIndex n)
    (h : BddAbove (operatorFormValues T a 0 b 0)) (v : CanonicalHilbert n) :
    BddAbove (vectorFormValues (T v) a b) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M * ‖v‖, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  refine scaled_form T _ M ?_ v
  intro g hg
  apply hM
  exact ⟨f, g, hf, hg, by rw [test_zero]; rfl⟩

theorem lift (T : CanonicalOperator n)
    (h : ∀ a b : MultiIndex n, BddAbove (operatorFormValues T a 0 b 0))
    (char : ∀ v : CanonicalHilbert n, IsSchwartzVector v ↔
      ∀ a b : MultiIndex n, BddAbove (vectorFormValues v a b)) :
    ∃ U : CanonicalHilbert n →ₗ[ℂ] Schwartz n,
      (∀ v, schwartzToHilbert (U v) = T v) ∧
      IsClosed (U.graph : Set (CanonicalHilbert n × Schwartz n)) := by
  have hall (v : CanonicalHilbert n) : ∃ g : Schwartz n, inc n g = T v :=
    (char (T v)).2 (fun a b => vector_bound T a b (h a b) v)
  choose u hu using hall
  have hi : Function.Injective (inc n) := SchwartzMap.injective_toLp 2 volume
  let U : CanonicalHilbert n →ₗ[ℂ] Schwartz n :=
    { toFun := u
      map_add' := fun x y => hi (by simp only [map_add, hu])
      map_smul' := fun c x => hi (by simp only [map_smul, hu, RingHom.id_apply]) }
  refine ⟨U, hu, ?_⟩
  have he : (U.graph : Set (CanonicalHilbert n × Schwartz n)) =
      {p | T p.1 = inc n p.2} := by
    ext p
    change p.2 = u p.1 ↔ T p.1 = inc n p.2
    rw [← hu, hi.eq_iff, eq_comm]
  rw [he]
  exact isClosed_eq (by fun_prop) (by fun_prop)

section

variable (T : CanonicalOperator n) (U : CanonicalHilbert n →ₗ[ℂ] Schwartz n)
  (hu : ∀ v, schwartzToHilbert (U v) = T v)
include hu

lemma eval_cont (x : Configuration n) :
    ∃ L : CanonicalHilbert n →L[ℂ] ℂ, ∀ v, L v = U v x := by
  let B := fun r : ℝ => Metric.ball x r
  let m := fun r : ℝ => volume.real (B r)
  let L : ℝ → CanonicalHilbert n →L[ℂ] ℂ := fun r =>
    (m r)⁻¹ • (innerSL ℂ (indicatorConstLp 2 (show MeasurableSet (B r) from
      measurableSet_ball) (μ := volume) measure_ball_ne_top 1)).comp T
  have hs : Tendsto B (𝓝[>] 0) (𝓝 x).smallSets := by
    rw [tendsto_smallSets_iff]
    intro s h
    obtain ⟨ε, he, he'⟩ := Metric.mem_nhds_iff.mp h
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds he)] with r hr
    exact (Metric.ball_subset_ball hr.le).trans he'
  have h : Tendsto (fun r v => L r v) (𝓝[>] 0) (𝓝 fun v => U v x) := by
    rw [tendsto_pi_nhds]
    intro v
    have h0 := (U v).continuous.continuousAt.integral_sub_linear_isLittleO_ae
      (μ := volume) (U v).continuous.stronglyMeasurable.stronglyMeasurableAtFilter hs m
    have h1 := h0.tendsto_inv_smul_nhds_zero.add (tendsto_const_nhds (x := U v x))
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hm : m r ≠ 0 := (ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr).ne' measure_ball_ne_top).ne'
    change (m r)⁻¹ • ((∫ y in B r, U v y) - m r • U v x) + U v x =
      (m r)⁻¹ • inner ℂ (indicatorConstLp 2 _ _ 1) (T v)
    rw [smul_sub, inv_smul_smul₀ hm, sub_add_cancel,
      L2.inner_indicatorConstLp_one, ← hu]
    congr 1
    exact setIntegral_congr_ae measurableSet_ball
      ((U v).coeFn_toLp 2 volume |>.mono fun y hy _ => hy.symm)
  exact ⟨continuousLinearMapOfTendsto L h, fun _ => rfl⟩
lemma jet_cont (k : ℕ) (x : Configuration n) (a : Fin k → Configuration n) :
    ∃ L : CanonicalHilbert n →L[ℂ] ℂ, ∀ v, L v = iteratedFDeriv ℝ k (U v) x a := by
  induction k generalizing x with
  | zero => simpa only [iteratedFDeriv_zero_apply] using eval_cont T U hu x
  | succ k ih =>
    choose D hD using (fun y => ih y (Fin.tail a))
    let L : ℝ → CanonicalHilbert n →L[ℂ] ℂ :=
      fun t => t⁻¹ • (D (x + t • a 0) - D x)
    have h : Tendsto (fun r v => L r v) (𝓝[≠] 0)
        (𝓝 fun v => iteratedFDeriv ℝ (k+1) (U v) x a) := by
      rw [tendsto_pi_nhds]
      intro v
      have hd : Differentiable ℝ (iteratedFDeriv ℝ k (U v)) :=
        ((U v).smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top k)
      have h1 := ((hd x).hasFDerivAt.hasLineDerivAt (a 0)).tendsto_slope_zero
      have h2 := ((continuous_eval_const (Fin.tail a)).tendsto _).comp h1
      simpa only [Function.comp_def, L, smul_apply, sub_apply,
        hD, iteratedFDeriv_succ_apply_left] using h2
    exact ⟨continuousLinearMapOfTendsto L h, fun _ => rfl⟩

theorem automatic : Continuous U := by
  apply (schwartz_withSeminorms ℂ (Configuration n) ℂ).continuous_of_continuous_comp U
  rintro ⟨i,k⟩
  apply Seminorm.continuous_of_lowerSemicontinuous
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro M
  let S := {v | SchwartzMap.seminorm ℂ i k (U v) ≤ M}
  change IsClosed S
  apply isClosed_of_closure_subset
  intro v hv
  have hm : 0 ≤ M := by
    obtain ⟨w, hw⟩ := Set.nonempty_of_mem (show v ∈ closure S from hv) |>.of_closure
    exact le_trans (apply_nonneg (SchwartzMap.seminorm ℂ i k) (U w)) hw
  refine SchwartzMap.seminorm_le_bound ℂ i k (U v) hm ?_
  intro x
  let W := fun w => (‖x‖ ^ i : ℝ) • iteratedFDeriv ℝ k (U w) x
  have hw (w) : ‖W w‖ = ‖x‖ ^ i * ‖iteratedFDeriv ℝ k (U w) x‖ :=
    by unfold W; rw [ norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [← hw]
  apply ContinuousMultilinearMap.opNorm_le_bound hm
  intro a
  obtain ⟨L, hL⟩ := jet_cont T U hu k x a
  have hc : Continuous (fun w => ‖W w a‖) := by
    simp only [W, smul_apply, ← hL]
    fun_prop
  refine closure_minimal (t := {w | ‖W w a‖ ≤ M * ∏ j, ‖a j‖}) ?_
    (isClosed_le hc continuous_const) hv
  intro w h
  refine ((W w).le_opNorm a).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [hw]
  exact (SchwartzMap.le_seminorm ℂ i k (U w) x).trans h
end
end SchwartzLift

theorem solution (n : ℕ) (hn : 0 < n) (T : CanonicalOperator n)
    (hT : ∀ a b : MultiIndex n, BddAbove (operatorFormValues T a 0 b 0)) :
    ∃ U : CanonicalHilbert n →L[ℂ] Schwartz n,
      ∀ v : CanonicalHilbert n, schwartzToHilbert (U v) = T v := by
  obtain ⟨U, hu, _⟩ := SchwartzLift.lift T hT (lemma2_1 n hn).1
  exact ⟨⟨U, SchwartzLift.automatic T U hu⟩, hu⟩

end
