-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Next46.P16.theorem3_12
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T07:24:43.88304+00:00
-- url     : https://prove2.me/submissions/e67666ed-c766-4110-b81e-089ffc175836
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_13.hex_cd.Thm_QAlgorithms_Papers_Independent_Next46_P16_lemma2_1
import Definitions.hex_3e.hex_71.Def_QAlgorithms_Papers_Independent_Next46_P16
noncomputable section

open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open scoped BigOperators ENNReal Topology
open QAlgorithms.Papers.Independent.Next46.P16
namespace SchwartzFrechet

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

open Topology

abbrev Idx (n : ℕ) := MultiIndex n × MultiIndex n × MultiIndex n × MultiIndex n
structure Pair (n : ℕ) where
  f : Schwartz n
  g : Schwartz n
  hf : ‖inc n f‖ ≤ 1
  hg : ‖inc n g‖ ≤ 1

instance : TopologicalSpace (Pair n) := ⊥
instance : DiscreteTopology (Pair n) := ⟨rfl⟩
def zeroPair (n : ℕ) : Pair n := ⟨0,0,by rw [map_zero, norm_zero]; exact zero_le_one,by rw [map_zero, norm_zero]; exact zero_le_one⟩
abbrev Table (n : ℕ) := BoundedContinuousFunction (Pair n) ℂ
abbrev Ambient (n : ℕ) := CanonicalOperator n × (Idx n → Table n)

def valAt (T : CanonicalOperator n) (i : Idx n) (p : Pair n) : ℂ :=
  inner ℂ (inc n (testAction i.1 i.2.2.1 p.f))
    (T (inc n (testAction i.2.1 i.2.2.2 p.g)))

def bound (T : CanonicalOperator n) (i : Idx n) :=
  operatorFormBound T i.1 i.2.1 i.2.2.1 i.2.2.2

lemma le_bound (S : SchwartzOperator n) (i : Idx n) (p : Pair n) :
    ‖valAt S.val i p‖ ≤ bound S.val i :=
  le_csSup (S.property i.1 i.2.1 i.2.2.1 i.2.2.2) ⟨p.f,p.g,p.hf,p.hg,rfl⟩

def table (i : Idx n) : SchwartzOperator n →ₗ[ℂ] Table n where
  toFun S := BoundedContinuousFunction.ofNormedAddCommGroup
    (valAt S.val i) continuous_of_discreteTopology (bound S.val i) (le_bound S i)
  map_add' S T := by
    ext p
    change valAt (S.val + T.val) i p = valAt S.val i p + valAt T.val i p
    simp [valAt, inner_add_right]
  map_smul' c S := by
    ext p
    change valAt (c • S.val) i p = c • valAt S.val i p
    simp [valAt, inner_smul_right]

lemma bound_eq (S : SchwartzOperator n) (i : Idx n) : bound S.val i = ‖table i S‖ := by
  have h := le_bound S i (zeroPair n)
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, (zeroPair n).f,(zeroPair n).g,(zeroPair n).hf,(zeroPair n).hg,rfl⟩
    · rintro _ ⟨f,g,hf,hg,rfl⟩
      exact (table i S).norm_coe_le_norm ⟨f,g,hf,hg⟩
  · exact (BoundedContinuousFunction.norm_le ((norm_nonneg _).trans h)).mpr (le_bound S i)

lemma op_le (S : SchwartzOperator n) : ‖S.val‖ ≤ ‖table 0 S‖ := by
  apply S.val.opNorm_le_bound (norm_nonneg _)
  intro v
  have hh := scaled_form (ContinuousLinearMap.id ℂ (CanonicalHilbert n))
    (S.val v) (‖table 0 S‖ * ‖v‖) (by
      intro f hf
      rw [ContinuousLinearMap.id_apply, norm_inner_symm]
      refine scaled_form S.val (inc n f) _ ?_ v
      intro g hg
      have h := (table (0 : Idx n) S).norm_coe_le_norm ⟨f,g,hf,hg⟩
      change ‖inner ℂ (inc n (testAction 0 0 f)) (S.val (inc n (testAction 0 0 g)))‖ ≤ _ at h
      rwa [test_zero, test_zero] at h) (S.val v)
  rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, norm_pow,
      RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), sq] at hh
  by_cases hv : S.val v = 0
  · rw [hv, norm_zero]; positivity
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hv)

def emb (n : ℕ) : SchwartzOperator n →ₗ[ℂ] Ambient n :=
  (schwartzSubmodule n).subtype.prod (LinearMap.pi table)



theorem graph_closed : IsClosed (Set.range (emb n)) := by
  have he : Set.range (emb n) =
      ⋂ (i : Idx n) (p : Pair n), {z : Ambient n | z.2 i p = valAt z.1 i p} := by
    ext z
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, rfl⟩ i p
      rfl
    intro hz
    have hS : IsSchwartzOperator z.1 := by
      intro a ar b br
      let i : Idx n := (a,ar,b,br)
      refine ⟨‖z.2 i‖, ?_⟩
      rintro _ ⟨f,g,hf,hg,rfl⟩
      have h := (z.2 i).norm_coe_le_norm ⟨f,g,hf,hg⟩
      rw [hz] at h
      exact h
    refine ⟨⟨z.1,hS⟩, Prod.ext rfl ?_⟩
    funext i
    exact BoundedContinuousFunction.ext (fun p => (hz i p).symm)
  rw [he]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro p
  apply isClosed_eq
  · exact (continuous_eval_const p).comp ((continuous_apply i).comp continuous_snd)
  · unfold valAt
    fun_prop


lemma dist_table (S T : SchwartzOperator n) (i : Idx n) :
    dist (table i T) (table i S) = bound (T.val - S.val) i := by
  rw [dist_eq_norm, ← map_sub, ← bound_eq]
  rfl

theorem inducing (n : ℕ) :
    letI : TopologicalSpace (SchwartzOperator n) := schwartzOperatorTopology n
    IsInducing (emb n) := by
  let : TopologicalSpace (SchwartzOperator n) := schwartzOperatorTopology n
  have basic (S : SchwartzOperator n) (i : Idx n) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ T in 𝓝 S, dist (table i T) (table i S) < ε := by
    have ho : IsOpen {T : SchwartzOperator n | dist (table i T) (table i S) < ε} := by
      apply TopologicalSpace.GenerateOpen.basic
      refine ⟨S,i.1,i.2.1,i.2.2.1,i.2.2.2,ε,hε,?_⟩
      ext T
      simp only [Set.mem_ofPred_eq, dist_table, bound]
    exact ho.mem_nhds (show dist (table i S) (table i S) < ε by simpa)
  constructor
  apply le_antisymm
  · apply continuous_iff_le_induced.mp
    apply Continuous.prodMk
    · refine continuous_iff_continuousAt.mpr fun S => Metric.tendsto_nhds.mpr ?_
      intro ε hε
      filter_upwards [basic S 0 ε hε] with T h
      change dist T.val S.val < ε
      rw [dist_eq_norm]
      rw [dist_eq_norm, ← map_sub] at h
      exact lt_of_le_of_lt (op_le (T-S)) h
    · apply continuous_pi
      intro i
      exact continuous_iff_continuousAt.mpr fun S => Metric.tendsto_nhds.mpr (basic S i)
  · apply le_generateFrom
    rintro _ ⟨S,a,ar,b,br,ε,hε,rfl⟩
    let i : Idx n := (a,ar,b,br)
    apply isOpen_induced_iff.mpr
    refine ⟨{z : Ambient n | dist (z.2 i) (table i S) < ε},
      isOpen_lt (by fun_prop) continuous_const, ?_⟩
    ext T
    change dist (table i T) (table i S) < ε ↔ _
    rw [dist_table]
    rfl

theorem group_of_embedding {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℂ E] [Module ℂ F]
    [TopologicalSpace E] [TopologicalSpace F] [IsTopologicalAddGroup F]
    (f : E →ₗ[ℂ] F) (h : IsInducing f) : IsTopologicalAddGroup E where
  continuous_add := by
    apply h.continuous_iff.mpr
    simp only [Function.comp_def, map_add]
    exact (h.continuous.comp continuous_fst).add (h.continuous.comp continuous_snd)
  continuous_neg := by
    apply h.continuous_iff.mpr
    simp only [Function.comp_def, map_neg]
    exact h.continuous.neg

end SchwartzFrechet
open SchwartzFrechet Topology

end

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

end

noncomputable section

open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open scoped BigOperators ENNReal Topology
open QAlgorithms.Papers.Independent.Next46.P16
namespace RangeBounds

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

lemma vnonempty (v : CanonicalHilbert n) (a b : MultiIndex n) :
    (vectorFormValues v a b).Nonempty := by
  have h : ‖inc n 0‖ ≤ 1 := by rw [map_zero, norm_zero]; exact zero_le_one
  exact ⟨_, 0, h, rfl⟩

lemma ononempty (T : CanonicalOperator n) (a b : MultiIndex n) :
    (operatorFormValues T a 0 b 0).Nonempty := by
  have h : ‖inc n 0‖ ≤ 1 := by rw [map_zero, norm_zero]; exact zero_le_one
  exact ⟨_, 0, 0, h, h, rfl⟩

theorem left (T : CanonicalOperator n) (a b : MultiIndex n)
    (h : BddAbove (operatorFormValues T a 0 b 0)) :
    BddAbove (rangeSeminormValues T a b) ∧
    operatorFormBound T a 0 b 0 = sSup (rangeSeminormValues T a b) := by
  let M := operatorFormBound T a 0 b 0
  have hM : 0 ≤ M := by
    obtain ⟨r, hr⟩ := ononempty T a b
    refine le_trans ?_ (le_csSup h hr)
    obtain ⟨_,_,_,_,rfl⟩ := hr
    exact norm_nonneg _
  have hv (v : CanonicalHilbert n) (h1 : ‖v‖ ≤ 1) :
      M ∈ upperBounds (vectorFormValues (T v) a b) := by
    rintro _ ⟨f,hf,rfl⟩
    refine le_trans (scaled_form T _ M ?_ v) (mul_le_of_le_one_right hM h1)
    intro g hg
    exact le_csSup h ⟨f,g,hf,hg,by rw [test_zero]; rfl⟩
  have hb : M ∈ upperBounds (rangeSeminormValues T a b) := by
    rintro _ ⟨v,h1,rfl⟩
    exact csSup_le (vnonempty _ _ _) (hv v h1)
  refine ⟨⟨M,hb⟩, le_antisymm (csSup_le (ononempty T a b) ?_)
    (csSup_le ⟨_,0,by simp,rfl⟩ hb)⟩
  rintro _ ⟨f,g,hf,hg,rfl⟩
  rw [test_zero]
  exact le_trans (le_csSup ⟨M, hv (inc n g) hg⟩ ⟨f,hf,rfl⟩)
    (le_csSup ⟨M,hb⟩ ⟨inc n g,hg,rfl⟩)

lemma swap (T : CanonicalOperator n) (a b : MultiIndex n) :
    operatorFormValues T 0 a 0 b = operatorFormValues T.adjoint a 0 b 0 := by
  ext r
  constructor
  · rintro ⟨f,g,hf,hg,rfl⟩
    exact ⟨g,f,hg,hf,by rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]⟩
  · rintro ⟨f,g,hf,hg,rfl⟩
    exact ⟨g,f,hg,hf,by rw [ContinuousLinearMap.adjoint_inner_right, norm_inner_symm]⟩

theorem formulas (T : SchwartzOperator n) (a b : MultiIndex n) :
      BddAbove (rangeSeminormValues T.val a b) ∧
      BddAbove (rangeSeminormValues T.val.adjoint a b) ∧
      operatorFormBound T.val a 0 b 0 = sSup (rangeSeminormValues T.val a b) ∧
      operatorFormBound T.val 0 a 0 b = sSup (rangeSeminormValues T.val.adjoint a b) := by
  obtain ⟨ha,he⟩ := left T.val a b (T.property a 0 b 0)
  obtain ⟨hb,hf⟩ := left T.val.adjoint a b (by rw [← swap]; exact T.property 0 a 0 b)
  exact ⟨ha,hb,he,by unfold operatorFormBound; rw [swap]; exact hf⟩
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

lemma uniform (T : CanonicalOperator n) (a b : MultiIndex n)
    (h : ∀ v, BddAbove (vectorFormValues (T v) a b)) :
    BddAbove (operatorFormValues T a 0 b 0) := by
  let D := {f : Schwartz n // ‖inc n f‖ ≤ 1}
  let L : D → CanonicalHilbert n →L[ℂ] ℂ := fun f =>
    (innerSL ℂ (inc n (testAction a b f.val))).comp T
  obtain ⟨M,hM⟩ := banach_steinhaus (g := L) (by
    intro v
    obtain ⟨C,hC⟩ := h v
    exact ⟨C, fun f => hC ⟨f.val,f.property,rfl⟩⟩)
  refine ⟨M, ?_⟩
  rintro _ ⟨f,g,hf,hg,rfl⟩
  rw [test_zero]
  let u : D := ⟨f,hf⟩
  exact ((L u).le_opNorm (inc n g)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hg).trans (hM u))

def Edges (T : CanonicalOperator n) : Prop :=
  (∀ a b, BddAbove (operatorFormValues T a 0 b 0)) ∧
  (∀ a b, BddAbove (operatorFormValues T 0 a 0 b))

lemma edge_iff (T : CanonicalOperator n)
    (char : ∀ v : CanonicalHilbert n, IsSchwartzVector v ↔
      ∀ a b : MultiIndex n, BddAbove (vectorFormValues v a b)) :
    Edges T ↔ (∀ v, IsSchwartzVector (T v)) ∧ (∀ v, IsSchwartzVector (T.adjoint v)) := by
  constructor
  · rintro ⟨hl,hr⟩
    refine ⟨fun v => (char _).2 (fun a b => vector_bound T a b (hl a b) v), ?_⟩
    intro v
    exact (char _).2 fun a b => vector_bound _ a b (by rw [← swap]; exact hr a b) v
  · rintro ⟨hl,hr⟩
    refine ⟨fun a b => uniform _ a b (fun v => (char _).1 (hl v) a b), ?_⟩
    intro a b
    rw [swap]
    exact uniform _ a b fun v => (char _).1 (hr v) a b

end RangeBounds
end

noncomputable section
open MeasureTheory Filter Topology
open QAlgorithms.Papers.Independent.Next46.P16
open SchwartzFrechet
namespace RangeBounds
variable {n : ℕ}

abbrev Side (n : ℕ) := {i : Idx n // (i.2.1 = 0 ∧ i.2.2.2 = 0) ∨ (i.1 = 0 ∧ i.2.2.1 = 0)}
abbrev ProductSpace (n : ℕ) := CanonicalOperator n × (Side n → Table n)
def record (n : ℕ) : SchwartzOperator n →ₗ[ℂ] ProductSpace n :=
  (schwartzSubmodule n).subtype.prod (LinearMap.pi fun i : Side n => table i.val)

def Mixed (n : ℕ) : Prop := ∀ T : CanonicalOperator n, Edges T → IsSchwartzOperator T

theorem side_closed (mix : Mixed n) : IsClosed (Set.range (record n)) := by
  have he : Set.range (record n) =
      ⋂ (i : Side n) (p : Pair n), {z : ProductSpace n | z.2 i p = valAt z.1 i.val p} := by
    ext z
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, rfl⟩ i p
      rfl
    intro hz
    have hside (i : Side n) : BddAbove
        (operatorFormValues z.1 i.val.1 i.val.2.1 i.val.2.2.1 i.val.2.2.2) := by
      refine ⟨‖z.2 i‖, ?_⟩
      rintro _ ⟨f,g,hf,hg,rfl⟩
      have h := (z.2 i).norm_coe_le_norm ⟨f,g,hf,hg⟩
      rw [hz] at h
      exact h
    have hS := mix z.1 ⟨fun a b => hside ⟨(a,0,b,0), .inl ⟨rfl,rfl⟩⟩,
      fun a b => hside ⟨(0,a,0,b), .inr ⟨rfl,rfl⟩⟩⟩
    refine ⟨⟨z.1,hS⟩, Prod.ext rfl ?_⟩
    funext i
    exact BoundedContinuousFunction.ext (fun p => (hz i p).symm)
  rw [he]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro p
  apply isClosed_eq
  · exact (continuous_eval_const p).comp ((continuous_apply i).comp continuous_snd)
  · unfold valAt
    fun_prop

theorem side_inducing (n : ℕ) :
    letI : TopologicalSpace (SchwartzOperator n) := oneSidedTopology n
    IsInducing (record n) := by
  let : TopologicalSpace (SchwartzOperator n) := oneSidedTopology n
  have basic (S : SchwartzOperator n) (i : Side n) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ T in 𝓝 S, dist (table i.val T) (table i.val S) < ε := by
    have ho : IsOpen {T : SchwartzOperator n | dist (table i.val T) (table i.val S) < ε} := by
      apply TopologicalSpace.GenerateOpen.basic
      refine ⟨S,i.val.1,i.val.2.1,i.val.2.2.1,i.val.2.2.2,ε,hε,i.property,?_⟩
      ext T
      simp only [Set.mem_ofPred_eq, dist_table, bound]
    exact ho.mem_nhds (show dist (table i.val S) (table i.val S) < ε by simpa)
  constructor
  apply le_antisymm
  · apply continuous_iff_le_induced.mp
    apply Continuous.prodMk
    · refine continuous_iff_continuousAt.mpr fun S => Metric.tendsto_nhds.mpr ?_
      intro ε hε
      filter_upwards [basic S ⟨0, .inl ⟨rfl,rfl⟩⟩ ε hε] with T h
      change dist T.val S.val < ε
      rw [dist_eq_norm]
      rw [dist_eq_norm, ← map_sub] at h
      exact lt_of_le_of_lt (op_le (T-S)) h
    · apply continuous_pi
      intro i
      exact continuous_iff_continuousAt.mpr fun S => Metric.tendsto_nhds.mpr (basic S i)
  · apply le_generateFrom
    rintro _ ⟨S,a,ar,b,br,ε,hε,hs,rfl⟩
    let i : Side n := ⟨(a,ar,b,br),hs⟩
    apply isOpen_induced_iff.mpr
    refine ⟨{z : ProductSpace n | dist (z.2 i) (table i.val S) < ε},
      isOpen_lt (by fun_prop) continuous_const, ?_⟩
    ext T
    change dist (table i.val T) (table i.val S) < ε ↔ _
    rw [dist_table]
    rfl

end RangeBounds
end

noncomputable section
open MeasureTheory Filter Topology
open QAlgorithms.Papers.Independent.Next46.P16
open SchwartzFrechet
namespace RangeBounds
variable {n : ℕ}

private lemma baire {Z : Type*} [TopologicalSpace Z]
    [TopologicalSpace.IsCompletelyMetrizableSpace Z] : BaireSpace Z := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Z
  infer_instance

lemma side_eq (mix : Mixed n) : schwartzOperatorTopology n = oneSidedTopology n := by
  apply le_antisymm
  · apply le_generateFrom
    rintro _ ⟨S,a,ar,b,br,ε,hε,_,rfl⟩
    exact TopologicalSpace.GenerateOpen.basic _ ⟨S,a,ar,b,br,ε,hε,rfl⟩
  let : TopologicalSpace (SchwartzOperator n) := oneSidedTopology n
  have hi : IsInducing (record n) := side_inducing n
  have hc : IsClosedEmbedding (record n) :=
    ⟨⟨hi, fun S T h => Subtype.ext (congrArg Prod.fst h)⟩, side_closed mix⟩
  let : IsTopologicalAddGroup (SchwartzOperator n) := group_of_embedding _ hi
  let : ContinuousSMul ℂ (SchwartzOperator n) :=
    hi.continuousSMul (continuous_id : Continuous (id : ℂ → ℂ))
      (fun {c S} => map_smul (record n) c S)
  let := hc.IsCompletelyMetrizableSpace
  let : BaireSpace (SchwartzOperator n) := baire
  have hval : Continuous (fun S : SchwartzOperator n => S.val) :=
    continuous_fst.comp hi.continuous
  have hcon (i : Idx n) : Continuous (fun S => ‖table i S‖) := by
    apply Seminorm.continuous_of_lowerSemicontinuous
      ((normSeminorm ℂ (Table n)).comp (table i))
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro M
    change IsClosed {S : SchwartzOperator n | ‖table i S‖ ≤ M}
    by_cases hM : 0 ≤ M
    · have eq : {S : SchwartzOperator n | ‖table i S‖ ≤ M} =
          ⋂ p : Pair n, {S : SchwartzOperator n | ‖valAt S.val i p‖ ≤ M} := by
        ext S
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        exact BoundedContinuousFunction.norm_le hM
      rw [eq]
      refine isClosed_iInter fun p => isClosed_le ?_ continuous_const
      have hh : Continuous (fun A : CanonicalOperator n => ‖valAt A i p‖) := by
        unfold valAt
        fun_prop
      exact hh.comp hval
    · have eq : {S : SchwartzOperator n | ‖table i S‖ ≤ M} = ∅ :=
        Set.eq_empty_of_forall_notMem (fun S h => hM (le_trans (norm_nonneg _) h))
      rw [eq]
      exact isClosed_empty
  apply le_generateFrom
  rintro _ ⟨S,a,ar,b,br,ε,hε,rfl⟩
  let i : Idx n := (a,ar,b,br)
  have hh : Continuous (fun T : SchwartzOperator n => operatorFormBound (T.val - S.val) a ar b br) := by
    have hh := (hcon i).comp (continuous_id.sub (continuous_const (y := S)))
    change Continuous (fun T : SchwartzOperator n => bound (T-S).val i)
    simp_rw [bound_eq]
    exact hh
  exact isOpen_lt hh continuous_const

/-- Reduction to the vector criterion of Lemma 2.1 and the mixed form bound. -/
theorem range_reduction
    (char : ∀ v : CanonicalHilbert n, IsSchwartzVector v ↔
      ∀ a b : MultiIndex n, BddAbove (vectorFormValues v a b))
    (mix : Mixed n) :
    (∀ T : CanonicalOperator n, IsSchwartzOperator T ↔
      (∀ v : CanonicalHilbert n, IsSchwartzVector (T v)) ∧
      (∀ v : CanonicalHilbert n, IsSchwartzVector (T.adjoint v))) ∧
    schwartzOperatorTopology n = oneSidedTopology n ∧
    (∀ (T : SchwartzOperator n) (a b : MultiIndex n),
      BddAbove (rangeSeminormValues T.val a b) ∧
      BddAbove (rangeSeminormValues T.val.adjoint a b) ∧
      operatorFormBound T.val a 0 b 0 = sSup (rangeSeminormValues T.val a b) ∧
      operatorFormBound T.val 0 a 0 b = sSup (rangeSeminormValues T.val.adjoint a b)) := by 
  refine ⟨fun T => ?_, side_eq mix, formulas⟩
  rw [← edge_iff T char]
  exact ⟨fun h => ⟨fun a b => h a 0 b 0, fun a b => h 0 a 0 b⟩, mix T⟩

end RangeBounds
end

open ContinuousLinearMap
noncomputable section
namespace OperatorDecay

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H
def step (T : Op H) : Op H := 1 - T.adjoint * T
def part (T : Op H) (k : ℕ) : Op H := T * step T ^ k

lemma factor (T : Op H) (i j k : ℕ) :
    part T (i + j + k) - part T (i + j + k + 1) =
    part T i * (part T j).adjoint * part T k := by
  have hs : star (step T) = step T := by
    unfold step
    rw [← star_eq_adjoint, star_sub, star_one, star_mul, star_star]
  have hs' : ∀ A B : Op H, A - A * B = A * (1-B) := by
    intro A B
    rw [mul_sub, mul_one]
  unfold part
  rw [← star_eq_adjoint, star_mul, star_pow, hs, star_eq_adjoint, pow_succ,
    ← mul_assoc, hs', show 1 - step T = T.adjoint * T by simp [step], pow_add, pow_add]
  have hcomm : step T ^ k * (T.adjoint * T) = T.adjoint * T * step T ^ k := by
    have ha : Commute (step T) (T.adjoint * T) :=
      (Commute.one_left _).sub_left (Commute.refl _)
    exact (ha.pow_left k).eq
  simp only [mul_assoc]
  rw [hcomm, mul_assoc]

omit [CompleteSpace H] in
lemma small (T : Op H) (ht : ‖T‖ ≤ 1) (v : H) : ‖T v‖ ≤ ‖v‖ :=
  (T.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) ht)

lemma energy (T : Op H) (ht : ‖T‖ ≤ 1) (v : H) :
    ‖step T v‖^2 + ‖T v‖^2 ≤ ‖v‖^2 := by
  have h := small T.adjoint (by simpa using ht) (T v)
  change ‖v - T.adjoint (T v)‖^2 + ‖T v‖^2 ≤ ‖v‖^2
  rw [norm_sub_sq (𝕜 := ℂ), adjoint_inner_right, inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (T.adjoint (T v))]

lemma contract (T : Op H) (ht : ‖T‖ ≤ 1) (v : H) :
    ‖step T v‖ ≤ ‖v‖ := by
  nlinarith [energy T ht v, sq_nonneg ‖T v‖, norm_nonneg v]

lemma slide (T : Op H) (v : H) : T (step T v) = step T.adjoint (T v) := by
  simp [step, mul_apply_eq_comp]

lemma sumsq (T : Op H) (ht : ‖T‖ ≤ 1) (v : H) (k : ℕ) :
    ‖(step T ^ k) v‖^2 + (k:ℝ) * ‖part T k v‖^2 ≤ ‖v‖^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let w := (step T ^ k) v
    have hd : ‖T (step T w)‖ ≤ ‖T w‖ := by
      rw [slide]
      exact contract T.adjoint (by simpa using ht) _
    unfold part at *
    rw [pow_succ' (step T) k, Nat.cast_succ]
    change ‖step T w‖^2 + (k+1:ℝ) * ‖T (step T w)‖^2 ≤ ‖v‖^2
    change ‖w‖^2 + (k:ℝ) * ‖T w‖^2 ≤ ‖v‖^2 at ih
    have hd2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    nlinarith [energy T ht w, mul_le_mul_of_nonneg_left hd2 (Nat.cast_nonneg (α:=ℝ) k)]

lemma op_decay (T : Op H) (ht : ‖T‖ ≤ 1) (k : ℕ) (hk : 0 < k) :
    ‖part T k‖ ≤ (Real.sqrt (k:ℝ))⁻¹ := by
  apply opNorm_le_bound _ (by positivity)
  intro v
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have hh : (‖part T k v‖ * Real.sqrt (k:ℝ))^2 ≤ ‖v‖^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sumsq T ht v k, sq_nonneg ‖(step T ^ k) v‖]
  nlinarith [norm_nonneg v]

lemma iter_contract (T : Op H) (ht : ‖T‖ ≤ 1) (v : H) (k : ℕ) :
    ‖(step T ^ k) v‖ ≤ ‖v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    exact (contract T ht _).trans ih

lemma flip (T : Op H) (k : ℕ) : (part T k).adjoint = part T.adjoint k := by
  have hs : star (step T) = step T := by
    unfold step
    rw [← star_eq_adjoint, star_sub, star_one, star_mul, star_star]
  unfold part
  rw [← star_eq_adjoint, star_mul, star_pow, hs, star_eq_adjoint]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, pow_succ' (step T.adjoint)]
    have he : step T * T.adjoint = T.adjoint * step T.adjoint := by
      simp [step, sub_mul, mul_sub, mul_assoc]
    rw [he, mul_assoc]

omit [CompleteSpace H] in
lemma selftest (u v w : H) (h : inner ℂ v v = inner ℂ w u) :
    ‖v‖^2 ≤ ‖w‖ * ‖u‖ := by
  have h0 := norm_inner_le_norm (𝕜:=ℂ) w u
  rwa [← h, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at h0

omit [CompleteSpace H] in
lemma interpolation {S : Type*} (J : S → H) (A B : S → S)
    (h : ∀ x y, inner ℂ (J (A x)) (J y) = inner ℂ (J x) (J (B y))) (u : S) :
    ‖J (B u)‖ ^ 4 ≤ ‖J (A (B (A (B u))))‖ * ‖J u‖ ^ 3 := by
  have h1 := selftest _ _ _ (h (B u) u).symm
  have h2 : inner ℂ (J (A (B u))) (J (A (B u))) =
      inner ℂ (J (A (B (A (B u))))) (J u) := by
    rw [h (B (A (B u))) u, ← inner_conj_symm (𝕜 := ℂ) (J (B (A (B u)))) (J (B u)),
      ← h (B u) (A (B u)), inner_conj_symm]
  have h3 := selftest _ _ _ h2
  calc
    _ = (‖J (B u)‖ ^ 2)^2 := by ring
    _ ≤ (‖J (A (B u))‖ * ‖J u‖)^2 := pow_le_pow_left₀ (by positivity) h1 _
    _ = ‖J (A (B u))‖^2 * ‖J u‖^2 := by ring
    _ ≤ (‖J (A (B (A (B u))))‖ * ‖J u‖) * ‖J u‖^2 :=
      mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖J u‖)
    _ = _ := by ring

end OperatorDecay
end

open ContinuousLinearMap
noncomputable section
namespace OperatorDecay
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {S : Type*}

structure Control (T : Op H) (J : S → H) (A : S → S) where
  B : S → S
  adj : ∀ x y, inner ℂ (J (A x)) (J y) = inner ℂ (J x) (J (B y))
  C : ℝ
  pos : 0 ≤ C
  lift : ∀ w, ∃ u, J u = T w ∧ ‖J (A (B (A (B u))))‖ ≤ C * ‖w‖

lemma rp (k : ℕ) (hk : 0 < k) :
    (Real.sqrt (k:ℝ))⁻¹ = (k:ℝ) ^ (-(1/2):ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity)]

lemma op_decay_max (T : Op H) (ht : ‖T‖ ≤ 1) (k : ℕ) :
    ‖part T k‖ ≤ (Real.sqrt (max 1 k:ℕ))⁻¹ := by
  by_cases h : 1 ≤ k
  · rw [max_eq_right h]; exact op_decay T ht k h
  · have hk : k = 0 := by omega
    simpa [hk,part] using ht

lemma outer {T : Op H} (ht : ‖T‖ ≤ 1) {J : S → H} {A : S → S}
    (c : Control T J A) (f : S) (hf : ‖J f‖ ≤ 1) (k : ℕ) :
    ‖(part T k).adjoint (J (A f))‖ ≤ (c.C + 1) * ((max 1 k : ℕ):ℝ) ^ (-(3/8):ℝ) := by
  let y := (part T k).adjoint (J (A f))
  have hp := c.pos
  let M := (c.C + 1) * ((max 1 k : ℕ):ℝ) ^ (-(3/8):ℝ)
  have hinner (v : H) (hv : ‖v‖ ≤ 1) : ‖inner ℂ y v‖ ≤ M := by
    obtain ⟨u,hu,hb⟩ := c.lift ((step T ^ k) v)
    have hv1 := (iter_contract T ht v k).trans hv
    have hu1 : ‖J u‖ ≤ ((max 1 k : ℕ):ℝ) ^ (-(1/2):ℝ) := by
      rw [hu, ← rp (max 1 k) (by omega)]
      exact ((part T k).le_opNorm v).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (op_decay_max T ht k))
    have hh : ‖J (c.B u)‖ ^ 4 ≤ M ^ 4 := by
      refine (interpolation J A c.B c.adj u).trans ?_
      have hC : c.C ≤ (c.C + 1)^4 := by
        exact (le_add_of_nonneg_right zero_le_one).trans
          (le_self_pow₀ (by linarith) (by decide : (4:ℕ) ≠ 0))
      unfold M
      rw [mul_pow]
      refine mul_le_mul ((hb.trans (mul_le_of_le_one_right hp hv1)).trans hC) ?_
        (by positivity) (by positivity)
      refine (pow_le_pow_left₀ (by positivity) hu1 3).trans ?_
      rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity)]
      norm_num
    have h2 : ‖J (c.B u)‖ ≤ M := le_of_pow_le_pow_left₀ (by decide) (by unfold M; positivity) hh
    change ‖inner ℂ ((part T k).adjoint (J (A f))) v‖ ≤ M
    rw [adjoint_inner_left, show part T k v = J u from hu.symm, c.adj]
    exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hf).trans h2)
  change ‖y‖ ≤ M
  by_cases hy : y = 0
  · rw [hy, norm_zero]; unfold M; positivity
  have hn := norm_pos_iff.mpr hy
  have h := hinner ((‖y‖ : ℂ)⁻¹ • y) (by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn.le, inv_mul_cancel₀ hn.ne'])
  rw [inner_smul_right, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hn.le,
    inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg hn.le,
    sq, inv_mul_cancel_left₀ hn.ne'] at h
  exact h
end OperatorDecay
end

open ContinuousLinearMap
noncomputable section
namespace OperatorDecay
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {S : Type*} {J : S → H} {A B : S → S} {T : Op H}
variable (ht : ‖T‖ ≤ 1) (c : Control T J A) (d : Control T.adjoint J B)
variable (f g : S) (hf : ‖J f‖ ≤ 1) (hg : ‖J g‖ ≤ 1)
include ht hf hg

theorem delta (k j : ℕ) (hj : k ≤ j) :
    ‖inner ℂ (J (A f)) ((part T (k+j+k) - part T (k+j+k+1)) (J (B g)))‖ ≤
    (c.C+1) * (d.C+1) * ((max 1 k : ℕ):ℝ) ^ (-(5/4):ℝ) := by
  have hpos : 0 < (max 1 k : ℕ) := by omega
  have hc := c.pos
  have hd := d.pos
  have hl := outer ht c f hf k
  have hr := outer (T:=T.adjoint) (by simpa using ht) d g hg k
  rw [← flip, adjoint_adjoint] at hr
  have hm : ‖(part T j).adjoint‖ ≤ ((max 1 k : ℕ):ℝ) ^ (-(1/2):ℝ) := by
    rw [adjoint.norm_map]
    refine (op_decay_max T ht j).trans ?_
    rw [rp (max 1 j) (by omega)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast max_le_max_left 1 hj) (by norm_num)
  rw [factor]
  change ‖inner ℂ (J (A f)) (part T k ((part T j).adjoint (part T k (J (B g)))))‖ ≤ _
  rw [← adjoint_inner_left]
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_mul hl (((part T j).adjoint.le_opNorm _).trans
    (mul_le_mul hm hr (norm_nonneg _) (by positivity))) (norm_nonneg _) (by positivity)).trans ?_
  have eq : ((max 1 k : ℕ):ℝ) ^ (-(5/4):ℝ) =
      ((max 1 k : ℕ):ℝ) ^ (-(3/8):ℝ) * ((max 1 k : ℕ):ℝ) ^ (-(1/2):ℝ) * ((max 1 k : ℕ):ℝ) ^ (-(3/8):ℝ) := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
    norm_num
  rw [eq]
  exact le_of_eq (by ring)

end OperatorDecay
end

open ContinuousLinearMap Filter Topology
noncomputable section
namespace OperatorDecay
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {S : Type*} {J : S → H} {A B : S → S} {T : Op H}

def rate (k : ℕ) := ((max 1 k : ℕ) : ℝ) ^ (-(5/4):ℝ)
lemma rate_sum : Summable rate := by
  have hs : Summable (fun n : ℕ => (n:ℝ) ^ (-(5/4):ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine (summable_congr_atTop ?_).mp hs
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [rate, max_eq_right hn]

lemma tends (ht : ‖T‖ ≤ 1) : Tendsto (part T) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact op_decay T ht k hk

theorem mixed (ht : ‖T‖ ≤ 1) (c : Control T J A) (d : Control T.adjoint J B)
    (f g : S) (hf : ‖J f‖ ≤ 1) (hg : ‖J g‖ ≤ 1) :
    ‖inner ℂ (J (A f)) (T (J (B g)))‖ ≤
      3 * ((c.C+1) * (d.C+1)) * ∑' k : ℕ, rate k := by
  let z := fun k => inner ℂ (J (A f)) (part T k (J (B g)))
  let M := (c.C+1) * (d.C+1)
  have hstep (k r : ℕ) : ‖z (3*k+r) - z (3*k+r+1)‖ ≤ M * rate k := by
    have hh := delta ht c d f g hf hg k (k+r) (by omega)
    rw [show k+(k+r)+k = 3*k+r by omega, sub_apply, inner_sub_right] at hh
    exact hh
  have h (k : ℕ) : ‖z 0 - z (3*k)‖ ≤ 3 * M * ∑ i ∈ Finset.range k, rate i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, show 3*(k+1) = 3*k+2+1 by omega]
      have h1 := dist_triangle (z 0) (z (3*k)) (z (3*k+1))
      have h2 := dist_triangle (z 0) (z (3*k+1)) (z (3*k+2))
      have h3 := dist_triangle (z 0) (z (3*k+2)) (z (3*k+2+1))
      simp only [dist_eq_norm] at h1 h2 h3
      have ha : ‖z (3*k) - z (3*k+1)‖ ≤ M * rate k := hstep k 0
      have hb : ‖z (3*k+1) - z (3*k+2)‖ ≤ M * rate k := hstep k 1
      have hc := hstep k 2
      linarith only [h1,h2,h3,ih,ha,hb,hc]
  have hk : Tendsto (fun k : ℕ => 3*k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 3*k by omega) tendsto_id
  have hz : Tendsto (fun k : ℕ => z (3*k)) atTop (𝓝 0) := by
    have hcon : Continuous (fun U : Op H => inner ℂ (J (A f)) (U (J (B g)))) := by fun_prop
    simpa [Function.comp_def, z] using (hcon.tendsto 0).comp ((tends ht).comp hk)
  have hd := ((tendsto_const_nhds (x:=z 0)).sub hz).norm
  have hl := le_of_tendsto_of_tendsto' hd (rate_sum.hasSum.tendsto_sum_nat.mul_const (3*M))
    (fun k => (h k).trans (le_of_eq (mul_comm _ _)))
  simpa [z,part,M,mul_comm] using hl

end OperatorDecay
end

noncomputable section
open MeasureTheory Filter
open QAlgorithms.Papers.Independent.Claimed50.P10 (Configuration)
open QAlgorithms.Papers.Independent.Next46.P16
open scoped LineDeriv ComplexConjugate
namespace PolyAdj
variable {n : ℕ}
abbrev J (n : ℕ) : Schwartz n →L[ℂ] CanonicalHilbert n := SchwartzMap.toLpCLM ℂ ℂ 2 volume

lemma pos_symm (i : Fin n) (f g : Schwartz n) :
    inner ℂ (J n (position i f)) (J n g) = inner ℂ (J n f) (J n (position i g)) := by
  by_cases h : Function.HasTemperateGrowth (fun y : Configuration n => (y i : ℂ))
  · simp only [J, SchwartzMap.toLpCLM_apply, SchwartzMap.inner_toL2_toL2_eq]
    apply integral_congr_ae
    filter_upwards with x
    simp [position, SchwartzMap.smulLeftCLM_apply_apply h]; ring
  · simp [position, SchwartzMap.smulLeftCLM, h]

lemma mom_symm (i : Fin n) (f g : Schwartz n) :
    inner ℂ (J n (momentum i f)) (J n g) = inner ℂ (J n f) (J n (momentum i g)) := by
  let v : Configuration n := Pi.single i 1
  have hm (u : Schwartz n) : momentum i u = (-Complex.I) • (∂_{v} u) := by rfl
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).comp
    Complex.conjCLE.toContinuousLinearMap
  have hh := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left (μ := volume) f g L v
  have he (z w : ℂ) : L z w = inner ℂ z w := by
    change conj z * w = _
    rw [RCLike.inner_apply, mul_comm]
  simp only [he] at hh
  rw [hm, hm, map_smul, map_smul, inner_smul_left, inner_smul_right]
  simp only [J, SchwartzMap.toLpCLM_apply, SchwartzMap.inner_toL2_toL2_eq, hh]
  simp

def Good (A : Schwartz n → Schwartz n) : Prop :=
  ∃ L R : Schwartz n →L[ℂ] Schwartz n, (∀ f, L f = A f) ∧
    ∀ f g, inner ℂ (J n (A f)) (J n g) = inner ℂ (J n f) (J n (R g))
lemma ident : Good (n:=n) id := ⟨.id ℂ _,.id ℂ _,fun _ => rfl,fun _ _ => rfl⟩
lemma comp {A B : Schwartz n → Schwartz n} (ha : Good A) (hb : Good B) : Good (A ∘ B) := by
  obtain ⟨L,R,e,h⟩ := ha
  obtain ⟨M,N,d,j⟩ := hb
  refine ⟨L.comp M, N.comp R, ?_, ?_⟩
  · intro f; simp [d,e]
  · intro f g; simp only [Function.comp_apply, h, j, ContinuousLinearMap.comp_apply]
lemma iter {A : Schwartz n → Schwartz n} (h : Good A) (k : ℕ) : Good (A^[k]) := by
  induction k with
  | zero => exact ident
  | succ k ih => rw [Function.iterate_succ]; exact comp ih h
lemma multi (A : Fin n → Schwartz n →L[ℂ] Schwartz n) (h : ∀ i, Good (A i)) (a : MultiIndex n) :
    Good (multiAction A a) := by
  unfold multiAction
  induction List.finRange n with
  | nil => exact ident
  | cons i l ih => exact comp (iter (h i) (a i)) ih
lemma test (a b : MultiIndex n) : Good (testAction a b) := by
  exact comp (multi momentum (fun i => ⟨_,momentum i,fun _ => rfl,mom_symm i⟩) b)
    (multi position (fun i => ⟨_,position i,fun _ => rfl,pos_symm i⟩) a)
end PolyAdj
end

noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
open OperatorDecay RangeBounds
open scoped ComplexConjugate
namespace PolyAdj
variable {n : ℕ}

def Lifted (T : CanonicalOperator n) : Prop :=
    ∃ U : CanonicalHilbert n →L[ℂ] Schwartz n,
      ∀ v, schwartzToHilbert (U v) = T v

lemma control {T : CanonicalOperator n} (h : Lifted T) {A : Schwartz n → Schwartz n}
    (ha : Good A) : Nonempty (Control T (J n) A) := by
  obtain ⟨U,hu⟩ := h
  obtain ⟨L,R,e,p⟩ := ha
  let W := (J n).comp (L.comp (R.comp (L.comp (R.comp U))))
  refine ⟨⟨R,p,‖W‖,norm_nonneg _,fun w => ⟨U w,hu w,?_⟩⟩⟩
  have he : W w = J n (A (R (A (R (U w))))) := by
    simp only [W, ContinuousLinearMap.comp_apply, e]
  rw [← he]
  exact W.le_opNorm w

lemma unit_case {T : CanonicalOperator n} (ht : ‖T‖ ≤ 1) (hu : Lifted T)
    (hv : Lifted T.adjoint) : IsSchwartzOperator T := by
  intro a ar b br
  obtain ⟨c⟩ := control hu (test a b)
  obtain ⟨d⟩ := control hv (test ar br)
  refine ⟨3 * ((c.C+1)*(d.C+1)) * ∑' k : ℕ, rate k, ?_⟩
  rintro _ ⟨f,g,hf,hg,rfl⟩
  exact mixed ht c d f g hf hg

lemma scale {T : CanonicalOperator n} (hu : Lifted T) (r : ℂ) : Lifted (r • T) := by
  obtain ⟨U,hU⟩ := hu
  refine ⟨r • U,fun v => ?_⟩
  change J n (r • U v) = r • T v
  rw [map_smul, show J n (U v) = T v from hU v]

lemma all_case {T : CanonicalOperator n} (hu : Lifted T)
    (hv : Lifted T.adjoint) : IsSchwartzOperator T := by
  let r : ℂ := (↑(‖T‖ + 1) : ℂ)⁻¹
  have hr : r ≠ 0 := by unfold r; exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  have hs : ‖r • T‖ ≤ 1 := by
    unfold r
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  have ht : Lifted (r • T).adjoint := by
    rw [map_smulₛₗ]
    exact scale hv _
  have h := (schwartzSubmodule n).smul_mem r⁻¹
    (show r • T ∈ schwartzSubmodule n from unit_case hs (scale hu r) ht)
  rw [inv_smul_smul₀ hr] at h
  exact h

theorem combine (hl : ∀ T : CanonicalOperator n,
    (∀ a b : MultiIndex n, BddAbove (operatorFormValues T a 0 b 0)) → Lifted T) :
    Mixed n := by
  intro T h
  apply all_case (hl T h.1)
  exact hl T.adjoint fun a b => by rw [← RangeBounds.swap]; exact h.2 a b

end PolyAdj
end


noncomputable section
open QAlgorithms.Papers.Independent.Next46.P16
theorem solution (n : ℕ) (hn : 0 < n) :
    (∀ T : CanonicalOperator n, IsSchwartzOperator T ↔
      (∀ v : CanonicalHilbert n, IsSchwartzVector (T v)) ∧
      (∀ v : CanonicalHilbert n, IsSchwartzVector (T.adjoint v))) ∧
    schwartzOperatorTopology n = oneSidedTopology n ∧
    (∀ (T : SchwartzOperator n) (a b : MultiIndex n),
      BddAbove (rangeSeminormValues T.val a b) ∧
      BddAbove (rangeSeminormValues T.val.adjoint a b) ∧
      operatorFormBound T.val a 0 b 0 = sSup (rangeSeminormValues T.val a b) ∧
      operatorFormBound T.val 0 a 0 b = sSup (rangeSeminormValues T.val.adjoint a b)) := by
  have char := (lemma2_1 n hn).1
  refine RangeBounds.range_reduction char (PolyAdj.combine ?_)
  intro T hT
  obtain ⟨U,hu,_⟩ := SchwartzLift.lift T hT char
  exact ⟨⟨U, SchwartzLift.automatic T U hu⟩,hu⟩

end
