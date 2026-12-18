-- Prove2me | solution 1 for UnstructuredDemand.proxy_distance_from_lm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:57:23.466347+00:00
-- url     : https://prove2.me/submissions/614a61cf-8a20-4ce9-b442-65d258a69c61

import Definitions.hex_b6.hex_a0.Def_UnstructuredDemand_Case2
import Theorems.hex_9c.hex_92.Thm_UnstructuredDemand_matrixSqrt_continuity
import Theorems.hex_3b.hex_f3.Thm_UnstructuredDemand_case2HHat_consistent
import Theorems.hex_31.hex_92.Thm_UnstructuredDemand_case2LeadingScore_bounded
import Theorems.hex_12.hex_f0.Thm_UnstructuredDemand_case2_score_expansion_core

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

-- ===== Solutions/P7/WP1.lean =====


open Filter MeasureTheory Topology
open scoped ENNReal

namespace UnstructuredDemand.P7

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma wp1_mono {P Q : ℕ → Ω → Prop} (hPQ : ∀ n w, P n w → Q n w)
    (hP : WithProbabilityOne μ P) : WithProbabilityOne μ Q := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP (fun n => zero_le)
    (fun n => measure_mono fun w hw => fun h => hw (hPQ n w h))

lemma wp1_and {P Q : ℕ → Ω → Prop} (hP : WithProbabilityOne μ P) (hQ : WithProbabilityOne μ Q) :
    WithProbabilityOne μ (fun n w => P n w ∧ Q n w) := by
  have h := hP.add hQ
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => zero_le)
    (fun n => ?_)
  refine (measure_mono fun w hw => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_setOf_eq, not_and_or] at hw
  exact hw

lemma wp1_ae {R : Ω → Prop} (hR : ∀ᵐ w ∂μ, R w) : WithProbabilityOne μ (fun _ w => R w) := by
  have h0 : μ {w | ¬ R w} = 0 := ae_iff.1 hR
  unfold WithProbabilityOne
  simp only [h0]
  exact tendsto_const_nhds

lemma wp1_eventually {P Q : ℕ → Ω → Prop} (hPQ : ∀ᶠ n in atTop, ∀ w, P n w → Q n w)
    (hP : WithProbabilityOne μ P) : WithProbabilityOne μ Q := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hPQ] with n hn
  exact measure_mono fun w hw => fun h => hw (hn w h)

lemma wp1_true : WithProbabilityOne μ (fun (_ : ℕ) (_ : Ω) => True) := by
  unfold WithProbabilityOne; simp

/-- Convergence in probability gives closeness with probability tending to one. -/
lemma wp1_of_tim {E : Type*} [NormedAddCommGroup E] (f : ℕ → Ω → E) (g : Ω → E)
    (h : TendstoInMeasure μ f atTop g) (ε : ℝ) (hε : 0 < ε) :
    WithProbabilityOne μ (fun n w => ‖f n w - g w‖ < ε) := by
  have := tendstoInMeasure_iff_dist.1 h (ε / 2) (by positivity)
  have h2 : ∀ n, μ {w | ¬ ‖f n w - g w‖ < ε} ≤ μ {w | ε / 2 ≤ dist (f n w) (g w)} := by
    intro n
    refine measure_mono fun w hw => ?_
    simp only [Set.mem_setOf_eq, not_lt] at hw ⊢
    rw [dist_eq_norm]; linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun n => zero_le) h2

lemma tim_of_wp1 {E : Type*} [NormedAddCommGroup E] (f : ℕ → Ω → E) (g : Ω → E)
    (h : ∀ ε > 0, WithProbabilityOne μ (fun n w => ‖f n w - g w‖ < ε)) :
    TendstoInMeasure μ f atTop g := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have := h ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun n => zero_le)
    (fun n => measure_mono fun w hw => ?_)
  simp only [Set.mem_setOf_eq, not_lt] at hw ⊢
  rwa [dist_eq_norm] at hw

lemma stochLittleO_one_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ℕ → Ω → E) :
    StochLittleO μ X (fun _ => 1) ↔ ∀ ε > 0, WithProbabilityOne μ (fun n w => ‖X n w‖ < ε) := by
  unfold StochLittleO
  simp only [inv_one, one_smul]
  constructor
  · intro h ε hε
    simpa using wp1_of_tim X (fun _ => 0) h ε hε
  · intro h
    exact tim_of_wp1 X (fun _ => 0) (fun ε hε => by simpa using h ε hε)

lemma wp1_forall {ι : Type*} [Fintype ι] (P : ι → ℕ → Ω → Prop)
    (h : ∀ a, WithProbabilityOne μ (P a)) : WithProbabilityOne μ (fun n w => ∀ a, P a n w) := by
  have hs : Tendsto (fun n => ∑ a, μ {w | ¬ P a n w}) atTop (𝓝 (∑ _a : ι, (0 : ℝ≥0∞))) :=
    tendsto_finset_sum _ fun a _ => h a
  rw [Finset.sum_const_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun n => zero_le)
    (fun n => ?_)
  have : {w | ¬ ∀ a, P a n w} = ⋃ a, {w | ¬ P a n w} := by
    ext w; simp
  rw [this]
  exact measure_iUnion_fintype_le μ _

end UnstructuredDemand.P7

-- ===== Solutions/P7R/R1.lean =====


open Filter Topology Set MeasureTheory Finset

namespace UnstructuredDemand.P7

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Convergence in probability to a constant, via neighbourhoods -/

/-- `Y n → x0` in probability: every neighbourhood of `x0` is entered with probability
tending to one. -/
def ConvP (μ : Measure Ω) {X : Type*} [TopologicalSpace X] (Y : ℕ → Ω → X) (x0 : X) : Prop :=
  ∀ U ∈ 𝓝 x0, WithProbabilityOne μ (fun n w => Y n w ∈ U)

lemma ConvP.eventually {X : Type*} [TopologicalSpace X] {Y : ℕ → Ω → X} {x0 : X}
    (h : ConvP μ Y x0) {P : X → Prop} (hP : ∀ᶠ x in 𝓝 x0, P x) :
    WithProbabilityOne μ (fun n w => P (Y n w)) := h _ hP

lemma ConvP.comp {X Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y']
    {Y : ℕ → Ω → X} {x0 : X} (h : ConvP μ Y x0) (f : X → Y') (hf : ContinuousAt f x0) :
    ConvP μ (fun n w => f (Y n w)) (f x0) := fun U hU => h _ (hf.preimage_mem_nhds hU)

lemma ConvP.compWithin {X Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y']
    {Y : ℕ → Ω → X} {x0 : X} (h : ConvP μ Y x0) (s : Set X) (hs : ∀ n w, Y n w ∈ s)
    (f : X → Y') (hf : ContinuousWithinAt f s x0) :
    ConvP μ (fun n w => f (Y n w)) (f x0) := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin.1 (hf hU) |> fun ⟨V, hVo, hx0, hsub⟩ =>
    (⟨V, hVo.mem_nhds hx0, hsub⟩ : ∃ V ∈ 𝓝 x0, V ∩ s ⊆ f ⁻¹' U)
  exact wp1_mono (fun n w hw => hVU ⟨hw, hs n w⟩) (h V hV)

lemma ConvP.eventuallyWithin {X : Type*} [TopologicalSpace X] {Y : ℕ → Ω → X} {x0 : X}
    (h : ConvP μ Y x0) (s : Set X) (hs : ∀ n w, Y n w ∈ s) {P : X → Prop}
    (hP : ∀ᶠ x in 𝓝[s] x0, P x) : WithProbabilityOne μ (fun n w => P (Y n w)) := by
  obtain ⟨V, hVo, hx0, hsub⟩ := mem_nhdsWithin.1 hP
  exact wp1_mono (fun n w hw => hsub ⟨hw, hs n w⟩) (h V (hVo.mem_nhds hx0))

lemma ConvP.prod {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    {Y : ℕ → Ω → X} {x0 : X} {Y' : ℕ → Ω → X'} {x0' : X'}
    (h : ConvP μ Y x0) (h' : ConvP μ Y' x0') :
    ConvP μ (fun n w => (Y n w, Y' n w)) (x0, x0') := by
  intro U hU
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 hU
  exact wp1_mono (fun n w hw => hVW ⟨hw.1, hw.2⟩) (wp1_and (h V hV) (h' W hW))

lemma convP_of_norm {E : Type*} [SeminormedAddCommGroup E] {Y : ℕ → Ω → E} {x0 : E}
    (h : ∀ ε > 0, WithProbabilityOne μ (fun n w => ‖Y n w - x0‖ < ε)) : ConvP μ Y x0 := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  exact wp1_mono (fun n w hw => hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hw)) (h ε hε)

lemma ConvP.norm_lt {E : Type*} [SeminormedAddCommGroup E] {Y : ℕ → Ω → E} {x0 : E}
    (h : ConvP μ Y x0) (ε : ℝ) (hε : 0 < ε) :
    WithProbabilityOne μ (fun n w => ‖Y n w - x0‖ < ε) := by
  refine wp1_mono (fun n w hw => ?_) (h _ (Metric.ball_mem_nhds x0 hε))
  rwa [Metric.mem_ball, dist_eq_norm] at hw

lemma convP_mat {m k : ℕ} {Y : ℕ → Ω → Mat m k} {x0 : Mat m k}
    (h : ∀ a b, ∀ ε > 0, WithProbabilityOne μ (fun n w => |Y n w a b - x0 a b| < ε)) :
    ConvP μ Y x0 := by
  intro U hU
  have hU' : U ∈ @nhds (Fin m → Fin k → ℝ) _ x0 := hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU'
  have hall := wp1_forall (μ := μ) (fun ab : Fin m × Fin k => fun n w =>
    |Y n w ab.1 ab.2 - x0 ab.1 ab.2| < ε / 2) (fun ab => h ab.1 ab.2 _ (by positivity))
  refine wp1_mono (fun n w hw => hball ?_) hall
  show @dist (Fin m → Fin k → ℝ) _ (Y n w) x0 < ε
  refine (dist_pi_lt_iff hε).2 fun a => (dist_pi_lt_iff hε).2 fun b => ?_
  rw [Real.dist_eq]
  exact lt_of_lt_of_le (hw (a, b)) (by linarith)

lemma ConvP.entries {m k : ℕ} {Y : ℕ → Ω → Mat m k} {x0 : Mat m k} (h : ConvP μ Y x0)
    (ε : ℝ) (hε : 0 < ε) :
    WithProbabilityOne μ (fun n w => ∀ a b, |Y n w a b - x0 a b| < ε) := by
  refine h.eventually (P := fun x : Mat m k => ∀ a b, |x a b - x0 a b| < ε) ?_
  have : ∀ a b, ∀ᶠ x in 𝓝 x0, |(x : Mat m k) a b - x0 a b| < ε := fun a b => by
    have hc : ContinuousAt (fun x : Mat m k => x a b) x0 :=
      ((continuous_apply b).comp (continuous_apply a)).continuousAt
    have := hc.preimage_mem_nhds (Metric.ball_mem_nhds (x0 a b) hε)
    filter_upwards [this] with x hx
    rwa [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hx
  filter_upwards [eventually_all.2 fun a => eventually_all.2 (this a)] with x hx
  exact hx

/-! ### Deterministic matrix bounds (sup norms) -/

lemma mulVec_norm_le {m k : ℕ} (B : Mat m k) (c : ℝ) (hc : 0 ≤ c) (hB : ∀ a b, |B a b| ≤ c)
    (x : Vec k) : ‖B.mulVec x‖ ≤ (k * c) * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ b, |B a b * x b| ≤ ∑ _b : Fin k, c * ‖x‖ := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hB a b) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x b)
          (abs_nonneg _) hc
    _ = k * c * ‖x‖ := by simp; ring

/-- A bound for every entry of a fixed matrix. -/
lemma exists_entry_bound {m k : ℕ} (B : Mat m k) : ∃ c ≥ 0, ∀ a b, |B a b| ≤ c :=
  ⟨∑ a, ∑ b, |B a b|, by positivity, fun a b =>
    le_trans (Finset.single_le_sum (f := fun b => |B a b|) (fun b _ => abs_nonneg _)
      (Finset.mem_univ b))
      (Finset.single_le_sum (f := fun a => ∑ b, |B a b|)
        (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a))⟩

/-- Entries close to those of a bounded matrix are bounded. -/
lemma entry_bound_of_close {m k : ℕ} (B B0 : Mat m k) (c η : ℝ) (hB0 : ∀ a b, |B0 a b| ≤ c)
    (h : ∀ a b, |B a b - B0 a b| < η) : ∀ a b, |B a b| ≤ c + η := fun a b => by
  have h1 := hB0 a b; have h2 := h a b
  calc |B a b| = |(B a b - B0 a b) + B0 a b| := by ring_nf
    _ ≤ |B a b - B0 a b| + |B0 a b| := abs_add_le _ _
    _ ≤ c + η := by linarith

/-! ### The smallest singular value -/

lemma minSingularValue_spec {m k : ℕ} (A : Mat m k) (x : Vec k) :
    minSingularValue A * ‖x‖ ≤ ‖A.mulVec x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hbdd : BddBelow {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = ‖Matrix.mulVec A x‖} :=
    ⟨0, fun r ⟨_, _, hr⟩ => hr ▸ norm_nonneg _⟩
  have hmem : ‖A.mulVec (‖x‖⁻¹ • x)‖ ∈ {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = ‖Matrix.mulVec A x‖} :=
    ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne'], rfl⟩
  have := csInf_le hbdd hmem
  rw [Matrix.mulVec_smul, norm_smul, norm_inv, norm_norm] at this
  unfold minSingularValue
  calc sInf {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = ‖Matrix.mulVec A x‖} * ‖x‖
      ≤ ‖x‖⁻¹ * ‖A.mulVec x‖ * ‖x‖ := mul_le_mul_of_nonneg_right this hxn.le
    _ = ‖A.mulVec x‖ := by field_simp

lemma minSingularValue_pos {m k : ℕ} (A : Mat m k) (hk : 0 < k) (hA : FullColumnRank A) :
    0 < minSingularValue A := by
  have hcomp : IsCompact (Metric.sphere (0 : Vec k) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : Vec k) 1).Nonempty :=
    ⟨Pi.single ⟨0, hk⟩ 1, by rw [mem_sphere_zero_iff_norm, Pi.norm_single, norm_one]⟩
  have hcont : Continuous (fun x : Vec k => ‖A.mulVec x‖) :=
    (continuous_const.matrix_mulVec continuous_id).norm
  obtain ⟨x0, hx0, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  rw [mem_sphere_zero_iff_norm] at hx0
  have hx0ne : x0 ≠ 0 := fun h => by rw [h, norm_zero] at hx0; exact zero_ne_one hx0
  have hpos : 0 < ‖A.mulVec x0‖ := by
    refine norm_pos_iff.2 fun h => hx0ne (hA ?_)
    rw [h, Matrix.mulVec_zero]
  refine lt_of_lt_of_le hpos ?_
  unfold minSingularValue
  refine le_csInf ⟨_, x0, hx0, rfl⟩ fun r ⟨x, hx, hr⟩ => ?_
  rw [hr]
  exact hmin (by rw [mem_sphere_zero_iff_norm]; exact hx)

end UnstructuredDemand.P7

-- ===== Solutions/P7R/R2.lean =====


open Filter Topology Set MeasureTheory Finset

namespace UnstructuredDemand.P7

variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}

lemma outer_transpose {m : ℕ} (p : Vec m) : (outer p p).transpose = outer p p := by
  ext a b; simp [outer, mul_comm]

lemma HHat_isSymm (E : Case2Experiment Ω dγ J dθ de dObs) (n : ℕ) (w : Ω) :
    (case2HHat E n w).IsSymm := by
  unfold Matrix.IsSymm case2HHat matrixMean
  rw [Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hV : (choiceCovariance E i (E.γHat n w) w).transpose = choiceCovariance E i (E.γHat n w) w := by
    unfold choiceCovariance
    rw [Matrix.transpose_sub, Matrix.diagonal_transpose, outer_transpose]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hV]
  simp only [Matrix.mul_assoc]

lemma quad_GHG {p d : ℕ} (G : Mat p d) (H : Mat d d) (x : Vec p) :
    dotProduct x ((G * H * G.transpose).mulVec x) = quadForm H (G.transpose.mulVec x) := by
  unfold quadForm
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

lemma isUnit_GHG {p d : ℕ} (G : Mat p d) (H : Mat d d) (hH : IsPositiveDefinite H)
    (hG : FullRowRank G) : IsUnit (G * H * G.transpose).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  rw [← sub_eq_zero]
  set z := x - y
  have hz : (G * H * G.transpose).mulVec z = 0 := by
    simp only [z, Matrix.mulVec_sub, hxy, sub_self]
  by_contra hne
  have hGz : G.transpose.mulVec z ≠ 0 := fun h => hne (hG (by rw [h, Matrix.mulVec_zero]))
  have := hH.2 _ hGz
  rw [← quad_GHG, hz, dotProduct_zero] at this
  exact lt_irrefl _ this

/-- `M S Gθ' = 0` for the projection `M = I - S Gθ'(GθHGθ')⁻¹GθS`. -/
lemma proj_kills {p d : ℕ} (G : Mat p d) (H S : Mat d d) (hS : S * S = H)
    (hK : IsUnit (G * H * G.transpose).det) :
    (1 - S * G.transpose * (G * H * G.transpose)⁻¹ * G * S) * S * G.transpose = 0 := by
  have hinv := Matrix.nonsing_inv_mul _ hK
  have : S * G.transpose * (G * H * G.transpose)⁻¹ * G * S * S * G.transpose =
      S * G.transpose * ((G * H * G.transpose)⁻¹ * (G * H * G.transpose)) := by
    rw [← hS]; simp only [Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, this, hinv, Matrix.mul_one, sub_self]

/-! ### Partial derivatives of the composite map -/

lemma jac_entry_eq {k q : ℕ} (g : Vec k → Vec q) (x : Vec k) (i : Fin q) (v : Vec k)
    (hg : DifferentiableAt ℝ g x) :
    (jacobian g x).mulVec v i = fderiv ℝ g x v i := by
  have hv : v = ∑ b, v b • (Pi.single b 1 : Vec k) := by
    ext c; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  simp [map_sum, Finset.sum_apply, jacobian, Matrix.mulVec, dotProduct, mul_comm]

lemma fderiv_left {k l q : ℕ} (f : Vec k × Vec l → Vec q) (p : Vec k × Vec l)
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun th => f (th, p.2)) p.1 = (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ _ _) := by
  have h : HasFDerivAt (fun th => f (th, p.2))
      ((fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ _ _)) p.1 :=
    hf.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
  exact h.fderiv

lemma fderiv_right' {k l q : ℕ} (f : Vec k × Vec l → Vec q) (p : Vec k × Vec l)
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun e => f (p.1, e)) p.2 = (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ _ _) := by
  have h : HasFDerivAt (fun e => f (p.1, e))
      ((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ _ _)) p.2 :=
    hf.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  exact h.fderiv

end UnstructuredDemand.P7

namespace UnstructuredDemand.P7

lemma fderiv_left_c {k l q : ℕ} (g : Vec k → Vec l → Vec q) (θ : Vec k) (e : Vec l)
    (hf : DifferentiableAt ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)) :
    fderiv ℝ (fun th => g th e) θ =
      (fderiv ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)).comp
        (ContinuousLinearMap.inl ℝ _ _) := by
  have h : HasFDerivAt (fun th => g th e) ((fderiv ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)).comp
      (ContinuousLinearMap.inl ℝ _ _)) θ := by
    have h1 : HasFDerivAt (fun th : Vec k => (th, e)) (ContinuousLinearMap.inl ℝ (Vec k) (Vec l)) θ :=
      hasFDerivAt_prodMk_left θ e
    exact hf.hasFDerivAt.comp θ h1
  exact h.fderiv

lemma fderiv_right_c {k l q : ℕ} (g : Vec k → Vec l → Vec q) (θ : Vec k) (e : Vec l)
    (hf : DifferentiableAt ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)) :
    fderiv ℝ (fun e => g θ e) e =
      (fderiv ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)).comp
        (ContinuousLinearMap.inr ℝ _ _) := by
  have h : HasFDerivAt (fun e => g θ e) ((fderiv ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)).comp
      (ContinuousLinearMap.inr ℝ _ _)) e := hf.hasFDerivAt.comp e (hasFDerivAt_prodMk_right θ e)
  exact h.fderiv

lemma diff_left_c {k l q : ℕ} (g : Vec k → Vec l → Vec q) (θ : Vec k) (e : Vec l)
    (hf : DifferentiableAt ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)) :
    DifferentiableAt ℝ (fun th => g th e) θ := by
  have h : HasFDerivAt (fun th => g th e) ((fderiv ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)).comp
      (ContinuousLinearMap.inl ℝ _ _)) θ := by
    have h1 : HasFDerivAt (fun th : Vec k => (th, e)) (ContinuousLinearMap.inl ℝ (Vec k) (Vec l)) θ :=
      hasFDerivAt_prodMk_left θ e
    exact hf.hasFDerivAt.comp θ h1
  exact h.differentiableAt

lemma diff_right_c {k l q : ℕ} (g : Vec k → Vec l → Vec q) (θ : Vec k) (e : Vec l)
    (hf : DifferentiableAt ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)) :
    DifferentiableAt ℝ (fun e => g θ e) e := by
  have h : HasFDerivAt (fun e => g θ e) ((fderiv ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)).comp
      (ContinuousLinearMap.inr ℝ _ _)) e := hf.hasFDerivAt.comp e (hasFDerivAt_prodMk_right θ e)
  exact h.differentiableAt

/-- Entries of the transposed partial Jacobian in `θ`. -/
lemma Gentry {k l q : ℕ} (g : Vec k → Vec l → Vec q) (θ : Vec k) (e : Vec l)
    (hf : DifferentiableAt ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)) (j : Fin k) (i : Fin q) :
    (jacobian (fun th => g th e) θ).transpose j i =
      fderiv ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)
        (ContinuousLinearMap.inl ℝ _ _ (Pi.single j 1)) i := by
  simp only [Matrix.transpose_apply, jacobian]
  rw [fderiv_left_c g θ e hf]
  rfl

/-- The derivative of the composite splits into the two partial Jacobians. -/
lemma L_split {k l q : ℕ} (g : Vec k → Vec l → Vec q) (θ : Vec k) (e : Vec l)
    (hf : DifferentiableAt ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e)) (x : Vec k) (y : Vec l) :
    fderiv ℝ (fun p : Vec k × Vec l => g p.1 p.2) (θ, e) (x, y) =
      (jacobian (fun th => g th e) θ).transpose.transpose.mulVec x +
        (jacobian (fun e => g θ e) e).transpose.transpose.mulVec y := by
  rw [Matrix.transpose_transpose, Matrix.transpose_transpose]
  ext i
  rw [Pi.add_apply, jac_entry_eq _ _ i x (diff_left_c g θ e hf),
    jac_entry_eq _ _ i y (diff_right_c g θ e hf), fderiv_left_c g θ e hf,
    fderiv_right_c g θ e hf]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  rw [← Pi.add_apply, ← map_add]
  simp

end UnstructuredDemand.P7

-- ===== Solutions/P7R/R3.lean =====


open Filter Topology Set MeasureTheory Finset

namespace UnstructuredDemand.P7

lemma final_ineq (x y ε Cn : ℝ) (hε : 0 < ε) (hC : 0 ≤ Cn) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : |x - y| ≤ ε * Cn + ε / (1 + 3 * ε) * y) :
    (1 + ε) / (1 + 3 * ε) * (x - ε * Cn) ≤ y ∧ y ≤ (1 + 3 * ε) / (1 + ε) * (x + ε * Cn) := by
  have h3 : 0 < 1 + 3 * ε := by linarith
  have h1 : 0 < 1 + ε := by linarith
  rw [abs_le] at h
  obtain ⟨hlo, hhi⟩ := h
  have hδ : ε / (1 + 3 * ε) * y * (1 + 3 * ε) = ε * y := by field_simp
  constructor
  · -- x - εC ≤ (1 + δ) y
    have key : (x - ε * Cn) * (1 + 3 * ε) ≤ (1 + 4 * ε) * y := by nlinarith
    have k1 := mul_le_mul_of_nonneg_left key h1.le
    have k3 : 0 ≤ (ε + 5 * ε ^ 2) * y := mul_nonneg (by positivity) hy
    have k2 : (1 + ε) * (x - ε * Cn) * (1 + 3 * ε) ≤ (1 + 3 * ε) * y * (1 + 3 * ε) := by
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ h3]
    nlinarith [le_of_mul_le_mul_right k2 h3]
  · have key : (1 + 2 * ε) * y ≤ (x + ε * Cn) * (1 + 3 * ε) := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1]
    nlinarith [mul_nonneg hε.le hy, mul_nonneg hε.le (add_nonneg hx (mul_nonneg hε.le hC))]

lemma alg_identity {dγ dθ de : ℕ} (sn : ℝ) (Sh Z r v : Vec dγ) (a : Vec dθ) (u : Vec de)
    (H Rm Sq Rh Mm S : Mat dγ dγ) (X : Mat dγ dθ) (G : Mat dθ dγ) (Gt : Mat dγ dθ)
    (Get : Mat dγ de)
    (hFOC : G.mulVec Sh = 0) (hinv : Sq * Rh = 1)
    (hCS : sn • Sh = Z + r - (H + Rm).mulVec v) :
    sn • Rh.mulVec Sh + (Mm * S * Get).mulVec u =
      ((1 - X * G * Sq) * Rh).mulVec (Z + r) -
        ((1 - X * G * Sq) * Rh * (H + Rm) * Gt).mulVec a -
        ((1 - X * G * Sq) * Rh * (H + Rm) - Mm * S).mulVec (Get.mulVec u) -
        ((1 - X * G * Sq) * Rh * (H + Rm)).mulVec (v - Gt.mulVec a - Get.mulVec u) := by
  set q := sn • Rh.mulVec Sh with hq
  have hfix : (1 - X * G * Sq).mulVec q = q := by
    have : (X * G * Sq).mulVec q = 0 := by
      rw [← Matrix.mulVec_mulVec, hq, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hinv,
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hFOC, smul_zero,
        Matrix.mulVec_zero]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, this, sub_zero]
  have hq2 : q = ((1 - X * G * Sq) * Rh).mulVec (Z + r) -
      ((1 - X * G * Sq) * Rh * (H + Rm)).mulVec v := by
    rw [← hfix, hq, ← Matrix.mulVec_smul, Matrix.mulVec_mulVec, hCS, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec]
  rw [hq2]
  simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  abel

end UnstructuredDemand.P7

-- ===== Solutions/P7R/R4.lean =====


open Filter Topology Set MeasureTheory Finset

namespace UnstructuredDemand.P7

variable {Ω : Type*} [MeasurableSpace Ω] {dγ J dθ de dObs : ℕ}

lemma convP_mat_of_littleO {m k : ℕ} {μ : Measure Ω} {Y : ℕ → Ω → Mat m k} {x0 : Mat m k}
    (h : StochLittleOMatrix μ (fun n w => Y n w - x0) (fun _ => 1)) : ConvP μ Y x0 :=
  convP_mat fun a b ε hε => by
    have := (stochLittleO_one_iff (μ := μ) _).1 (h a b) ε hε
    simpa [Real.norm_eq_abs, Matrix.sub_apply] using this

theorem prop7_part (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA3 : Case2Assumption3 E μ) (hA4 : Case2Assumption4 E μ) (C : ℕ → ℝ)
    (hC : Tendsto C atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    WithProbabilityOne μ (fun n w =>
      |‖(Real.sqrt n) • Matrix.mulVec (matrixInvSqrt (case2HHat E n w)) (case2Score E n w)‖ -
        ‖Matrix.mulVec (proxyJacobianMap E μ) ((Real.sqrt n) • (E.proxyHat n w - E.proxyStar))‖| ≤
        ε * C n + ε / (1 + 3 * ε) *
          ‖Matrix.mulVec (proxyJacobianMap E μ) ((Real.sqrt n) • (E.proxyHat n w - E.proxyStar))‖) := by
  obtain ⟨hdγ, -, -, -, -, -, -, -, -, -, -, -, -, hHpd⟩ := id hA3
  obtain ⟨hdθ, hde, hcomp0, hγhat, hθP, heP, hcd, hrank, hfoc, ⟨Cθ, hCθ0, hCθ⟩, hcol⟩ := id hA4
  -- deterministic objects
  set H := case2H E μ with hH
  set S := matrixSqrt H with hS
  set Si := matrixInvSqrt H with hSi
  set Gθ := case2GTheta E with hGθ
  set Ge := case2GE E with hGe
  set X : Mat dγ dθ := S * Gθ.transpose * (Gθ * H * Gθ.transpose)⁻¹ with hX
  set Mm := proxyProjection E μ with hMm
  have hMm' : Mm = 1 - X * Gθ * S := rfl
  set A := proxyJacobianMap E μ with hA
  have hA' : A = Mm * S * Ge.transpose := rfl
  have hHsymm : H ∈ {A : Mat dγ dγ | A.IsSymm} := by
    have h := hHpd.1
    unfold Matrix.IsHermitian at h
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  obtain ⟨hcS, hcR, hev⟩ := matrixSqrt_continuity H hHpd
  obtain ⟨-, ⟨-, hSS⟩, hSiS, -⟩ := hev.self_of_nhdsWithin hHsymm
  have hSiH : Si * H = S := by
    rw [← hSS, ← Matrix.mul_assoc, hSiS, Matrix.one_mul]
  have hK := isUnit_GHG Gθ H hHpd hrank
  have hMSG : Mm * S * Gθ.transpose = 0 := proj_kills Gθ H S hSS hK
  -- the composite map
  have hfdiff : DifferentiableAt ℝ (fun p : Vec dθ × Vec de => E.composite p.1 p.2)
      (E.θStar, E.proxyStar) := hcd.differentiableAt (by norm_num)
  set L := fderiv ℝ (fun p : Vec dθ × Vec de => E.composite p.1 p.2) (E.θStar, E.proxyStar)
    with hL
  have hLsplit : ∀ x y, L (x, y) = Gθ.transpose.mulVec x + Ge.transpose.mulVec y :=
    fun x y => L_split E.composite E.θStar E.proxyStar hfdiff x y
  -- consistency of (θ̂, ê)
  have hpP : ConvP μ (fun n w => (E.θHat n w, E.proxyHat n w)) (E.θStar, E.proxyStar) :=
    (convP_of_norm fun ε hε => wp1_of_tim _ _ hθP ε hε).prod
      (convP_of_norm fun ε hε => wp1_of_tim _ _ heP ε hε)
  have hγP : ConvP μ E.γHat E.γ0 := by
    have := hpP.comp (fun p : Vec dθ × Vec de => E.composite p.1 p.2) hcd.continuousAt
    simp only at this
    rw [hcomp0] at this
    have hfun : E.γHat = fun n w => E.composite (E.θHat n w) (E.proxyHat n w) := by
      funext n w; exact hγhat n w
    rw [hfun]; exact this
  have hγo : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (fun _ ↦ 1) :=
    (stochLittleO_one_iff (μ := μ) _).2 fun ε hε => hγP.norm_lt ε hε
  -- consistency of Ĥ, its square roots, Ĝθ and the score remainder
  have hHP : ConvP μ (case2HHat E) H :=
    convP_mat_of_littleO (case2HHat_consistent dγ J dθ de dObs E μ hA3 hγo)
  have hSqP : ConvP μ (fun n w => matrixSqrt (case2HHat E n w)) S :=
    hHP.compWithin _ (HHat_isSymm E) _ hcS
  have hRP : ConvP μ (fun n w => matrixInvSqrt (case2HHat E n w)) Si :=
    hHP.compWithin _ (HHat_isSymm E) _ hcR
  have hinvP : WithProbabilityOne μ (fun n w =>
      matrixSqrt (case2HHat E n w) * matrixInvSqrt (case2HHat E n w) = 1) :=
    wp1_mono (fun n w h => h.2.2.2) (hHP.eventuallyWithin _ (HHat_isSymm E) hev)
  have hGP : ConvP μ (case2GThetaHat E) Gθ := by
    refine convP_mat fun j i η hη => ?_
    have hcF : ContinuousAt (fun p : Vec dθ × Vec de =>
        fderiv ℝ (fun p : Vec dθ × Vec de => E.composite p.1 p.2) p
          (ContinuousLinearMap.inl ℝ _ _ (Pi.single j 1)) i) (E.θStar, E.proxyStar) := by
      have h0 := (hcd.fderiv_right (m := 0) (by norm_num)).continuousAt
      exact (continuous_apply i).continuousAt.comp
        ((ContinuousLinearMap.apply ℝ (Vec dγ)
          (ContinuousLinearMap.inl ℝ (Vec dθ) (Vec de) (Pi.single j 1))).continuous.continuousAt.comp h0)
    have hev1 := hcF.eventually (Metric.ball_mem_nhds _ hη)
    have hev2 := (hcd.eventually (by simp)).mono fun p hp => hp.differentiableAt (by norm_num)
    refine wp1_mono (fun n w hw => ?_) (hpP.eventually (hev1.and hev2))
    obtain ⟨h1, h2⟩ := hw
    simp only [Real.dist_eq] at h1
    have e1 : case2GThetaHat E n w j i = fderiv ℝ (fun p : Vec dθ × Vec de => E.composite p.1 p.2)
        (E.θHat n w, E.proxyHat n w) (ContinuousLinearMap.inl ℝ _ _ (Pi.single j 1)) i :=
      Gentry E.composite _ _ h2 j i
    have e2 : Gθ j i = fderiv ℝ (fun p : Vec dθ × Vec de => E.composite p.1 p.2)
        (E.θStar, E.proxyStar) (ContinuousLinearMap.inl ℝ _ _ (Pi.single j 1)) i :=
      Gentry E.composite _ _ hfdiff j i
    rw [e1, e2]; exact h1
  obtain ⟨r, Rm, hro, hRo, hCS⟩ := case2_score_expansion_core dγ J dθ de dObs E μ hA3 hγo
  have hRmP : ConvP μ Rm 0 := convP_mat_of_littleO (by simpa using hRo)
  -- the three random matrices as continuous functions of a consistent tuple
  set T : ℕ → Ω → (Mat dγ dγ × Mat dγ dγ) × (Mat dθ dγ × Mat dγ dγ) := fun n w =>
    ((matrixSqrt (case2HHat E n w), matrixInvSqrt (case2HHat E n w)),
      (case2GThetaHat E n w, Rm n w)) with hT
  have hTP : ConvP μ T ((S, Si), (Gθ, 0)) := (hSqP.prod hRP).prod (hGP.prod hRmP)
  set B1f : (Mat dγ dγ × Mat dγ dγ) × (Mat dθ dγ × Mat dγ dγ) → Mat dγ dγ :=
    fun t => (1 - X * t.2.1 * t.1.1) * t.1.2 with hB1f
  set B3f : (Mat dγ dγ × Mat dγ dγ) × (Mat dθ dγ × Mat dγ dγ) → Mat dγ dγ :=
    fun t => (1 - X * t.2.1 * t.1.1) * t.1.2 * (H + t.2.2) with hB3f
  set B2f : (Mat dγ dγ × Mat dγ dγ) × (Mat dθ dγ × Mat dγ dγ) → Mat dγ dθ :=
    fun t => (1 - X * t.2.1 * t.1.1) * t.1.2 * (H + t.2.2) * Gθ.transpose with hB2f
  have hB1c : Continuous B1f := by
    simp only [hB1f]
    exact (continuous_const.sub ((continuous_const.matrix_mul
      (continuous_fst.comp continuous_snd)).matrix_mul (continuous_fst.comp continuous_fst))).matrix_mul
      (continuous_snd.comp continuous_fst)
  have hB3c : Continuous B3f := by
    simp only [hB3f]
    exact ((continuous_const.sub ((continuous_const.matrix_mul
      (continuous_fst.comp continuous_snd)).matrix_mul (continuous_fst.comp continuous_fst))).matrix_mul
      (continuous_snd.comp continuous_fst)).matrix_mul
      (continuous_const.add (continuous_snd.comp continuous_snd))
  have hB2c : Continuous B2f := by
    simp only [hB2f]
    exact (((continuous_const.sub ((continuous_const.matrix_mul
      (continuous_fst.comp continuous_snd)).matrix_mul (continuous_fst.comp continuous_fst))).matrix_mul
      (continuous_snd.comp continuous_fst)).matrix_mul
      (continuous_const.add (continuous_snd.comp continuous_snd))).matrix_mul continuous_const
  have hB1v : B1f ((S, Si), (Gθ, 0)) = Mm * Si := by simp only [hB1f, hMm']
  have hB3v : B3f ((S, Si), (Gθ, 0)) = Mm * S := by
    simp only [hB3f]; rw [add_zero, ← hMm', Matrix.mul_assoc, hSiH]
  have hB2v : B2f ((S, Si), (Gθ, 0)) = 0 := by
    simp only [hB2f]; rw [add_zero, ← hMm', Matrix.mul_assoc Mm Si H, hSiH, hMSG]
  -- constants
  obtain ⟨c1, hc1, hb1⟩ := exists_entry_bound (Mm * Si)
  obtain ⟨c3, hc3, hb3⟩ := exists_entry_bound (Mm * S)
  obtain ⟨cG, hcG, hbG⟩ := exists_entry_bound Ge.transpose
  set σ := minSingularValue A with hσdef
  have hσ : 0 < σ := minSingularValue_pos A hde hcol
  have hdγ' : (0 : ℝ) < dγ := Nat.cast_pos.2 hdγ
  set K1 : ℝ := dγ * (c1 + 1) with hK1def
  have hK1 : 0 < K1 := by positivity
  set K3 : ℝ := dγ * (c3 + 1) with hK3def
  set KG : ℝ := de * cG with hKGdef
  set Lc : ℝ := dθ * Cθ + dγ * KG + K3 * (Cθ + 1) with hLcdef
  have hLc : 0 ≤ Lc := by positivity
  set δ : ℝ := ε / (1 + 3 * ε) with hδdef
  have hδ : 0 < δ := by positivity
  set κ : ℝ := δ * σ / (Lc + 1) with hκdef
  have hκ : 0 < κ := by positivity
  set C' : ℕ → ℝ := fun n => ε / K1 * C n - 1 with hC'def
  have hC' : Tendsto C' atTop atTop := by
    have := tendsto_atTop_add_const_right atTop (-1) (hC.const_mul_atTop (by positivity : 0 < ε / K1))
    simpa [hC'def, sub_eq_add_neg] using this
  -- events
  have W1 := (hTP.comp B1f hB1c.continuousAt).entries 1 one_pos
  have W2 := (hTP.comp B2f hB2c.continuousAt).entries κ hκ
  have W3 := (hTP.comp B3f hB3c.continuousAt).entries (min κ 1) (lt_min hκ one_pos)
  have W4 := (stochLittleO_one_iff (μ := μ) _).1 hro 1 one_pos
  have W5 := case2LeadingScore_bounded dγ J dθ de dObs E μ hA3 C' hC'
  have W7 : WithProbabilityOne μ (fun n w =>
      ‖E.composite (E.θHat n w) (E.proxyHat n w) - E.composite E.θStar E.proxyStar -
        L ((E.θHat n w, E.proxyHat n w) - (E.θStar, E.proxyStar))‖ ≤
        κ * ‖(E.θHat n w, E.proxyHat n w) - (E.θStar, E.proxyStar)‖) :=
    hpP.eventually (hfdiff.hasFDerivAt.isLittleO.def hκ)
  have hall := wp1_and W1 (wp1_and W2 (wp1_and W3 (wp1_and W4 (wp1_and W5
    (wp1_and hCθ (wp1_and W7 hinvP))))))
  refine wp1_eventually ?_ hall
  filter_upwards [hC.eventually_ge_atTop 0] with n hCn w hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hw
  -- local abbreviations
  set sn := Real.sqrt n with hsn
  have hsn0 : 0 ≤ sn := Real.sqrt_nonneg _
  set a : Vec dθ := sn • (E.θHat n w - E.θStar) with ha
  set u : Vec de := sn • (E.proxyHat n w - E.proxyStar) with hu
  set v : Vec dγ := sn • (E.γHat n w - E.γ0) with hv
  have hid := alg_identity sn (case2Score E n w) (case2LeadingScore E n w) (r n w) v a u H (Rm n w)
    (matrixSqrt (case2HHat E n w)) (matrixInvSqrt (case2HHat E n w)) Mm S X (case2GThetaHat E n w)
    Gθ.transpose Ge.transpose (hfoc n w) h8 (hCS n w)
  rw [← hA'] at hid
  -- entry bounds
  have hb1' : ∀ a b, |B1f (T n w) a b| ≤ c1 + 1 :=
    entry_bound_of_close _ (B1f ((S, Si), (Gθ, 0))) c1 1 (by rw [hB1v]; exact hb1) h1
  have hb2' : ∀ a b, |B2f (T n w) a b| ≤ 0 + κ :=
    entry_bound_of_close _ (B2f ((S, Si), (Gθ, 0))) 0 κ (by rw [hB2v]; simp) h2
  have hb3' : ∀ a b, |B3f (T n w) a b| ≤ c3 + 1 := fun a b =>
    (entry_bound_of_close _ (B3f ((S, Si), (Gθ, 0))) c3 (min κ 1) (by rw [hB3v]; exact hb3) h3 a b).trans
      (by linarith [min_le_right κ 1])
  have hb3d : ∀ a b, |(B3f (T n w) - Mm * S) a b| ≤ κ := fun a b => by
    have := h3 a b
    rw [hB3v] at this
    rw [Matrix.sub_apply]; exact this.le.trans (min_le_left _ _)
  -- norm bounds
  have e1 : ‖(B1f (T n w)).mulVec (case2LeadingScore E n w + r n w)‖ ≤ ε * C n := by
    have hZ : ‖case2LeadingScore E n w + r n w‖ ≤ C' n + 1 :=
      (norm_add_le _ _).trans (add_le_add h5 h4.le)
    calc _ ≤ K1 * ‖case2LeadingScore E n w + r n w‖ := mulVec_norm_le _ _ (by positivity) hb1' _
      _ ≤ K1 * (C' n + 1) := mul_le_mul_of_nonneg_left hZ hK1.le
      _ = ε * C n := by simp only [hC'def]; field_simp; ring
  have e2 : ‖(B2f (T n w)).mulVec a‖ ≤ dθ * κ * ‖a‖ := by
    have := mulVec_norm_le _ _ (by positivity) hb2' a
    simpa using this
  have hGu : ‖Ge.transpose.mulVec u‖ ≤ KG * ‖u‖ := mulVec_norm_le _ _ hcG hbG u
  have e3 : ‖(B3f (T n w) - Mm * S).mulVec (Ge.transpose.mulVec u)‖ ≤ dγ * κ * (KG * ‖u‖) :=
    (mulVec_norm_le _ _ hκ.le hb3d _).trans (mul_le_mul_of_nonneg_left hGu (by positivity))
  have e5 : ‖a‖ ≤ Cθ * ‖u‖ := by
    simp only [ha, hu, norm_smul, Real.norm_of_nonneg hsn0]
    calc sn * ‖E.θHat n w - E.θStar‖ ≤ sn * (Cθ * ‖E.proxyHat n w - E.proxyStar‖) :=
          mul_le_mul_of_nonneg_left h6 hsn0
      _ = Cθ * (sn * ‖E.proxyHat n w - E.proxyStar‖) := by ring
  have e6 : ‖v - Gθ.transpose.mulVec a - Ge.transpose.mulVec u‖ ≤ κ * (‖a‖ + ‖u‖) := by
    have hρ : v - Gθ.transpose.mulVec a - Ge.transpose.mulVec u =
        sn • (E.composite (E.θHat n w) (E.proxyHat n w) - E.composite E.θStar E.proxyStar -
          L ((E.θHat n w, E.proxyHat n w) - (E.θStar, E.proxyStar))) := by
      rw [Prod.mk_sub_mk, hLsplit, hv, ha, hu, hγhat n w, hcomp0, Matrix.mulVec_smul,
        Matrix.mulVec_smul, smul_sub, smul_sub, smul_add, sub_sub]
      simp only [smul_sub]
    rw [hρ, norm_smul, Real.norm_of_nonneg hsn0]
    have hprod : ‖(E.θHat n w, E.proxyHat n w) - (E.θStar, E.proxyStar)‖ ≤
        ‖E.θHat n w - E.θStar‖ + ‖E.proxyHat n w - E.proxyStar‖ := by
      rw [Prod.mk_sub_mk, Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    simp only [ha, hu, norm_smul, Real.norm_of_nonneg hsn0]
    calc sn * ‖_‖ ≤ sn * (κ * ‖(E.θHat n w, E.proxyHat n w) - (E.θStar, E.proxyStar)‖) :=
          mul_le_mul_of_nonneg_left h7 hsn0
      _ ≤ sn * (κ * (‖E.θHat n w - E.θStar‖ + ‖E.proxyHat n w - E.proxyStar‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hκ.le) hsn0
      _ = κ * (sn * ‖E.θHat n w - E.θStar‖ + sn * ‖E.proxyHat n w - E.proxyStar‖) := by ring
  have e4 : ‖(B3f (T n w)).mulVec (v - Gθ.transpose.mulVec a - Ge.transpose.mulVec u)‖ ≤
      K3 * (κ * (‖a‖ + ‖u‖)) :=
    (mulVec_norm_le _ _ (by positivity) hb3' _).trans
      (mul_le_mul_of_nonneg_left e6 (by positivity))
  have e7 : σ * ‖u‖ ≤ ‖A.mulVec u‖ := minSingularValue_spec A u
  -- assemble
  have htot : ‖sn • (matrixInvSqrt (case2HHat E n w)).mulVec (case2Score E n w) + A.mulVec u‖ ≤
      ε * C n + δ * ‖A.mulVec u‖ := by
    have hsplit : ‖sn • (matrixInvSqrt (case2HHat E n w)).mulVec (case2Score E n w) + A.mulVec u‖ ≤
        ‖(B1f (T n w)).mulVec (case2LeadingScore E n w + r n w)‖ + ‖(B2f (T n w)).mulVec a‖ +
        ‖(B3f (T n w) - Mm * S).mulVec (Ge.transpose.mulVec u)‖ +
        ‖(B3f (T n w)).mulVec (v - Gθ.transpose.mulVec a - Ge.transpose.mulVec u)‖ := by
      rw [hid]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ((norm_sub_le _ _)) le_rfl)) le_rfl)
    have hu0 : 0 ≤ ‖u‖ := norm_nonneg _
    have ha0 : 0 ≤ ‖a‖ := norm_nonneg _
    have hκL : κ * Lc * ‖u‖ ≤ δ * ‖A.mulVec u‖ := by
      have h1' : κ * Lc ≤ δ * σ := by
        have hq : Lc / (Lc + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        calc κ * Lc = δ * σ * (Lc / (Lc + 1)) := by rw [hκdef]; ring
          _ ≤ δ * σ * 1 := mul_le_mul_of_nonneg_left hq (by positivity)
          _ = δ * σ := mul_one _
      calc κ * Lc * ‖u‖ ≤ δ * σ * ‖u‖ := mul_le_mul_of_nonneg_right h1' hu0
        _ = δ * (σ * ‖u‖) := by ring
        _ ≤ δ * ‖A.mulVec u‖ := mul_le_mul_of_nonneg_left e7 hδ.le
    have hsum : dθ * κ * ‖a‖ + dγ * κ * (KG * ‖u‖) + K3 * (κ * (‖a‖ + ‖u‖)) ≤ κ * Lc * ‖u‖ := by
      have hd : (0 : ℝ) ≤ dθ := Nat.cast_nonneg _
      have hK3 : 0 ≤ K3 := by positivity
      have t1 : dθ * κ * ‖a‖ ≤ dθ * κ * (Cθ * ‖u‖) :=
        mul_le_mul_of_nonneg_left e5 (by positivity)
      have t2 : K3 * (κ * (‖a‖ + ‖u‖)) ≤ K3 * (κ * (Cθ * ‖u‖ + ‖u‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hκ.le) hK3
      have : κ * Lc * ‖u‖ = dθ * κ * (Cθ * ‖u‖) + dγ * κ * (KG * ‖u‖) +
          K3 * (κ * (Cθ * ‖u‖ + ‖u‖)) := by rw [hLcdef]; ring
      linarith
    linarith
  have hfin : |‖sn • (matrixInvSqrt (case2HHat E n w)).mulVec (case2Score E n w)‖ -
      ‖A.mulVec u‖| ≤ ε * C n + δ * ‖A.mulVec u‖ := by
    refine le_trans ?_ htot
    have := abs_norm_sub_norm_le (sn • (matrixInvSqrt (case2HHat E n w)).mulVec (case2Score E n w))
      (-A.mulVec u)
    rwa [norm_neg, sub_neg_eq_add] at this
  exact hfin

theorem prop7 (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA3 : Case2Assumption3 E μ) (hA4 : Case2Assumption4 E μ) :
    ∀ C : ℕ → ℝ, Tendsto C atTop atTop → ∀ ε : ℝ, 0 < ε →
      WithProbabilityOne μ (fun n w ↦
        (1 + ε) / (1 + 3 * ε) * (Real.sqrt (case2LM1 E n w) - ε * C n) ≤
          ‖Matrix.mulVec (proxyJacobianMap E μ)
            ((Real.sqrt n) • (E.proxyHat n w - E.proxyStar))‖ ∧
        ‖Matrix.mulVec (proxyJacobianMap E μ)
            ((Real.sqrt n) • (E.proxyHat n w - E.proxyStar))‖ ≤
          (1 + 3 * ε) / (1 + ε) * (Real.sqrt (case2LM1 E n w) + ε * C n)) ∧
      WithProbabilityOne μ (fun n w ↦ case2LM1 E n w ≤ (C n) ^ 2 →
        ‖(Real.sqrt n) • (E.proxyHat n w - E.proxyStar)‖ ≤
          (1 + 3 * ε) * C n / minSingularValue (proxyJacobianMap E μ)) := by
  intro C hC ε hε
  obtain ⟨-, hde, -, -, -, -, -, -, -, -, hcol⟩ := id hA4
  have hP := prop7_part E μ hA3 hA4 C hC ε hε
  have hσ := minSingularValue_pos (proxyJacobianMap E μ) hde hcol
  have hsq : ∀ (n : ℕ) w, Real.sqrt (case2LM1 E n w) =
      ‖(Real.sqrt n) • Matrix.mulVec (matrixInvSqrt (case2HHat E n w)) (case2Score E n w)‖ :=
    fun n w => by unfold case2LM1; exact Real.sqrt_sq (norm_nonneg _)
  constructor
  · refine wp1_eventually ?_ hP
    filter_upwards [hC.eventually_ge_atTop 0] with n hCn w hw
    rw [hsq]
    exact final_ineq _ _ ε (C n) hε hCn (norm_nonneg _) (norm_nonneg _) hw
  · refine wp1_eventually ?_ hP
    filter_upwards [hC.eventually_ge_atTop 0] with n hCn w hw hLM
    have hfi := (final_ineq _ _ ε (C n) hε hCn (norm_nonneg _) (norm_nonneg _) hw).2
    have hx : ‖(Real.sqrt n) • Matrix.mulVec (matrixInvSqrt (case2HHat E n w)) (case2Score E n w)‖
        ≤ C n := by
      rw [← hsq]
      calc Real.sqrt (case2LM1 E n w) ≤ Real.sqrt (C n ^ 2) := Real.sqrt_le_sqrt hLM
        _ = C n := Real.sqrt_sq hCn
    have h1 : (0 : ℝ) < 1 + ε := by linarith
    have hy : ‖Matrix.mulVec (proxyJacobianMap E μ) ((Real.sqrt n) • (E.proxyHat n w - E.proxyStar))‖
        ≤ (1 + 3 * ε) * C n := by
      refine hfi.trans ?_
      calc (1 + 3 * ε) / (1 + ε) * (‖(Real.sqrt n) • Matrix.mulVec (matrixInvSqrt (case2HHat E n w))
            (case2Score E n w)‖ + ε * C n) ≤ (1 + 3 * ε) / (1 + ε) * (C n + ε * C n) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (1 + 3 * ε) * C n := by field_simp
    have hs := minSingularValue_spec (proxyJacobianMap E μ)
      ((Real.sqrt n) • (E.proxyHat n w - E.proxyStar))
    rw [le_div_iff₀ hσ]
    linarith

end UnstructuredDemand.P7

-- ===== Solutions/P7R/R5sol.lean =====


open Filter MeasureTheory UnstructuredDemand

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (dγ J dθ de dObs : ℕ)
    (E : Case2Experiment Ω dγ J dθ de dObs) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA3 : Case2Assumption3 E μ) (hA4 : Case2Assumption4 E μ) :
    ∀ C : ℕ → ℝ, Tendsto C atTop atTop → ∀ ε : ℝ, 0 < ε →
      WithProbabilityOne μ (fun n w ↦
        (1 + ε) / (1 + 3 * ε) * (Real.sqrt (case2LM1 E n w) - ε * C n) ≤
          ‖Matrix.mulVec (proxyJacobianMap E μ)
            ((Real.sqrt n) • (E.proxyHat n w - E.proxyStar))‖ ∧
        ‖Matrix.mulVec (proxyJacobianMap E μ)
            ((Real.sqrt n) • (E.proxyHat n w - E.proxyStar))‖ ≤
          (1 + 3 * ε) / (1 + ε) * (Real.sqrt (case2LM1 E n w) + ε * C n)) ∧
      WithProbabilityOne μ (fun n w ↦ case2LM1 E n w ≤ (C n) ^ 2 →
        ‖(Real.sqrt n) • (E.proxyHat n w - E.proxyStar)‖ ≤
          (1 + 3 * ε) * C n / minSingularValue (proxyJacobianMap E μ)) :=
  UnstructuredDemand.P7.prop7 E μ hA3 hA4

