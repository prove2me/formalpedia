-- Prove2me | solution 1 for SepMeasures.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:39:50.630502+00:00
-- url     : https://prove2.me/submissions/71ebdb60-c56a-4d60-905b-2c4f19bb85e1

import Mathlib
import Definitions.hex_8d.hex_f5.Def_SepMeasures_CutValue
import Definitions.hex_0a.hex_75.Def_SepMeasures_Families
import Definitions.hex_f8.hex_d9.Def_SepMeasures_W1
import Theorems.hex_4f.hex_22.Thm_SepMeasures_lemma_6_4
import Theorems.hex_43.hex_96.Thm_SepMeasures_lemma_6_3
import Theorems.hex_18.hex_c7.Thm_SepMeasures_lemma_2_6

section
set_option autoImplicit false

open MeasureTheory

namespace SepMeasures.Dev.Common

variable {d : ℕ}

theorem seminorm_continuous (N : Seminorm ℝ (E d)) : Continuous N := by
  have h : ConvexOn ℝ Set.univ N := N.convexOn
  exact continuousOn_univ.mp (h.continuousOn isOpen_univ)

theorem volume_inner_eq (u : E d) (hu : u ≠ 0) (c : ℝ) :
    volume {x : E d | inner ℝ u x = c} = 0 := by
  set a : E d := (c / ‖u‖ ^ 2) • u with ha
  have hau : inner ℝ u a = c := by
    rw [ha, inner_smul_right, real_inner_self_eq_norm_sq]
    have : ‖u‖ ^ 2 ≠ 0 := by
      have := norm_pos_iff.mpr hu; positivity
    field_simp
  set S : Submodule ℝ (E d) := LinearMap.ker (innerSL ℝ u : E d →ₗ[ℝ] ℝ) with hS
  have hS' : S ≠ ⊤ := by
    intro h
    have : u ∈ S := h ▸ Submodule.mem_top
    rw [hS, LinearMap.mem_ker] at this
    have h2 : inner ℝ u u = (0:ℝ) := this
    exact hu (inner_self_eq_zero.mp h2)
  have h0 := Measure.addHaar_submodule (volume : Measure (E d)) S hS'
  have : {x : E d | inner ℝ u x = c} = (fun x => x + (-a)) ⁻¹' (S : Set (E d)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, hS, LinearMap.mem_ker]
    change _ ↔ inner ℝ u (x + -a) = (0:ℝ)
    rw [inner_add_right, inner_neg_right, hau]
    constructor <;> intro h <;> linarith
  rw [this, measure_preimage_add_right]
  exact h0

theorem volume_hyp (H : Hyp d) : volume H.set = 0 := volume_inner_eq H.u H.hu H.c

theorem measurableSet_pos (H : Hyp d) : MeasurableSet H.pos :=
  (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet

theorem measurableSet_neg (H : Hyp d) : MeasurableSet H.neg :=
  (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet

theorem measurableSet_set (H : Hyp d) : MeasurableSet H.set :=
  (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet

theorem measurableSet_Sep (H : Hyp d) : MeasurableSet (Sep H) :=
  ((measurableSet_pos H).prod (measurableSet_neg H)).union
    ((measurableSet_neg H).prod (measurableSet_pos H))

theorem sign_eq_indicator (H : Hyp d) :
    H.sign = fun x => H.pos.indicator (fun _ => (1:ℝ)) x - H.neg.indicator (fun _ => (1:ℝ)) x := by
  funext x
  unfold Hyp.sign
  by_cases h1 : H.c < inner ℝ H.u x
  · have h2 : ¬ inner ℝ H.u x < H.c := by linarith
    simp [Hyp.pos, Hyp.neg, Set.indicator, h1, h2]
  · by_cases h2 : inner ℝ H.u x < H.c
    · simp [Hyp.pos, Hyp.neg, Set.indicator, h1, h2]
    · simp [Hyp.pos, Hyp.neg, Set.indicator, h1, h2]

theorem measurable_sign (H : Hyp d) : Measurable H.sign := by
  rw [sign_eq_indicator]
  exact (measurable_const.indicator (measurableSet_pos H)).sub
    (measurable_const.indicator (measurableSet_neg H))

theorem mem_Sep_iff (H : Hyp d) (x y : E d) : (x, y) ∈ Sep H ↔ H.sign x * H.sign y = -1 := by
  have key : ∀ z : E d, (H.sign z = 1 ↔ H.c < inner ℝ H.u z) ∧
      (H.sign z = -1 ↔ inner ℝ H.u z < H.c) ∧ (H.sign z = 1 ∨ H.sign z = -1 ∨ H.sign z = 0) := by
    intro z
    unfold Hyp.sign
    by_cases h1 : H.c < inner ℝ H.u z
    · have h2 : ¬ inner ℝ H.u z < H.c := by linarith
      simp only [if_pos h1]
      exact ⟨iff_of_true trivial h1, iff_of_false (by norm_num) h2, Or.inl (by trivial)⟩
    · by_cases h2 : inner ℝ H.u z < H.c
      · simp only [if_neg h1, if_pos h2]
        exact ⟨iff_of_false (by norm_num) h1, iff_of_true trivial h2, Or.inr (Or.inl (by trivial))⟩
      · simp only [if_neg h1, if_neg h2]
        exact ⟨iff_of_false (by norm_num) h1, iff_of_false (by norm_num) h2,
          Or.inr (Or.inr (by trivial))⟩
  change (H.c < inner ℝ H.u x ∧ inner ℝ H.u y < H.c) ∨
    (inner ℝ H.u x < H.c ∧ H.c < inner ℝ H.u y) ↔ _
  rw [← (key x).1, ← (key y).2.1, ← (key x).2.1, ← (key y).1]
  rcases (key x).2.2 with hx | hx | hx <;> rcases (key y).2.2 with hy | hy | hy <;>
    rw [hx, hy] <;> norm_num

theorem integrable_norm (N : Seminorm ℝ (E d)) {μ : Measure (E d)}
    (h : FiniteFirstMoment N μ) : Integrable (fun x => N x) μ := by
  refine ⟨(seminorm_continuous N).aestronglyMeasurable, ?_⟩
  refine (hasFiniteIntegral_iff_ofReal ?_).mpr h
  exact Filter.Eventually.of_forall fun x => apply_nonneg N x

theorem integrable_dist (N : Seminorm ℝ (E d)) {μ ν : Measure (E d)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : FiniteFirstMoment N μ) (hν : FiniteFirstMoment N ν) :
    Integrable (fun p : E d × E d => N (p.1 - p.2)) (μ.prod ν) := by
  have h1 : Integrable (fun p : E d × E d => N p.1) (μ.prod ν) :=
    (integrable_norm N hμ).comp_fst ν
  have h2 : Integrable (fun p : E d × E d => N p.2) (μ.prod ν) :=
    (integrable_norm N hν).comp_snd μ
  refine (h1.add h2).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact ((seminorm_continuous N).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (apply_nonneg N _)]
    exact map_sub_le_add N p.1 p.2

theorem cutVal_nonneg (N : Seminorm ℝ (E d)) (μ ν : Measure (E d)) (H : Hyp d) :
    0 ≤ cutVal N μ ν H := by
  unfold cutVal
  exact integral_nonneg fun p => apply_nonneg N _

theorem totalDist_nonneg (N : Seminorm ℝ (E d)) (μ ν : Measure (E d)) :
    0 ≤ totalDist N μ ν :=
  integral_nonneg fun p => apply_nonneg N _

theorem cutVal_le_totalDist (N : Seminorm ℝ (E d)) {μ ν : Measure (E d)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : FiniteFirstMoment N μ) (hν : FiniteFirstMoment N ν) (H : Hyp d) :
    cutVal N μ ν H ≤ totalDist N μ ν := by
  unfold cutVal totalDist
  exact setIntegral_le_integral (integrable_dist N hμ hν)
    (Filter.Eventually.of_forall fun p => apply_nonneg N _)

theorem hyp_nonempty (hd : 1 ≤ d) : Nonempty (Hyp d) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, ?_⟩⟩
  intro h
  have := congrArg (fun v : E d => v ⟨0, by omega⟩) h
  simp at this

theorem bddAbove_ratio (N : Seminorm ℝ (E d)) {μ ν : Measure (E d)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : FiniteFirstMoment N μ) (hν : FiniteFirstMoment N ν) :
    BddAbove (Set.range fun H : Hyp d => cutVal N μ ν H / totalDist N μ ν) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨H, rfl⟩
  exact div_le_one_of_le₀ (cutVal_le_totalDist N hμ hν H) (totalDist_nonneg N μ ν)

theorem atoms_eq_empty_of_ac (hd : 1 ≤ d) {μ : Measure (E d)} (h : μ ≪ volume) : atoms μ = ∅ := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  ext x
  simp only [atoms, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
  exact h (measure_singleton x)

theorem nonatomic_of_ac (hd : 1 ≤ d) {μ : Measure (E d)} (h : μ ≪ volume) : nonatomic μ = μ := by
  unfold nonatomic
  rw [atoms_eq_empty_of_ac hd h]
  simp

/-- Two absolutely continuous probability measures with finite first moments and bounded support
form a pair of `Pbc`. -/
theorem mem_Pbc_of (hd : 1 ≤ d) (N : Seminorm ℝ (E d)) {μ ν : Measure (E d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : FiniteFirstMoment N μ) (hν : FiniteFirstMoment N ν)
    (hμac : μ ≪ volume) (hνac : ν ≪ volume)
    (hb : ∃ R : ℝ, μ (Metric.closedBall 0 R)ᶜ = 0 ∧ ν (Metric.closedBall 0 R)ᶜ = 0) :
    (μ, ν) ∈ Pbc d N := by
  refine ⟨⟨⟨⟨inferInstance, inferInstance, hμ, hν⟩, ?_, ?_, ?_⟩, hb⟩, hμac, hνac⟩
  · change Disjoint (atoms μ) (atoms ν)
    rw [atoms_eq_empty_of_ac hd hμac]; exact Set.empty_disjoint _
  · change AffGenPos d (atoms μ ∪ atoms ν)
    rw [atoms_eq_empty_of_ac hd hμac, atoms_eq_empty_of_ac hd hνac, Set.union_empty]
    intro t ht _
    have : t = ∅ := by
      rw [← Finset.coe_eq_empty]
      exact Set.subset_empty_iff.mp ht
    subst this
    haveI : IsEmpty ((∅ : Finset (E d)) : Set (E d)) := by simp
    exact affineIndependent_of_subsingleton ℝ _
  · intro H
    change nonatomic μ H.set = 0 ∧ nonatomic ν H.set = 0
    rw [nonatomic_of_ac hd hμac, nonatomic_of_ac hd hνac]
    exact ⟨hμac (volume_hyp H), hνac (volume_hyp H)⟩

theorem finiteFirstMoment_of_bounded (N : Seminorm ℝ (E d)) {μ : Measure (E d)}
    [IsFiniteMeasure μ] {R : ℝ} (h : μ (Metric.closedBall 0 R)ᶜ = 0) : FiniteFirstMoment N μ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E d) R).exists_bound_of_continuousOn
    (seminorm_continuous N).continuousOn
  unfold FiniteFirstMoment
  have hae : ∀ᵐ x ∂μ, ENNReal.ofReal (N x) ≤ ENNReal.ofReal C := by
    have : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : E d) R := ae_iff.mpr h
    filter_upwards [this] with x hx
    exact ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (hC x hx))
  refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- `𝒫^d_bc` contains a pair with positive total distance (uniform measures on two disjoint balls). -/
theorem Pbc_nonempty (hd : 1 ≤ d) (N : Seminorm ℝ (E d)) (hN : ∀ x, N x = 0 → x = 0) :
    ∃ p ∈ Pbc d N, 0 < totalDist N p.1 p.2 := by
  have hd0 : 0 < d := hd
  set e : E d := EuclideanSpace.single ⟨0, hd0⟩ 3 with he
  have hen : ‖e‖ = 3 := by simp [he]
  set B1 : Set (E d) := Metric.closedBall 0 1 with hB1
  set B2 : Set (E d) := Metric.closedBall e 1 with hB2
  set μ : Measure (E d) := ProbabilityTheory.cond volume B1 with hμdef
  set ν : Measure (E d) := ProbabilityTheory.cond volume B2 with hνdef
  have hB1m : MeasurableSet B1 := measurableSet_closedBall
  have hB2m : MeasurableSet B2 := measurableSet_closedBall
  have hv1 : volume B1 ≠ 0 := (Metric.measure_closedBall_pos volume _ one_pos).ne'
  have hv2 : volume B2 ≠ 0 := (Metric.measure_closedBall_pos volume _ one_pos).ne'
  have hf1 : volume B1 ≠ ⊤ := measure_closedBall_lt_top.ne
  have hf2 : volume B2 ≠ ⊤ := measure_closedBall_lt_top.ne
  haveI : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hv1 hf1
  haveI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure_of_finite hv2 hf2
  have hμac : μ ≪ volume := ProbabilityTheory.cond_absolutelyContinuous
  have hνac : ν ≪ volume := ProbabilityTheory.cond_absolutelyContinuous
  have hsub1 : B1 ⊆ Metric.closedBall 0 4 := Metric.closedBall_subset_closedBall (by norm_num)
  have hsub2 : B2 ⊆ Metric.closedBall 0 4 := by
    apply Metric.closedBall_subset_closedBall'
    rw [dist_zero_right, hen]; norm_num
  have hz : ∀ (B : Set (E d)), B ⊆ Metric.closedBall 0 4 →
      ProbabilityTheory.cond volume B (Metric.closedBall (0 : E d) 4)ᶜ = 0 := by
    intro B hB
    rw [ProbabilityTheory.cond_apply' measurableSet_closedBall.compl]
    have : B ∩ (Metric.closedBall (0 : E d) 4)ᶜ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      exact fun x hx => hx.2 (hB hx.1)
    simp [this]
  have hμb := hz B1 hsub1
  have hνb := hz B2 hsub2
  have hμm := finiteFirstMoment_of_bounded N hμb
  have hνm := finiteFirstMoment_of_bounded N hνb
  refine ⟨(μ, ν), mem_Pbc_of hd N hμm hνm hμac hνac ⟨4, hμb, hνb⟩, ?_⟩
  unfold totalDist
  rw [integral_pos_iff_support_of_nonneg (fun p => apply_nonneg N _) (integrable_dist N hμm hνm)]
  have h1 : μ B1 = 1 := by
    rw [hμdef, ProbabilityTheory.cond_apply hB1m, Set.inter_self, ENNReal.inv_mul_cancel hv1 hf1]
  have h2 : ν B2 = 1 := by
    rw [hνdef, ProbabilityTheory.cond_apply hB2m, Set.inter_self, ENNReal.inv_mul_cancel hv2 hf2]
  have hsub : B1 ×ˢ B2 ⊆ Function.support (fun p : E d × E d => N (p.1 - p.2)) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Function.mem_support]
    intro h
    have hxy : x = y := sub_eq_zero.mp (hN _ h)
    subst hxy
    rw [hB1, Metric.mem_closedBall, dist_zero_right] at hx
    rw [hB2, Metric.mem_closedBall, dist_eq_norm] at hy
    have := norm_sub_norm_le e x
    rw [norm_sub_rev] at hy
    linarith [hy, hx, hen]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  change 0 < (μ.prod ν) (B1 ×ˢ B2)
  rw [Measure.prod_prod, h1, h2]
  simp

end SepMeasures.Dev.Common
end

section
set_option autoImplicit false

open MeasureTheory
open scoped Pointwise

namespace SepMeasures.Dev.Aff

variable {d : ℕ}

/-- signed Euclidean distance to the hyperplane -/
noncomputable def sd (H : Hyp d) (y : E d) : ℝ := (inner ℝ H.u y - H.c) / ‖H.u‖

theorem unorm_pos (H : Hyp d) : 0 < ‖H.u‖ := norm_pos_iff.mpr H.hu

theorem norm_unit (H : Hyp d) : ‖‖H.u‖⁻¹ • H.u‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (unorm_pos H).ne']

theorem sd_eq (H : Hyp d) (y : E d) :
    sd H y = inner ℝ (‖H.u‖⁻¹ • H.u) y - H.c / ‖H.u‖ := by
  unfold sd
  rw [real_inner_smul_left]
  ring

theorem sd_sub (H : Hyp d) (y p : E d) :
    sd H y - sd H p = inner ℝ (‖H.u‖⁻¹ • H.u) (y - p) := by
  rw [sd_eq, sd_eq, inner_sub_right]
  ring

theorem abs_sd_sub_le (H : Hyp d) (y p : E d) : |sd H y - sd H p| ≤ dist y p := by
  rw [sd_sub, dist_eq_norm]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_unit, one_mul]

theorem mem_set_iff (H : Hyp d) (y : E d) : y ∈ H.set ↔ sd H y = 0 := by
  unfold sd
  rw [div_eq_zero_iff, sub_eq_zero]
  constructor
  · intro h; exact Or.inl h
  · rintro (h | h)
    · exact h
    · exact absurd h (unorm_pos H).ne'

theorem mem_pos_iff (H : Hyp d) (y : E d) : y ∈ H.pos ↔ 0 < sd H y := by
  unfold sd
  rw [div_pos_iff_of_pos_right (unorm_pos H), sub_pos]
  rfl

theorem mem_neg_iff (H : Hyp d) (y : E d) : y ∈ H.neg ↔ sd H y < 0 := by
  unfold sd
  rw [div_neg_iff]
  constructor
  · intro h
    exact Or.inr ⟨sub_neg.mpr h, unorm_pos H⟩
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact absurd h (not_lt.mpr (norm_nonneg _))
    · exact sub_neg.mp h

theorem proj_mem (H : Hyp d) (y : E d) : y - sd H y • (‖H.u‖⁻¹ • H.u) ∈ H.set := by
  rw [mem_set_iff]
  have h := sd_sub H (y - sd H y • (‖H.u‖⁻¹ • H.u)) y
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_unit] at h
  linarith

theorem dist_proj (H : Hyp d) (y : E d) :
    dist y (y - sd H y • (‖H.u‖⁻¹ • H.u)) = |sd H y| := by
  rw [dist_eq_norm, sub_sub_cancel, norm_smul, norm_unit, mul_one, Real.norm_eq_abs]

theorem infDist_set (H : Hyp d) (y : E d) : Metric.infDist y H.set = |sd H y| := by
  apply le_antisymm
  · rw [← dist_proj H y]
    exact Metric.infDist_le_dist_of_mem (proj_mem H y)
  · refine (Metric.le_infDist ⟨_, proj_mem H y⟩).mpr fun z hz => ?_
    have h := abs_sd_sub_le H y z
    rw [(mem_set_iff H z).mp hz, sub_zero] at h
    exact h

theorem meets_iff (H : Hyp d) (p : E d) (r : ℝ) :
    (H.set ∩ Metric.closedBall p r).Nonempty ↔ |sd H p| ≤ r := by
  constructor
  · rintro ⟨z, hz, hzp⟩
    have h := abs_sd_sub_le H p z
    rw [(mem_set_iff H z).mp hz, sub_zero, dist_comm] at h
    exact h.trans hzp
  · intro h
    refine ⟨_, proj_mem H p, ?_⟩
    rw [Metric.mem_closedBall, dist_comm, dist_proj]
    exact h

/-- interpolation through at most `d + 1` points, and the lower bound for `d + 1` points -/
theorem exists_const_one {n : ℕ} (x : Fin n → E d) (hinj : Function.Injective x)
    (hgen : AffGenPos d (Set.range x)) (J : Finset (Fin n)) (hJ : J.card ≤ d + 1) :
    ∃ G : ℝ, 0 ≤ G ∧
      (∀ a : Fin n → ℝ, (∀ j, |a j| ≤ 3) → ∃ (w : E d) (b : ℝ),
        ‖w‖ ≤ 3 * G ∧ |b| ≤ 3 * G ∧ ∀ j ∈ J, inner ℝ w (x j) - b = a j) ∧
      (J.card = d + 1 → ∀ (w : E d) (b : ℝ), ‖w‖ = 1 →
        ∃ j ∈ J, 1 ≤ G * |inner ℝ w (x j) - b|) := by
  classical
  let Φ : (E d × ℝ) →ₗ[ℝ] (J → ℝ) :=
    LinearMap.pi fun j =>
      ((innerSL ℝ (x j.1) : E d →ₗ[ℝ] ℝ)).comp (LinearMap.fst ℝ (E d) ℝ) - LinearMap.snd ℝ (E d) ℝ
  have hΦ : ∀ (v : E d × ℝ) (j : J), Φ v j = inner ℝ v.1 (x j.1) - v.2 := by
    intro v j
    change inner ℝ (x j.1) v.1 - v.2 = _
    rw [real_inner_comm]
  have hAI : AffineIndependent ℝ (fun j : J => x j.1) := by
    have h1 := hgen (J.image x) (by
        intro y hy
        rw [Finset.coe_image] at hy
        obtain ⟨i, _, rfl⟩ := hy
        exact ⟨i, rfl⟩) (by rw [Finset.card_image_of_injective _ hinj]; exact hJ)
    let f : J ↪ ((J.image x : Finset (E d)) : Set (E d)) :=
      ⟨fun j => ⟨x j.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem x j.2)⟩, by
        intro a b hab
        exact Subtype.ext (hinj (congrArg Subtype.val hab))⟩
    exact h1.comp_embedding f
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    set l : J → ℝ := fun j => φ (Pi.single j 1) with hl
    have hφsum : ∀ a : J → ℝ, φ a = ∑ j, a j * l j := by
      intro a
      conv_lhs => rw [pi_eq_sum_univ' a]
      rw [map_sum]
      simp [hl, map_smul]
    have h0 : ∀ v : E d × ℝ, ∑ j : J, (inner ℝ v.1 (x j.1) - v.2) * l j = 0 := by
      intro v
      have : φ (Φ v) = 0 := hker (LinearMap.mem_range_self Φ v)
      rw [hφsum] at this
      simpa [hΦ] using this
    have hsum : ∑ j : J, l j = 0 := by
      have := h0 (0, -1)
      simpa using this
    have hvec : ∑ j : J, l j • x j.1 = 0 := by
      apply ext_inner_left ℝ
      intro w
      rw [inner_sum, inner_zero_right]
      have := h0 (w, 0)
      simp only [sub_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right, mul_comm]
    have hz := affineIndependent_iff.mp hAI Finset.univ l hsum hvec
    apply hφ
    apply LinearMap.ext
    intro a
    rw [hφsum, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun j hj => by rw [hz j hj, mul_zero]
  obtain ⟨g, hg⟩ := Φ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  have hg' : ∀ a, Φ (g a) = a := fun a => LinearMap.congr_fun hg a
  set g' := LinearMap.toContinuousLinearMap g with hg'def
  have hbound : ∀ a, ‖g a‖ ≤ ‖g'‖ * ‖a‖ := fun a => g'.le_opNorm a
  refine ⟨‖g'‖, norm_nonneg _, ?_, ?_⟩
  · intro a ha
    set a' : J → ℝ := fun j => a j.1 with ha'
    have hn : ‖a'‖ ≤ 3 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j; exact ha j.1
    have h1 : ‖g a'‖ ≤ 3 * ‖g'‖ := by
      refine (hbound a').trans ?_
      rw [mul_comm 3]
      exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    refine ⟨(g a').1, (g a').2, (norm_fst_le _).trans h1, ?_, ?_⟩
    · exact (norm_snd_le (g a')).trans h1
    · intro j hj
      have := congrFun (hg' a') ⟨j, hj⟩
      rwa [hΦ] at this
  · intro hcard w b hw
    have hfr : Module.finrank ℝ (E d × ℝ) = Module.finrank ℝ (J → ℝ) := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
        Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hcard]
    have hΦinj : Function.Injective Φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mpr hsurj
    have hleft : g (Φ (w, b)) = (w, b) := hΦinj (hg' _)
    have h1 : (1:ℝ) ≤ ‖g'‖ * ‖Φ (w, b)‖ := by
      have := hbound (Φ (w, b))
      rw [hleft] at this
      refine le_trans ?_ this
      rw [← hw]
      exact norm_fst_le (w, b)
    have hne : J.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image J (fun j => |inner ℝ w (x j) - b|) hne
    refine ⟨j, hj, h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))⟩
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro k
    rw [hΦ, Real.norm_eq_abs]
    exact hmax k.1 k.2

theorem exists_const {n : ℕ} (x : Fin n → E d) (hinj : Function.Injective x)
    (hgen : AffGenPos d (Set.range x)) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ J : Finset (Fin n), J.card ≤ d + 1 →
      (∀ a : Fin n → ℝ, (∀ j, |a j| ≤ 3) → ∃ (w : E d) (b : ℝ),
        ‖w‖ ≤ 3 * G ∧ |b| ≤ 3 * G ∧ ∀ j ∈ J, inner ℝ w (x j) - b = a j) ∧
      (J.card = d + 1 → ∀ (w : E d) (b : ℝ), ‖w‖ = 1 →
        ∃ j ∈ J, 1 ≤ G * |inner ℝ w (x j) - b|) := by
  classical
  have h : ∀ J : Finset (Fin n), ∃ G : ℝ, 0 ≤ G ∧ (J.card ≤ d + 1 →
      (∀ a : Fin n → ℝ, (∀ j, |a j| ≤ 3) → ∃ (w : E d) (b : ℝ),
        ‖w‖ ≤ 3 * G ∧ |b| ≤ 3 * G ∧ ∀ j ∈ J, inner ℝ w (x j) - b = a j) ∧
      (J.card = d + 1 → ∀ (w : E d) (b : ℝ), ‖w‖ = 1 →
        ∃ j ∈ J, 1 ≤ G * |inner ℝ w (x j) - b|)) := by
    intro J
    by_cases hJ : J.card ≤ d + 1
    · obtain ⟨G, hG, h⟩ := exists_const_one x hinj hgen J hJ
      exact ⟨G, hG, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h hJ⟩
  choose G hG0 hG using h
  refine ⟨∑ J, G J, Finset.sum_nonneg fun J _ => hG0 J, fun J hJ => ?_⟩
  have hle : G J ≤ ∑ K, G K :=
    Finset.single_le_sum (f := G) (fun K _ => hG0 K) (Finset.mem_univ J)
  obtain ⟨h1, h2⟩ := hG J hJ
  constructor
  · intro a ha
    obtain ⟨w, b, hw, hb, he⟩ := h1 a ha
    exact ⟨w, b, by linarith, by linarith, he⟩
  · intro hc w b hw
    obtain ⟨j, hj, h⟩ := h2 hc w b hw
    exact ⟨j, hj, h.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg _))⟩

/-- a small enough neighbourhood of a hyperplane contains at most `d` of the points -/
theorem card_near_le {n : ℕ} (x : Fin n → E d) (G ρ : ℝ) (hG : 0 ≤ G)
    (hlow : ∀ J : Finset (Fin n), J.card = d + 1 → ∀ (w : E d) (b : ℝ), ‖w‖ = 1 →
        ∃ j ∈ J, 1 ≤ G * |inner ℝ w (x j) - b|)
    (hρ : G * ρ < 1) (H : Hyp d) (S : Finset (Fin n)) (hS : ∀ i ∈ S, |sd H (x i)| ≤ ρ) :
    S.card ≤ d := by
  by_contra h
  obtain ⟨J, hJS, hJ⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ S.card by omega)
  obtain ⟨j, hj, h1⟩ := hlow J hJ (‖H.u‖⁻¹ • H.u) (H.c / ‖H.u‖) (norm_unit H)
  rw [← sd_eq] at h1
  have := mul_le_mul_of_nonneg_left (hS j (hJS hj)) hG
  linarith

theorem volume_ball_inter (p : E d) (r : ℝ) (hr : 0 < r) (A : Set (E d)) :
    volume (Metric.closedBall p r ∩ A) =
      ENNReal.ofReal (r ^ d) * volume (Metric.closedBall (0 : E d) 1 ∩ {z | p + r • z ∈ A}) := by
  have hset : Metric.closedBall p r ∩ A =
      (fun y => -p + y) ⁻¹' (r • (Metric.closedBall (0 : E d) 1 ∩ {z | p + r • z ∈ A})) := by
    ext y
    rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    have h1 : p + r • (r⁻¹ • (-p + y)) = y := by
      rw [smul_inv_smul₀ hr.ne', add_neg_cancel_left]
    have h2 : r⁻¹ • (-p + y) ∈ Metric.closedBall (0 : E d) 1 ↔ y ∈ Metric.closedBall p r := by
      rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right, dist_eq_norm, norm_smul,
        norm_inv, Real.norm_of_nonneg hr.le, neg_add_eq_sub, inv_mul_le_iff₀ hr, mul_one]
    rw [Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, h1, h2]
  rw [hset, measure_preimage_add, Measure.addHaar_smul_of_nonneg volume hr.le,
    finrank_euclideanSpace_fin]

theorem volume_ratio (p : E d) (r : ℝ) (hr : 0 < r) (A : Set (E d)) :
    volume (Metric.closedBall p r ∩ A) / volume (Metric.closedBall p r) =
      volume (Metric.closedBall (0 : E d) 1 ∩ {z | p + r • z ∈ A}) /
        volume (Metric.closedBall (0 : E d) 1) := by
  have h2 := volume_ball_inter p r hr Set.univ
  simp only [Set.inter_univ, Set.mem_univ, Set.ofPred_true] at h2
  rw [volume_ball_inter p r hr A, h2]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne'
    ENNReal.ofReal_ne_top

end SepMeasures.Dev.Aff
end

section
set_option autoImplicit false

open MeasureTheory

namespace SepMeasures.Dev.L62

open SepMeasures.Dev.Common SepMeasures.Dev.Aff

variable {d : ℕ}

/-! ### the norm -/

theorem norm_bound (N : Seminorm ℝ (E d)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : E d, N z ≤ M * ‖z‖ := by
  refine ⟨∑ i : Fin d, N (EuclideanSpace.single i 1), Finset.sum_nonneg fun _ _ => apply_nonneg N _,
    fun z => ?_⟩
  have hz : z = ∑ i : Fin d, z i • EuclideanSpace.single i (1:ℝ) := by
    have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z
    simpa using this.symm
  conv_lhs => rw [hz]
  refine (Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z i) (apply_nonneg N _)

/-! ### the uniform measure on the unit ball and smoothing -/

noncomputable def unif (d : ℕ) : Measure (E d) :=
  ProbabilityTheory.cond volume (Metric.closedBall (0 : E d) 1)

instance : IsProbabilityMeasure (unif d) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (Metric.measure_closedBall_pos volume _ one_pos).ne' measure_closedBall_lt_top.ne

theorem unif_apply (A : Set (E d)) :
    unif d A = volume (Metric.closedBall (0 : E d) 1 ∩ A) /
      volume (Metric.closedBall (0 : E d) 1) := by
  unfold unif
  rw [ProbabilityTheory.cond_apply measurableSet_closedBall, ENNReal.div_eq_inv_mul]

theorem unif_ae : ∀ᵐ z ∂(unif d), ‖z‖ ≤ 1 := by
  have h : ∀ᵐ z ∂(unif d), z ∈ Metric.closedBall (0 : E d) 1 :=
    ProbabilityTheory.ae_cond_mem measurableSet_closedBall
  filter_upwards [h] with z hz
  rwa [Metric.mem_closedBall, dist_zero_right] at hz

theorem unif_exists {S : Set (E d)} (h : unif d S ≠ 0) : ∃ z ∈ S, ‖z‖ ≤ 1 := by
  by_contra hc
  refine h (measure_eq_zero_iff_ae_notMem.mpr ?_)
  filter_upwards [unif_ae (d := d)] with z hz hzS
  exact hc ⟨z, hzS, hz⟩

theorem unif_shift (x : E d) (r : ℝ) (hr : 0 < r) (A : Set (E d)) :
    unif d {z | x + r • z ∈ A} =
      volume (Metric.closedBall x r ∩ A) / volume (Metric.closedBall x r) := by
  rw [unif_apply, volume_ratio x r hr]

noncomputable def sm (r : ℝ) (ρ : Measure (E d)) : Measure (E d) :=
  (ρ.prod (unif d)).map (fun p => p.1 + r • p.2)

theorem meas_f (r : ℝ) : Measurable (fun p : E d × E d => p.1 + r • p.2) := by fun_prop

instance (r : ℝ) (ρ : Measure (E d)) [IsFiniteMeasure ρ] : IsFiniteMeasure (sm r ρ) := by
  unfold sm; infer_instance

theorem sm_prob (r : ℝ) (ρ : Measure (E d)) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (sm r ρ) :=
  Measure.isProbabilityMeasure_map (meas_f r).aemeasurable

theorem sm_univ (r : ℝ) (ρ : Measure (E d)) [IsFiniteMeasure ρ] :
    sm r ρ Set.univ = ρ Set.univ := by
  unfold sm
  rw [Measure.map_apply (meas_f r) MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := unif d), mul_one]

theorem sm_apply (r : ℝ) (ρ : Measure (E d)) [IsFiniteMeasure ρ] {A : Set (E d)}
    (hA : MeasurableSet A) : sm r ρ A = ∫⁻ x, unif d {z | x + r • z ∈ A} ∂ρ := by
  unfold sm
  rw [Measure.map_apply (meas_f r) hA, Measure.prod_apply (meas_f r hA)]
  rfl

theorem sm_ac (r : ℝ) (hr : 0 < r) (ρ : Measure (E d)) [IsFiniteMeasure ρ] :
    sm r ρ ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [sm_apply r ρ hA]
  have : ∀ x : E d, unif d {z | x + r • z ∈ A} = 0 := by
    intro x
    rw [unif_shift x r hr, measure_mono_null Set.inter_subset_right h0, ENNReal.zero_div]
  simp [this]

theorem sm_supp (r R : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (ρ : Measure (E d)) [IsFiniteMeasure ρ]
    (hρ : ∀ᵐ x ∂ρ, ‖x‖ ≤ R) : sm r ρ (Metric.closedBall 0 (R + 1))ᶜ = 0 := by
  rw [sm_apply r ρ measurableSet_closedBall.compl]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hρ] with x hx
  by_contra h
  obtain ⟨z, hz, hz1⟩ := unif_exists h
  apply hz
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_add_le _ _).trans (add_le_add hx ?_)
  rw [norm_smul, Real.norm_of_nonneg hr]
  exact (mul_le_mul hr1 hz1 (norm_nonneg _) zero_le_one).trans (one_mul 1).le

theorem sm_add (r : ℝ) (ρ₁ ρ₂ : Measure (E d)) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
    sm r (ρ₁ + ρ₂) = sm r ρ₁ + sm r ρ₂ := by
  unfold sm
  rw [Measure.add_prod, Measure.map_add _ _ (meas_f r)]

theorem sm_smul (r : ℝ) (c : ENNReal) (ρ : Measure (E d)) [IsFiniteMeasure ρ] :
    sm r (c • ρ) = c • sm r ρ := by
  unfold sm
  rw [Measure.prod_smul_left, Measure.map_smul]

theorem W1_sm (N : Seminorm ℝ (E d)) (M r : ℝ) (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hN : ∀ z : E d, N z ≤ M * ‖z‖) (μ : Measure (E d)) [IsProbabilityMeasure μ] :
    W1 N μ (sm r μ) ≤ ENNReal.ofReal (M * r) := by
  have hg : Measurable (fun p : E d × E d => (p.1, p.1 + r • p.2)) := by fun_prop
  set γ := (μ.prod (unif d)).map (fun p => (p.1, p.1 + r • p.2)) with hγ
  have hmem : γ ∈ WassersteinDRO.StrongDuality.couplings μ (sm r μ) := by
    refine ⟨Measure.isProbabilityMeasure_map hg.aemeasurable, ?_, ?_⟩
    · rw [hγ, Measure.map_map measurable_fst hg]
      change (μ.prod (unif d)).map Prod.fst = μ
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    · rw [hγ, Measure.map_map measurable_snd hg]
      rfl
  unfold W1 ShapleyNV.transportCost
  refine (iInf₂_le γ hmem).trans ?_
  have hc : Measurable (fun q : E d × E d => ENNReal.ofReal (N (q.1 - q.2))) :=
    ((seminorm_continuous N).comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
  rw [hγ, lintegral_map hc hg]
  have : ∀ᵐ p ∂(μ.prod (unif d)),
      ENNReal.ofReal (N (p.1 - (p.1 + r • p.2))) ≤ ENNReal.ofReal (M * r) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (unif_ae (d := d))] with p hp
    refine ENNReal.ofReal_le_ofReal ?_
    rw [sub_add_cancel_left, map_neg_eq_map]
    refine (hN _).trans (mul_le_mul_of_nonneg_left ?_ hM)
    rw [norm_smul, Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr hp
  refine (lintegral_mono_ae this).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-! ### cut values of boundedly supported measures -/

noncomputable def ker (N : Seminorm ℝ (E d)) (H : Hyp d) : E d × E d → ℝ :=
  (Sep H).indicator (fun p => N (p.1 - p.2))

theorem meas_ker (N : Seminorm ℝ (E d)) (H : Hyp d) : Measurable (ker N H) :=
  (((seminorm_continuous N).comp (continuous_fst.sub continuous_snd)).measurable).indicator
    (measurableSet_Sep H)

theorem ker_nonneg (N : Seminorm ℝ (E d)) (H : Hyp d) (p : E d × E d) : 0 ≤ ker N H p :=
  Set.indicator_nonneg (fun _ _ => apply_nonneg N _) _

theorem ker_le (N : Seminorm ℝ (E d)) (H : Hyp d) (p : E d × E d) : ker N H p ≤ N (p.1 - p.2) :=
  Set.indicator_le_self' (fun _ _ => apply_nonneg N _) _

theorem cutVal_ker (N : Seminorm ℝ (E d)) (α β : Measure (E d)) (H : Hyp d) :
    cutVal N α β H = ∫ p, ker N H p ∂(α.prod β) := by
  unfold cutVal ker
  rw [integral_indicator (measurableSet_Sep H)]

section bounded

variable (N : Seminorm ℝ (E d)) (R D : ℝ)
  (hD : ∀ x y : E d, ‖x‖ ≤ R → ‖y‖ ≤ R → N (x - y) ≤ D)
include hD

theorem ae_ker_le (α β : Measure (E d)) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : ∀ᵐ x ∂α, ‖x‖ ≤ R) (hβ : ∀ᵐ x ∂β, ‖x‖ ≤ R) (H : Hyp d) :
    ∀ᵐ p ∂(α.prod β), ker N H p ≤ D := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hα,
    Measure.quasiMeasurePreserving_snd.ae hβ] with p h1 h2
  exact (ker_le N H p).trans (hD _ _ h1 h2)

theorem int_ker (α β : Measure (E d)) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : ∀ᵐ x ∂α, ‖x‖ ≤ R) (hβ : ∀ᵐ x ∂β, ‖x‖ ≤ R) (H : Hyp d) :
    Integrable (ker N H) (α.prod β) := by
  refine Integrable.of_bound (meas_ker N H).aestronglyMeasurable D ?_
  filter_upwards [ae_ker_le N R D hD α β hα hβ H] with p hp
  rwa [Real.norm_of_nonneg (ker_nonneg N H p)]

theorem cut_add (α₁ α₂ β : Measure (E d)) [IsFiniteMeasure α₁] [IsFiniteMeasure α₂]
    [IsFiniteMeasure β] (h1 : ∀ᵐ x ∂α₁, ‖x‖ ≤ R) (h2 : ∀ᵐ x ∂α₂, ‖x‖ ≤ R)
    (hβ : ∀ᵐ x ∂β, ‖x‖ ≤ R) (H : Hyp d) :
    cutVal N (α₁ + α₂) β H = cutVal N α₁ β H + cutVal N α₂ β H := by
  simp only [cutVal_ker]
  rw [Measure.add_prod, integral_add_measure (int_ker N R D hD α₁ β h1 hβ H)
    (int_ker N R D hD α₂ β h2 hβ H)]

theorem cut_diff (α β : Measure (E d)) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hα : ∀ᵐ x ∂α, ‖x‖ ≤ R) (hβ : ∀ᵐ x ∂β, ‖x‖ ≤ R) (H H' : Hyp d) :
    |cutVal N α β H - cutVal N α β H'| ≤
      D * (α.real {y | H.sign y ≠ H'.sign y} * β.real Set.univ +
        α.real Set.univ * β.real {y | H.sign y ≠ H'.sign y}) := by
  set W : Set (E d) := {y | H.sign y ≠ H'.sign y} with hW
  have hWm : MeasurableSet W :=
    (measurableSet_eq_fun (measurable_sign H) (measurable_sign H')).compl
  have i1 : Integrable ((W ×ˢ (Set.univ : Set (E d))).indicator (fun _ => D)) (α.prod β) :=
    (integrable_const D).indicator (hWm.prod MeasurableSet.univ)
  have i2 : Integrable (((Set.univ : Set (E d)) ×ˢ W).indicator (fun _ => D)) (α.prod β) :=
    (integrable_const D).indicator (MeasurableSet.univ.prod hWm)
  rw [cutVal_ker, cutVal_ker, ← integral_sub (int_ker N R D hD α β hα hβ H)
    (int_ker N R D hD α β hα hβ H'), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (i1.add i2) ?_).trans (le_of_eq ?_)
  · filter_upwards [ae_ker_le N R D hD α β hα hβ H, ae_ker_le N R D hD α β hα hβ H',
      Measure.quasiMeasurePreserving_fst.ae hα] with p h1 h2 h3
    have hD0 : 0 ≤ D := (ker_nonneg N H p).trans h1
    have hb : ‖ker N H p - ker N H' p‖ ≤ D := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ker_nonneg N H p, ker_nonneg N H' p]
    have n1 : 0 ≤ (W ×ˢ (Set.univ : Set (E d))).indicator (fun _ => D) p :=
      Set.indicator_nonneg (fun _ _ => hD0) _
    have n2 : 0 ≤ ((Set.univ : Set (E d)) ×ˢ W).indicator (fun _ => D) p :=
      Set.indicator_nonneg (fun _ _ => hD0) _
    rw [Pi.add_apply]
    by_cases c1 : p.1 ∈ W
    · rw [Set.indicator_of_mem (show p ∈ W ×ˢ (Set.univ : Set (E d)) from ⟨c1, trivial⟩)]
      linarith
    by_cases c2 : p.2 ∈ W
    · rw [Set.indicator_of_mem (show p ∈ (Set.univ : Set (E d)) ×ˢ W from ⟨trivial, c2⟩)]
      linarith
    have e1 : H.sign p.1 = H'.sign p.1 := not_not.mp c1
    have e2 : H.sign p.2 = H'.sign p.2 := not_not.mp c2
    have hiff : p ∈ Sep H ↔ p ∈ Sep H' := by
      rw [show p = (p.1, p.2) from rfl, mem_Sep_iff, mem_Sep_iff, e1, e2]
    have : ker N H p = ker N H' p := by
      unfold ker
      by_cases c : p ∈ Sep H
      · rw [Set.indicator_of_mem c, Set.indicator_of_mem (hiff.mp c)]
      · rw [Set.indicator_of_notMem c, Set.indicator_of_notMem (fun h => c (hiff.mpr h))]
    rw [this, sub_self, norm_zero]
    linarith
  · rw [integral_add' i1 i2, integral_indicator_const _ (hWm.prod MeasurableSet.univ),
      integral_indicator_const _ (MeasurableSet.univ.prod hWm)]
    rw [measureReal_prod_prod, measureReal_prod_prod, smul_eq_mul, smul_eq_mul]
    ring

end bounded

theorem cut_symm (N : Seminorm ℝ (E d)) (α β : Measure (E d)) [SFinite α] [SFinite β]
    (H : Hyp d) : cutVal N α β H = cutVal N β α H := by
  rw [cutVal_ker, cutVal_ker, ← integral_prod_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have hiff : p.swap ∈ Sep H ↔ p ∈ Sep H := by
    rw [show p.swap = (p.2, p.1) from rfl, show p = (p.1, p.2) from rfl, mem_Sep_iff, mem_Sep_iff,
      mul_comm]
  dsimp only
  unfold ker
  by_cases c : p ∈ Sep H
  · rw [Set.indicator_of_mem c, Set.indicator_of_mem (hiff.mpr c)]
    exact map_sub_rev N _ _
  · rw [Set.indicator_of_notMem c, Set.indicator_of_notMem (fun h => c (hiff.mp h))]

theorem cut_smul (N : Seminorm ℝ (E d)) (c : ENNReal) (α β : Measure (E d)) [SFinite α]
    [SFinite β] (H : Hyp d) : cutVal N (c • α) β H = c.toReal * cutVal N α β H := by
  unfold cutVal
  rw [Measure.prod_smul_left, Measure.restrict_smul, integral_smul_measure, smul_eq_mul]

/-! ### atoms and strips -/

theorem atoms_countable (μ : Measure (E d)) [IsFiniteMeasure μ] : (atoms μ).Countable := by
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := fun x : E d => {x})
    (fun x => measurableSet_singleton x) (fun a b hab => Set.disjoint_singleton.mpr hab)
  refine h.mono fun x hx => ?_
  exact pos_iff_ne_zero.mpr hx

theorem atoms_tail (μ : Measure (E d)) [IsFiniteMeasure μ] (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : Finset (E d), ↑A ⊆ atoms μ ∧ μ (atoms μ \ ↑A) ≤ ENNReal.ofReal δ := by
  classical
  rcases (atoms μ).eq_empty_or_nonempty with h | h
  · exact ⟨∅, by simp, by simp [h]⟩
  obtain ⟨f, hf⟩ := (atoms_countable μ).exists_eq_range h
  set t : ℕ → Set (E d) := fun k => atoms μ \ ↑((Finset.range k).image f) with ht
  have htm : ∀ k, MeasurableSet (t k) := fun k =>
    (atoms_countable μ).measurableSet.diff (Finset.measurableSet _)
  have hanti : Antitone t := by
    intro a b hab
    exact Set.sdiff_subset_sdiff_right (Finset.coe_subset.mpr
      (Finset.image_subset_image (Finset.range_mono hab)))
  have hinter : ⋂ k, t k = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    rw [Set.mem_iInter] at hy
    have h0 := (hy 0).1
    rw [hf] at h0
    obtain ⟨m, rfl⟩ := h0
    exact (hy (m + 1)).2 (Finset.mem_coe.mpr (Finset.mem_image_of_mem f
      (Finset.self_mem_range_succ m)))
  have hlim := tendsto_measure_iInter_atTop (μ := μ) (s := t)
    (fun k => (htm k).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at hlim
  obtain ⟨k, hk⟩ :=
    (hlim.eventually (eventually_le_nhds (ENNReal.ofReal_pos.mpr hδ))).exists
  refine ⟨(Finset.range k).image f, ?_, hk⟩
  intro y hy
  rw [Finset.coe_image] at hy
  obtain ⟨m, _, rfl⟩ := hy
  rw [hf]; exact ⟨m, rfl⟩

/-- `lemma_6_3` for a measure supported in any ball -/
theorem strip_small (hd : 1 ≤ d) (μ : Measure (E d)) [IsFiniteMeasure μ] (R : ℝ) (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂μ, ‖x‖ ≤ R) (hna : ∀ H : Hyp d, nonatomic μ H.set = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ ∀ H : Hyp d, μ (strip H s ∩ (atoms μ)ᶜ) < ENNReal.ofReal δ := by
  set L : ℝ := R + 1 with hL
  have hL0 : 0 < L := by linarith
  set g : E d → E d := fun x => L⁻¹ • x with hg
  have hgm : Measurable g := by fun_prop
  have hginj : Function.Injective g := smul_right_injective (E d) (inv_ne_zero hL0.ne')
  have hatom : g ⁻¹' atoms (μ.map g) = atoms μ := by
    ext x
    change (μ.map g) {g x} ≠ 0 ↔ μ {x} ≠ 0
    rw [Measure.map_apply hgm (measurableSet_singleton _)]
    have : g ⁻¹' {g x} = {x} := by
      ext y; exact hginj.eq_iff
    rw [this]
  have hna' : ∀ A : Set (E d), MeasurableSet A →
      nonatomic (μ.map g) A = μ (g ⁻¹' A ∩ (atoms μ)ᶜ) := by
    intro A hA
    unfold nonatomic
    have hm : MeasurableSet (atoms (μ.map g)) := (atoms_countable _).measurableSet
    rw [Measure.restrict_apply hA, Measure.map_apply hgm (hA.inter hm.compl), Set.preimage_inter,
      Set.preimage_compl, hatom]
  have hsd : ∀ (H : Hyp d) (c : ℝ) (x : E d),
      sd (⟨H.u, c / L, H.hu⟩ : Hyp d) (g x) = sd (⟨H.u, c, H.hu⟩ : Hyp d) x / L := by
    intro H c x
    unfold sd
    change (inner ℝ H.u (L⁻¹ • x) - c / L) / ‖H.u‖ = (inner ℝ H.u x - c) / ‖H.u‖ / L
    rw [real_inner_smul_right]
    ring
  have hsupp' : (μ.map g) {x : E d | ∃ i, x i ∉ Set.Icc (-1 : ℝ) 1} = 0 := by
    have hm : MeasurableSet {x : E d | ∃ i, x i ∉ Set.Icc (-1 : ℝ) 1} := by
      rw [Set.ofPred_exists]
      refine MeasurableSet.iUnion fun i => ?_
      have : Measurable (fun x : E d => x i) := by fun_prop
      exact (this measurableSet_Icc).compl
    rw [Measure.map_apply hgm hm]
    refine measure_eq_zero_iff_ae_notMem.mpr ?_
    filter_upwards [hsupp] with x hx
    rintro ⟨i, hi⟩
    apply hi
    have h1 : ‖(g x) i‖ ≤ 1 := by
      refine (PiLp.norm_apply_le (g x) i).trans ?_
      rw [hg]
      change ‖L⁻¹ • x‖ ≤ 1
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hL0.le, inv_mul_le_iff₀ hL0]
      linarith
    rwa [Real.norm_eq_abs, abs_le] at h1
  have hnaH : ∀ H : Hyp d, nonatomic (μ.map g) H.set = 0 := by
    intro H
    rw [hna' _ (measurableSet_set H)]
    set H1 : Hyp d := ⟨H.u, H.c * L, H.hu⟩ with hH1
    have : g ⁻¹' H.set = H1.set := by
      ext x
      change inner ℝ H.u (L⁻¹ • x) = H.c ↔ inner ℝ H.u x = H.c * L
      rw [real_inner_smul_right, inv_mul_eq_iff_eq_mul₀ hL0.ne', mul_comm L]
    rw [this]
    have := hna H1
    unfold nonatomic at this
    rwa [Measure.restrict_apply (measurableSet_set H1)] at this
  obtain ⟨η, hη, h⟩ := SepMeasures.lemma_6_3 d hd (μ.map g) hsupp' hnaH δ hδ
  refine ⟨L * η, mul_pos hL0 hη, fun H => ?_⟩
  set H2 : Hyp d := ⟨H.u, H.c / L, H.hu⟩ with hH2
  have hstrip : MeasurableSet (strip H2 η) :=
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  have := h H2
  rw [hna' _ hstrip] at this
  refine lt_of_le_of_lt (measure_mono (Set.inter_subset_inter_left _ ?_)) this
  intro x hx
  change Metric.infDist (g x) H2.set ≤ η
  have hx' : Metric.infDist x H.set ≤ L * η := hx
  rw [infDist_set] at hx' ⊢
  rw [hH2, hsd H H.c x, abs_div, abs_of_pos hL0, div_le_iff₀ hL0, mul_comm]
  exact hx'

/-- the properties of one of the two measures used in the estimates -/
structure Good (μ : Measure (E d)) (R δ s : ℝ) (T : Set (E d)) : Prop where
  supp : ∀ᵐ x ∂μ, ‖x‖ ≤ R
  tail : μ (atoms μ \ T) ≤ ENNReal.ofReal δ
  thin : ∀ H : Hyp d, μ (strip H s ∩ (atoms μ)ᶜ) ≤ ENNReal.ofReal δ

theorem split_bound (μ ρ : Measure (E d)) [IsFiniteMeasure μ] (hρμ : ρ ≤ μ)
    (hμ1 : μ Set.univ = 1) {R δ s : ℝ} {T : Set (E d)} (hT : MeasurableSet T)
    (G : Good μ R δ s T) (H : Hyp d) (κ : ℝ) (hκ : 0 ≤ κ) (hδ : 0 ≤ δ) (k : E d → ENNReal)
    (hk : ∀ᵐ x ∂ρ, k x ≤ 1 ∧ (x ∈ T → k x ≤ ENNReal.ofReal κ) ∧
      (x ∉ atoms μ → k x ≠ 0 → x ∈ strip H s)) :
    ∫⁻ x, k x ∂ρ ≤ ENNReal.ofReal (κ + 2 * δ) := by
  have hat : MeasurableSet (atoms μ) := (atoms_countable μ).measurableSet
  have hstrip : MeasurableSet (strip H s) :=
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const).measurableSet
  have m1 : MeasurableSet (atoms μ \ T) := hat.diff hT
  have m2 : MeasurableSet (strip H s ∩ (atoms μ)ᶜ) := hstrip.inter hat.compl
  have hle : ∀ᵐ x ∂ρ, k x ≤ ENNReal.ofReal κ + (atoms μ \ T).indicator 1 x
      + (strip H s ∩ (atoms μ)ᶜ).indicator 1 x := by
    filter_upwards [hk] with x ⟨h1, h2, h3⟩
    by_cases cT : x ∈ T
    · exact (h2 cT).trans (le_add_right (le_add_right le_rfl))
    by_cases ca : x ∈ atoms μ
    · rw [Set.indicator_of_mem (show x ∈ atoms μ \ T from ⟨ca, cT⟩), Pi.one_apply]
      exact h1.trans (le_add_right (le_add_left le_rfl))
    by_cases c0 : k x = 0
    · rw [c0]; exact zero_le
    rw [Set.indicator_of_mem (show x ∈ strip H s ∩ (atoms μ)ᶜ from ⟨h3 ca c0, ca⟩),
      Pi.one_apply]
    exact h1.trans (le_add_left le_rfl)
  refine (lintegral_mono_ae hle).trans ?_
  rw [lintegral_add_right _ (measurable_one.indicator m2),
    lintegral_add_right _ (measurable_one.indicator m1), lintegral_const,
    lintegral_indicator_one m1, lintegral_indicator_one m2, two_mul, ← add_assoc,
    ENNReal.ofReal_add (add_nonneg hκ hδ) hδ, ENNReal.ofReal_add hκ hδ]
  refine add_le_add (add_le_add ?_ ((hρμ _).trans G.tail)) ((hρμ _).trans (G.thin H))
  exact mul_le_of_le_one_right' ((hρμ _).trans hμ1.le)

/-! ### signs -/

theorem sign_pos {H : Hyp d} {y : E d} (h : 0 < sd H y) : H.sign y = 1 := by
  have : H.c < inner ℝ H.u y := (mem_pos_iff H y).mpr h
  unfold Hyp.sign; rw [if_pos this]

theorem sign_neg {H : Hyp d} {y : E d} (h : sd H y < 0) : H.sign y = -1 := by
  have : inner ℝ H.u y < H.c := (mem_neg_iff H y).mpr h
  unfold Hyp.sign; rw [if_neg (not_lt.mpr this.le), if_pos this]

theorem sign_near {H : Hyp d} {x y : E d} {r : ℝ} (h : r < |sd H x|) (hy : dist y x ≤ r) :
    H.sign y = H.sign x := by
  have e := abs_le.mp ((abs_sd_sub_le H y x).trans hy)
  have hr : 0 ≤ r := dist_nonneg.trans hy
  rcases lt_abs.mp h with c | c
  · rw [sign_pos (show 0 < sd H x by linarith),
      sign_pos (show 0 < sd H y by linarith [e.1])]
  · rw [sign_neg (show sd H x < 0 by linarith),
      sign_neg (show sd H y < 0 by linarith [e.2])]

theorem sign_ne_mul {H H' : Hyp d} {y : E d} (h : H.sign y ≠ H'.sign y) :
    H.sign y * H'.sign y ≤ 0 := by
  unfold Hyp.sign at h ⊢
  split_ifs at h ⊢ <;> first | exact absurd rfl h | norm_num

theorem sign_ne_subset (H H' : Hyp d) :
    {y | H.sign y ≠ H'.sign y} ⊆ symmDiff H.pos H'.pos ∪ (H.set ∪ H'.set) := by
  intro y hy
  by_cases h1 : y ∈ H.set
  · exact Or.inr (Or.inl h1)
  by_cases h2 : y ∈ H'.set
  · exact Or.inr (Or.inr h2)
  left
  rw [Set.mem_symmDiff, mem_pos_iff, mem_pos_iff]
  rw [mem_set_iff] at h1 h2
  rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b
  · exact absurd (by rw [sign_neg a, sign_neg b]) hy
  · exact Or.inr ⟨b, not_lt.mpr a.le⟩
  · exact Or.inl ⟨a, not_lt.mpr b.le⟩
  · exact absurd (by rw [sign_pos a, sign_pos b]) hy

/-! ### the rounding step -/

/-- moving one smoothed atom to the better side of the hyperplane -/
theorem round_step (N : Seminorm ℝ (E d)) (M R D r : ℝ) (hM : 0 ≤ M) (hD0 : 0 ≤ D)
    (hN : ∀ z : E d, N z ≤ M * ‖z‖) (hr : 0 < r) (hr1 : r ≤ 1)
    (hD : ∀ x y : E d, ‖x‖ ≤ R + 1 → ‖y‖ ≤ R + 1 → N (x - y) ≤ D)
    (α β : Measure (E d)) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : ∀ᵐ x ∂α, ‖x‖ ≤ R) (hβ : ∀ᵐ x ∂β, ‖x‖ ≤ R)
    (x0 : E d) (hx0 : ‖x0‖ ≤ R) (H H1 H2 : Hyp d)
    (hH1 : Metric.closedBall x0 r ⊆ H1.pos) (hH2 : Metric.closedBall x0 r ⊆ H2.neg)
    (w : ℝ)
    (hw : ∀ H' : Hyp d, H' = H1 ∨ H' = H2 →
      (sm r β).real {y | H.sign y ≠ H'.sign y} ≤ w ∧
      (sm r (α.restrict {x0}ᶜ)).real {y | H.sign y ≠ H'.sign y} ≤ w) :
    ∃ H' : Hyp d, (H' = H1 ∨ H' = H2) ∧
      cutVal N (sm r α) (sm r β) H - (2 * M * r + 2 * D * w) ≤
        cutVal N (sm r α) (sm r β) H' := by
  set β' := sm r β with hβ'
  haveI : IsProbabilityMeasure β' := sm_prob r β
  set U := sm r (Measure.dirac x0) with hU
  haveI : IsProbabilityMeasure U := sm_prob r _
  set α1 := α.restrict {x0}ᶜ with hα1
  set α1' := sm r α1 with hα1'
  have hdir : ∀ᵐ x ∂(Measure.dirac x0), ‖x‖ ≤ R := by
    rw [ae_dirac_eq]; exact hx0
  have hUs : ∀ᵐ x ∂U, ‖x‖ ≤ R + 1 := by
    have h : ∀ᵐ x ∂U, x ∈ Metric.closedBall (0 : E d) (R + 1) :=
      ae_iff.mpr (sm_supp r R hr.le hr1 _ hdir)
    filter_upwards [h] with x hx
    rwa [Metric.mem_closedBall, dist_zero_right] at hx
  have hsupp : ∀ ρ : Measure (E d), ∀ [IsFiniteMeasure ρ], (∀ᵐ x ∂ρ, ‖x‖ ≤ R) →
      ∀ᵐ x ∂(sm r ρ), ‖x‖ ≤ R + 1 := by
    intro ρ _ hρ
    have h : ∀ᵐ x ∂(sm r ρ), x ∈ Metric.closedBall (0 : E d) (R + 1) :=
      ae_iff.mpr (sm_supp r R hr.le hr1 ρ hρ)
    filter_upwards [h] with x hx
    rwa [Metric.mem_closedBall, dist_zero_right] at hx
  have hβs : ∀ᵐ x ∂β', ‖x‖ ≤ R + 1 := hsupp β hβ
  have hα1s : ∀ᵐ x ∂α1', ‖x‖ ≤ R + 1 := hsupp α1 (ae_restrict_of_ae hα)
  set a : ℝ := (α {x0}).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have ha1 : a ≤ 1 := measureReal_le_one
  have hdec : sm r α = (α {x0}) • U + α1' := by
    have h : α = (α {x0}) • Measure.dirac x0 + α1 := by
      rw [← Measure.restrict_singleton, hα1,
        Measure.restrict_add_restrict_compl (measurableSet_singleton x0)]
    haveI : IsFiniteMeasure ((α {x0}) • Measure.dirac x0) :=
      Measure.smul_finite _ (measure_ne_top _ _)
    conv_lhs => rw [h]
    rw [sm_add, sm_smul]
  have hcut : ∀ H' : Hyp d,
      cutVal N (sm r α) β' H' = a * cutVal N U β' H' + cutVal N α1' β' H' := by
    intro H'
    haveI : IsFiniteMeasure ((α {x0}) • U) := Measure.smul_finite _ (measure_ne_top _ _)
    rw [hdec, cut_add N (R + 1) D hD _ _ _ (Measure.ae_smul_measure hUs _) hα1s hβs, cut_smul]
  -- the smoothed atom
  set P : Hyp d → ℝ := fun H' => ∫ y in H'.neg, N (x0 - y) ∂β' with hP
  set Q : Hyp d → ℝ := fun H' => ∫ y in H'.pos, N (x0 - y) ∂β' with hQ
  set Φ : Hyp d → ℝ := fun H' => U.real H'.pos * P H' + U.real H'.neg * Q H' with hΦ
  have hUball : ∀ᵐ x ∂U, dist x x0 ≤ r := by
    have h : ∀ᵐ x ∂U, x ∈ Metric.closedBall x0 r := by
      refine ae_iff.mpr ?_
      change U (Metric.closedBall x0 r)ᶜ = 0
      rw [hU, sm_apply r _ measurableSet_closedBall.compl, lintegral_dirac]
      by_contra hc
      obtain ⟨z, hz, hz1⟩ := unif_exists hc
      apply hz
      rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hz1
    exact h
  have hint : ∀ v : E d, ‖v‖ ≤ R + 1 → Integrable (fun y => N (v - y)) β' := by
    intro v hv
    refine Integrable.of_bound
      ((seminorm_continuous N).comp (continuous_const.sub continuous_id)).aestronglyMeasurable D ?_
    filter_upwards [hβs] with y hy
    rw [Real.norm_of_nonneg (apply_nonneg N _)]
    exact hD _ _ hv hy
  have hx0' : ‖x0‖ ≤ R + 1 := by linarith
  have happ : ∀ H' : Hyp d, |cutVal N U β' H' - Φ H'| ≤ M * r := by
    intro H'
    set φ : E d → ℝ := fun x => H'.pos.indicator (fun _ => P H') x
      + H'.neg.indicator (fun _ => Q H') x with hφ
    have i1 : Integrable (H'.pos.indicator (fun _ => P H')) U :=
      (integrable_const _).indicator (measurableSet_pos H')
    have i2 : Integrable (H'.neg.indicator (fun _ => Q H')) U :=
      (integrable_const _).indicator (measurableSet_neg H')
    have hφint : ∫ x, φ x ∂U = Φ H' := by
      rw [hφ, integral_add i1 i2, integral_indicator_const _ (measurableSet_pos H'),
        integral_indicator_const _ (measurableSet_neg H')]
      rfl
    have hi := int_ker N (R + 1) D hD U β' hUs hβs H'
    rw [cutVal_ker, integral_prod _ hi, ← hφint,
      ← integral_sub (g := φ) hi.integral_prod_left (i1.add i2), ← Real.norm_eq_abs]
    have hnull : ∀ᵐ x ∂U, x ∉ H'.set :=
      measure_eq_zero_iff_ae_notMem.mp (sm_ac r hr _ (volume_hyp H'))
    refine (norm_integral_le_of_norm_le_const (C := M * r) ?_).trans
      (le_of_eq (by rw [probReal_univ, mul_one]))
    filter_upwards [hUs, hUball, hnull] with x hxs hxr hxn
    have hmain : ∀ S : Set (E d), MeasurableSet S → (∀ y, (x, y) ∈ Sep H' ↔ y ∈ S) →
        ‖(∫ y, ker N H' (x, y) ∂β') - ∫ y in S, N (x0 - y) ∂β'‖ ≤ M * r := by
      intro S hS hiff
      have : (fun y => ker N H' (x, y)) = S.indicator (fun y => N (x - y)) := by
        funext y
        unfold ker
        by_cases c : y ∈ S
        · rw [Set.indicator_of_mem c, Set.indicator_of_mem ((hiff y).mpr c)]
        · rw [Set.indicator_of_notMem c, Set.indicator_of_notMem (fun h => c ((hiff y).mp h))]
      rw [this, integral_indicator hS,
        ← integral_sub (hint x hxs).integrableOn (hint x0 hx0').integrableOn]
      refine (norm_setIntegral_le_of_norm_le_const (C := M * r) (measure_lt_top _ _)
        (fun y _ => ?_)).trans
        (mul_le_of_le_one_right (mul_nonneg hM hr.le) measureReal_le_one)
      have hdist : N (x - x0) ≤ M * r := by
        refine (hN _).trans (mul_le_mul_of_nonneg_left ?_ hM)
        rwa [← dist_eq_norm]
      rw [Real.norm_eq_abs, abs_le]
      have t1 := map_add_le_add N (x - x0) (x0 - y)
      have t2 := map_add_le_add N (x0 - x) (x - y)
      rw [sub_add_sub_cancel] at t1 t2
      rw [map_sub_rev N x0 x] at t2
      constructor <;> linarith
    have hsd : sd H' x ≠ 0 := fun c => hxn ((mem_set_iff H' x).mpr c)
    rcases lt_or_gt_of_ne hsd with c | c
    · have hneg : x ∈ H'.neg := (mem_neg_iff H' x).mpr c
      have hnpos : x ∉ H'.pos := fun h => lt_asymm c ((mem_pos_iff H' x).mp h)
      have : φ x = Q H' := by
        simp only [hφ]
        rw [Set.indicator_of_notMem hnpos, Set.indicator_of_mem hneg, zero_add]
      rw [this]
      refine hmain H'.pos (measurableSet_pos H') (fun y => ?_)
      change (x ∈ H'.pos ∧ y ∈ H'.neg) ∨ (x ∈ H'.neg ∧ y ∈ H'.pos) ↔ _
      simp [hneg, hnpos]
    · have hpos : x ∈ H'.pos := (mem_pos_iff H' x).mpr c
      have hnneg : x ∉ H'.neg := fun h => lt_asymm c ((mem_neg_iff H' x).mp h)
      have : φ x = P H' := by
        simp only [hφ]
        rw [Set.indicator_of_mem hpos, Set.indicator_of_notMem hnneg, add_zero]
      rw [this]
      refine hmain H'.neg (measurableSet_neg H') (fun y => ?_)
      change (x ∈ H'.pos ∧ y ∈ H'.neg) ∨ (x ∈ H'.neg ∧ y ∈ H'.pos) ↔ _
      simp [hpos, hnneg]
  -- change of the side integrals
  have hPQ : ∀ H' : Hyp d, H' = H1 ∨ H' = H2 → P H - D * w ≤ P H' ∧ Q H - D * w ≤ Q H' := by
    intro H' hH'
    set W : Set (E d) := {y | H.sign y ≠ H'.sign y} with hW
    have hWm : MeasurableSet W :=
      (measurableSet_eq_fun (measurable_sign H) (measurable_sign H')).compl
    have key : ∀ S S' : Set (E d), MeasurableSet S → MeasurableSet S' → (∀ y ∈ S, y ∉ W → y ∈ S') →
        (∫ y in S, N (x0 - y) ∂β') - D * w ≤ ∫ y in S', N (x0 - y) ∂β' := by
      intro S S' hS hS' hsub
      have iW : Integrable (W.indicator (fun _ => D)) β' := (integrable_const D).indicator hWm
      have h : (∫ y in S, N (x0 - y) ∂β') ≤
          (∫ y in S', N (x0 - y) ∂β') + ∫ y, W.indicator (fun _ => D) y ∂β' := by
        rw [← integral_indicator hS, ← integral_indicator hS',
          ← integral_add ((hint x0 hx0').indicator hS') iW]
        refine integral_mono_ae ((hint x0 hx0').indicator hS)
          (((hint x0 hx0').indicator hS').add iW) ?_
        filter_upwards [hβs] with y hy
        have n1 : 0 ≤ S'.indicator (fun y => N (x0 - y)) y :=
          Set.indicator_nonneg (fun _ _ => apply_nonneg N _) _
        have n2 : 0 ≤ W.indicator (fun _ => D) y := Set.indicator_nonneg (fun _ _ => hD0) _
        change S.indicator (fun y => N (x0 - y)) y ≤
          S'.indicator (fun y => N (x0 - y)) y + W.indicator (fun _ => D) y
        by_cases c : y ∈ S
        · rw [Set.indicator_of_mem c]
          by_cases cW : y ∈ W
          · rw [Set.indicator_of_mem cW]
            have := hD x0 y hx0' hy
            linarith
          · rw [Set.indicator_of_mem (hsub y c cW)]
            linarith
        · rw [Set.indicator_of_notMem c]
          linarith
      rw [integral_indicator_const _ hWm, smul_eq_mul, mul_comm] at h
      have := mul_le_mul_of_nonneg_left (hw H' hH').1 hD0
      linarith
    constructor
    · refine key _ _ (measurableSet_neg H) (measurableSet_neg H') (fun y hy hyW => ?_)
      have e : H.sign y = H'.sign y := not_not.mp hyW
      rw [sign_neg ((mem_neg_iff H y).mp hy)] at e
      refine (mem_neg_iff H' y).mpr ?_
      rcases lt_trichotomy (sd H' y) 0 with c | c | c
      · exact c
      · have hc : H'.c = inner ℝ H'.u y := ((mem_set_iff H' y).mpr c).symm
        unfold Hyp.sign at e
        rw [← hc, if_neg (lt_irrefl _)] at e
        norm_num at e
      · rw [sign_pos c] at e; norm_num at e
    · refine key _ _ (measurableSet_pos H) (measurableSet_pos H') (fun y hy hyW => ?_)
      have e : H.sign y = H'.sign y := not_not.mp hyW
      rw [sign_pos ((mem_pos_iff H y).mp hy)] at e
      refine (mem_pos_iff H' y).mpr ?_
      rcases lt_trichotomy (sd H' y) 0 with c | c | c
      · rw [sign_neg c] at e; norm_num at e
      · have hc : H'.c = inner ℝ H'.u y := ((mem_set_iff H' y).mpr c).symm
        unfold Hyp.sign at e
        rw [← hc, if_neg (lt_irrefl _)] at e
        norm_num at e
      · exact c
  have hPnn : ∀ H', 0 ≤ P H' := fun H' => integral_nonneg fun _ => apply_nonneg N _
  have hQnn : ∀ H', 0 ≤ Q H' := fun H' => integral_nonneg fun _ => apply_nonneg N _
  have hsum : U.real H.pos + U.real H.neg ≤ 1 := by
    have hdis : Disjoint H.pos H.neg := by
      rw [Set.disjoint_left]
      intro y h1 h2
      exact lt_asymm ((mem_pos_iff H y).mp h1) ((mem_neg_iff H y).mp h2)
    rw [← measureReal_union hdis (measurableSet_neg H)]
    exact measureReal_le_one
  have hΦmax : Φ H ≤ max (P H) (Q H) := by
    have m0 : 0 ≤ max (P H) (Q H) := le_max_of_le_left (hPnn H)
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (P H) (Q H))
      (measureReal_nonneg (μ := U) (s := H.pos))
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (P H) (Q H))
      (measureReal_nonneg (μ := U) (s := H.neg))
    have h3 := mul_le_mul_of_nonneg_right hsum m0
    simp only [hΦ]
    rw [add_mul, one_mul] at h3
    linarith
  have hfull : ∀ S T : Set (E d), (∀ x, dist x x0 ≤ r → x ∈ S) → Disjoint S T →
      MeasurableSet T → U.real S = 1 ∧ U.real T = 0 := by
    intro S T hS hdis hT
    have h1 : U S = 1 := by
      have : S =ᵐ[U] Set.univ := by
        refine Filter.eventuallyEq_set.mpr ?_
        filter_upwards [hUball] with x hx
        simp [hS x hx]
      rw [measure_congr this, measure_univ]
    have h2 : U T = 0 := by
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [hUball] with x hx hxT
      exact Set.disjoint_left.mp hdis (hS x hx) hxT
    simp [Measure.real, h1, h2]
  have hpn : ∀ H' : Hyp d, Disjoint H'.pos H'.neg := by
    intro H'
    rw [Set.disjoint_left]
    intro y h1 h2
    exact lt_asymm ((mem_pos_iff H' y).mp h1) ((mem_neg_iff H' y).mp h2)
  have hchoose : ∃ H' : Hyp d, (H' = H1 ∨ H' = H2) ∧ Φ H - D * w ≤ Φ H' := by
    rcases le_total (Q H) (P H) with c | c
    · refine ⟨H1, Or.inl rfl, ?_⟩
      obtain ⟨u1, u2⟩ := hfull H1.pos H1.neg (fun x hx => hH1 hx) (hpn H1) (measurableSet_neg H1)
      have : Φ H1 = P H1 := by simp only [hΦ]; rw [u1, u2]; ring
      rw [this]
      rw [max_eq_left c] at hΦmax
      linarith [(hPQ H1 (Or.inl rfl)).1]
    · refine ⟨H2, Or.inr rfl, ?_⟩
      obtain ⟨u1, u2⟩ := hfull H2.neg H2.pos (fun x hx => hH2 hx) (hpn H2).symm
        (measurableSet_pos H2)
      have : Φ H2 = Q H2 := by simp only [hΦ]; rw [u1, u2]; ring
      rw [this]
      rw [max_eq_right c] at hΦmax
      linarith [(hPQ H2 (Or.inr rfl)).2]
  obtain ⟨H', hH', hΦ'⟩ := hchoose
  refine ⟨H', hH', ?_⟩
  have hUstep : cutVal N U β' H - (2 * M * r + D * w) ≤ cutVal N U β' H' := by
    have e1 := (abs_le.mp (happ H)).2
    have e2 := (abs_le.mp (happ H')).1
    linarith
  have hrest : cutVal N α1' β' H - D * (w + (1 - a) * w) ≤ cutVal N α1' β' H' := by
    have h := (abs_le.mp (cut_diff N (R + 1) D hD α1' β' hα1s hβs H H')).2
    have hmass : α1'.real Set.univ = 1 - a := by
      have : α1' Set.univ = α {x0}ᶜ := by
        rw [hα1', sm_univ, hα1, Measure.restrict_apply_univ]
      rw [Measure.real, this]
      exact probReal_compl_eq_one_sub (μ := α) (measurableSet_singleton x0)
    have hb1 : β'.real Set.univ = 1 := probReal_univ
    rw [hmass, hb1, mul_one] at h
    have h2 : D * (α1'.real {y | H.sign y ≠ H'.sign y}
        + (1 - a) * β'.real {y | H.sign y ≠ H'.sign y}) ≤ D * (w + (1 - a) * w) :=
      mul_le_mul_of_nonneg_left (add_le_add (hw H' hH').2
        (mul_le_mul_of_nonneg_left (hw H' hH').1 (by linarith))) hD0
    linarith
  rw [hcut H, hcut H']
  have h1 := mul_le_mul_of_nonneg_left hUstep ha0
  have h2 : a * (2 * M * r) ≤ 2 * M * r :=
    mul_le_of_le_one_left (mul_nonneg (mul_nonneg zero_le_two hM) hr.le) ha1
  linear_combination h1 + hrest + h2

/-! ### comparison for a hyperplane meeting none of the balls -/

theorem unsmooth (N : Seminorm ℝ (E d)) (M R D r δ s : ℝ) (hM : 0 ≤ M) (hD0 : 0 ≤ D)
    (hN : ∀ z : E d, N z ≤ M * ‖z‖) (hr : 0 < r) (hr1 : r ≤ 1) (hrs : r ≤ s) (hδ : 0 ≤ δ)
    (hD : ∀ x y : E d, ‖x‖ ≤ R + 1 → ‖y‖ ≤ R + 1 → N (x - y) ≤ D)
    (α β : Measure (E d)) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (T : Set (E d)) (hT : MeasurableSet T) (Gα : Good α R δ s T) (Gβ : Good β R δ s T)
    (H : Hyp d) (hH : ∀ x ∈ T, r < |sd H x|) :
    cutVal N (sm r α) (sm r β) H ≤ cutVal N α β H + (2 * M * r + 4 * D * δ) := by
  set f : E d × E d → E d := fun p => p.1 + r • p.2 with hf
  have hfm : Measurable f := meas_f r
  set B : Set (E d × E d) := {p | H.sign (f p) ≠ H.sign p.1} with hB
  have hBm : MeasurableSet B :=
    (measurableSet_eq_fun ((measurable_sign H).comp hfm)
      ((measurable_sign H).comp measurable_fst)).compl
  have hbad : ∀ (ρ : Measure (E d)) [IsProbabilityMeasure ρ], Good ρ R δ s T →
      (ρ.prod (unif d)).real B ≤ 2 * δ := by
    intro ρ _ G
    have h : (ρ.prod (unif d)) B ≤ ENNReal.ofReal (0 + 2 * δ) := by
      rw [Measure.prod_apply hBm]
      refine split_bound ρ ρ le_rfl measure_univ hT G H 0 le_rfl hδ _
        (Filter.Eventually.of_forall fun x => ⟨prob_le_one, ?_, ?_⟩)
      · intro hx
        by_contra h
        have h' : unif d (Prod.mk x ⁻¹' B) ≠ 0 := fun c => h (by rw [c]; exact zero_le)
        obtain ⟨z, hz, hz1⟩ := unif_exists h'
        apply hz
        refine sign_near (hH x hx) ?_
        change dist (x + r • z) x ≤ r
        rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right hr.le hz1
      · intro _ h
        obtain ⟨z, hz, hz1⟩ := unif_exists h
        change Metric.infDist x H.set ≤ s
        rw [infDist_set]
        refine le_trans ?_ hrs
        by_contra c
        apply hz
        refine sign_near (not_le.mp c) ?_
        change dist (x + r • z) x ≤ r
        rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right hr.le hz1
    rw [zero_add] at h
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) h
  set Θ := (α.prod (unif d)).prod (β.prod (unif d)) with hΘ
  set F : (E d × E d) × (E d × E d) → ℝ := fun q => ker N H (f q.1, f q.2) with hF
  set G : (E d × E d) × (E d × E d) → ℝ := fun q => ker N H (q.1.1, q.2.1) with hG
  have hFm : Measurable F := (meas_ker N H).comp (hfm.prodMap hfm)
  have hGm : Measurable G := (meas_ker N H).comp (measurable_fst.prodMap measurable_fst)
  have e1 : cutVal N (sm r α) (sm r β) H = ∫ q, F q ∂Θ := by
    rw [cutVal_ker]
    unfold sm
    rw [Measure.map_prod_map _ _ hfm hfm,
      integral_map (hfm.prodMap hfm).aemeasurable (meas_ker N H).aestronglyMeasurable]
    rfl
  have e2 : cutVal N α β H = ∫ q, G q ∂Θ := by
    have h : α.prod β = Θ.map (Prod.map Prod.fst Prod.fst) := by
      rw [hΘ, ← Measure.map_prod_map _ _ measurable_fst measurable_fst,
        Measure.map_fst_prod, Measure.map_fst_prod]
      simp
    rw [cutVal_ker, h, integral_map (measurable_fst.prodMap measurable_fst).aemeasurable
      (meas_ker N H).aestronglyMeasurable]
    rfl
  have hae : ∀ ρ : Measure (E d), ∀ [IsProbabilityMeasure ρ], (∀ᵐ x ∂ρ, ‖x‖ ≤ R) →
      ∀ᵐ p ∂(ρ.prod (unif d)), ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ 1 := by
    intro ρ _ hρ
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hρ,
      Measure.quasiMeasurePreserving_snd.ae (unif_ae (d := d))] with p h1 h2
    exact ⟨h1, h2⟩
  have hae2 : ∀ᵐ q ∂Θ, (‖q.1.1‖ ≤ R ∧ ‖q.1.2‖ ≤ 1) ∧ (‖q.2.1‖ ≤ R ∧ ‖q.2.2‖ ≤ 1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hae α Gα.supp),
      Measure.quasiMeasurePreserving_snd.ae (hae β Gβ.supp)] with q h1 h2
    exact ⟨h1, h2⟩
  have hfr : ∀ p : E d × E d, ‖p.2‖ ≤ 1 → ‖f p - p.1‖ ≤ r := by
    intro p hp
    simp only [hf, add_sub_cancel_left]
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hp
  have hfR : ∀ p : E d × E d, ‖p.1‖ ≤ R → ‖p.2‖ ≤ 1 → ‖f p‖ ≤ R + 1 := by
    intro p h1 h2
    have := norm_le_norm_add_norm_sub' (f p) p.1
    linarith [hfr p h2]
  have hFle : ∀ᵐ q ∂Θ, F q ≤ D ∧ G q ≤ D := by
    filter_upwards [hae2] with q ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    exact ⟨(ker_le N H _).trans (hD _ _ (hfR _ a1 a2) (hfR _ b1 b2)),
      (ker_le N H _).trans (hD _ _ (by change ‖q.1.1‖ ≤ R + 1; linarith)
        (by change ‖q.2.1‖ ≤ R + 1; linarith))⟩
  have iF : Integrable F Θ := by
    refine Integrable.of_bound hFm.aestronglyMeasurable D ?_
    filter_upwards [hFle] with q hq
    rw [Real.norm_of_nonneg (ker_nonneg N H _)]
    exact hq.1
  have iG : Integrable G Θ := by
    refine Integrable.of_bound hGm.aestronglyMeasurable D ?_
    filter_upwards [hFle] with q hq
    rw [Real.norm_of_nonneg (ker_nonneg N H _)]
    exact hq.2
  have m1 : MeasurableSet (B ×ˢ (Set.univ : Set (E d × E d))) := hBm.prod MeasurableSet.univ
  have m2 : MeasurableSet ((Set.univ : Set (E d × E d)) ×ˢ B) := MeasurableSet.univ.prod hBm
  have i1 : Integrable ((B ×ˢ (Set.univ : Set (E d × E d))).indicator (fun _ => D)) Θ :=
    (integrable_const D).indicator m1
  have i2 : Integrable (((Set.univ : Set (E d × E d)) ×ˢ B).indicator (fun _ => D)) Θ :=
    (integrable_const D).indicator m2
  set Z : (E d × E d) × (E d × E d) → ℝ := fun q => 2 * M * r
    + (B ×ˢ (Set.univ : Set (E d × E d))).indicator (fun _ => D) q
    + ((Set.univ : Set (E d × E d)) ×ˢ B).indicator (fun _ => D) q with hZ
  have iZ : Integrable Z Θ := ((integrable_const _).add i1).add i2
  have hmain : ∫ q, F q ∂Θ ≤ ∫ q, (G q + Z q) ∂Θ := by
    refine integral_mono_ae iF (iG.add iZ) ?_
    filter_upwards [hae2, hFle] with q ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hq
    have n1 : 0 ≤ (B ×ˢ (Set.univ : Set (E d × E d))).indicator (fun _ => D) q :=
      Set.indicator_nonneg (fun _ _ => hD0) _
    have n2 : 0 ≤ ((Set.univ : Set (E d × E d)) ×ˢ B).indicator (fun _ => D) q :=
      Set.indicator_nonneg (fun _ _ => hD0) _
    have nG : 0 ≤ G q := ker_nonneg N H _
    have nM : 0 ≤ 2 * M * r := mul_nonneg (mul_nonneg zero_le_two hM) hr.le
    simp only [hZ]
    by_cases c1 : q.1 ∈ B
    · rw [Set.indicator_of_mem (show q ∈ B ×ˢ (Set.univ : Set (E d × E d)) from ⟨c1, trivial⟩)]
      linarith [hq.1]
    by_cases c2 : q.2 ∈ B
    · rw [Set.indicator_of_mem (show q ∈ (Set.univ : Set (E d × E d)) ×ˢ B from ⟨trivial, c2⟩)]
      linarith [hq.1]
    have s1 : H.sign (f q.1) = H.sign q.1.1 := not_not.mp c1
    have s2 : H.sign (f q.2) = H.sign q.2.1 := not_not.mp c2
    have hiff : (f q.1, f q.2) ∈ Sep H ↔ (q.1.1, q.2.1) ∈ Sep H := by
      rw [mem_Sep_iff, mem_Sep_iff, s1, s2]
    have : F q ≤ G q + 2 * M * r := by
      simp only [hF, hG]
      unfold ker
      by_cases c : (f q.1, f q.2) ∈ Sep H
      · rw [Set.indicator_of_mem c, Set.indicator_of_mem (hiff.mp c)]
        change N (f q.1 - f q.2) ≤ N (q.1.1 - q.2.1) + 2 * M * r
        have h1 : N (f q.1 - q.1.1) ≤ M * r :=
          (hN _).trans (mul_le_mul_of_nonneg_left (hfr _ a2) hM)
        have h2 : N (q.2.1 - f q.2) ≤ M * r := by
          rw [map_sub_rev]
          exact (hN _).trans (mul_le_mul_of_nonneg_left (hfr _ b2) hM)
        have e : f q.1 - f q.2 = (f q.1 - q.1.1) + (q.1.1 - q.2.1) + (q.2.1 - f q.2) := by abel
        rw [e]
        have t1 := map_add_le_add N ((f q.1 - q.1.1) + (q.1.1 - q.2.1)) (q.2.1 - f q.2)
        have t2 := map_add_le_add N (f q.1 - q.1.1) (q.1.1 - q.2.1)
        linarith
      · rw [Set.indicator_of_notMem c, Set.indicator_of_notMem (fun h => c (hiff.mpr h))]
        linarith
    linarith
  have hZint : ∫ q, Z q ∂Θ ≤ 2 * M * r + 4 * D * δ := by
    have h : ∫ q, Z q ∂Θ = 2 * M * r + D * (α.prod (unif d)).real B
        + D * (β.prod (unif d)).real B := by
      simp only [hZ]
      rw [integral_add _ i2, integral_add (integrable_const _) i1, integral_const,
        integral_indicator_const _ m1, integral_indicator_const _ m2, hΘ,
        measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ,
        probReal_univ]
      · simp only [one_smul, smul_eq_mul, mul_one, one_mul]
        ring
      · exact (integrable_const _).add i1
    have h1 := mul_le_mul_of_nonneg_left (hbad α Gα) hD0
    have h2 := mul_le_mul_of_nonneg_left (hbad β Gβ) hD0
    rw [h]
    linarith
  rw [integral_add iG iZ] at hmain
  rw [e1, e2]
  linarith

/-! ### the approximation of one pair -/

theorem approx (hd : 1 ≤ d) (N : Seminorm ℝ (E d)) (hNd : ∀ x, N x = 0 → x = 0)
    (μ ν : Measure (E d)) (hp : (μ, ν) ∈ Pb d N) (hL : 0 < totalDist N μ ν)
    (S ε : ℝ) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hS : ∀ H : Hyp d, cutVal N μ ν H ≤ S * totalDist N μ ν) :
    ∃ μ' ν' : Measure (E d), (μ', ν') ∈ Pbc d N ∧ 0 < totalDist N μ' ν' ∧
      ∀ H : Hyp d, cutVal N μ' ν' H / totalDist N μ' ν' ≤ S + ε := by
  classical
  obtain ⟨⟨⟨hμP, hνP, hμf, hνf⟩, hdisj, hgen, hnull⟩, R0, hμ0, hν0⟩ := hp
  change IsProbabilityMeasure μ at hμP
  change IsProbabilityMeasure ν at hνP
  change FiniteFirstMoment N μ at hμf
  change FiniteFirstMoment N ν at hνf
  change Disjoint (atoms μ) (atoms ν) at hdisj
  change AffGenPos d (atoms μ ∪ atoms ν) at hgen
  change ∀ H : Hyp d, nonatomic μ H.set = 0 ∧ nonatomic ν H.set = 0 at hnull
  change μ (Metric.closedBall 0 R0)ᶜ = 0 at hμ0
  change ν (Metric.closedBall 0 R0)ᶜ = 0 at hν0
  set R : ℝ := max R0 0 with hR
  have hR0 : 0 ≤ R := le_max_right _ _
  have haeR : ∀ ρ : Measure (E d), ρ (Metric.closedBall 0 R0)ᶜ = 0 → ∀ᵐ x ∂ρ, ‖x‖ ≤ R := by
    intro ρ h
    have : ∀ᵐ x ∂ρ, x ∈ Metric.closedBall (0 : E d) R0 := ae_iff.mpr h
    filter_upwards [this] with x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact hx.trans (le_max_left _ _)
  have hμs := haeR μ hμ0
  have hνs := haeR ν hν0
  obtain ⟨M, hM, hN⟩ := norm_bound N
  set D : ℝ := M * (2 * (R + 1)) with hDdef
  have hD0 : 0 ≤ D := mul_nonneg hM (by linarith)
  have hD : ∀ x y : E d, ‖x‖ ≤ R + 1 → ‖y‖ ≤ R + 1 → N (x - y) ≤ D := by
    intro x y hx hy
    refine (hN _).trans (mul_le_mul_of_nonneg_left ?_ hM)
    refine (norm_sub_le _ _).trans ?_
    linarith
  set L : ℝ := totalDist N μ ν with hLdef
  set τ : ℝ := ε * L / (4 * (d + 1)) with hτ
  have hτ0 : 0 < τ := by positivity
  set κ : ℝ := τ / (6 * (D + 1)) with hκ
  have hκ0 : 0 < κ := div_pos hτ0 (by linarith)
  set δ : ℝ := τ / (12 * (D + 1)) with hδ
  have hδ0 : 0 < δ := div_pos hτ0 (by linarith)
  have hDκ : D * κ ≤ τ / 6 := by
    have h : (D + 1) * κ = τ / 6 := by
      rw [hκ]; field_simp
    linarith [show (D + 1) * κ = D * κ + κ by ring]
  have hDδ : D * δ ≤ τ / 12 := by
    have h : (D + 1) * δ = τ / 12 := by
      rw [hδ]; field_simp
    linarith [show (D + 1) * δ = D * δ + δ by ring]
  -- heavy atoms
  obtain ⟨Aμ, hAμ, htμ⟩ := atoms_tail μ δ hδ0
  obtain ⟨Aν, hAν, htν⟩ := atoms_tail ν δ hδ0
  set A : Finset (E d) := Aμ ∪ Aν with hA
  set n := A.card with hn
  set x : Fin n → E d := fun i => (A.equivFin.symm i).1 with hx
  have hinj : Function.Injective x := fun a b h =>
    A.equivFin.symm.injective (Subtype.ext h)
  have hrange : Set.range x = ↑A := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (A.equivFin.symm i).2
    · intro hy
      exact ⟨A.equivFin ⟨y, hy⟩, by simp [hx]⟩
  have hAsub : (↑A : Set (E d)) ⊆ atoms μ ∪ atoms ν := by
    rw [hA, Finset.coe_union]
    exact Set.union_subset_union hAμ hAν
  have hgenx : AffGenPos d (Set.range x) := by
    intro t ht hc
    exact hgen t (ht.trans (hrange ▸ hAsub)) hc
  have hAR : ∀ y ∈ atoms μ ∪ atoms ν, ‖y‖ ≤ R := by
    have key : ∀ ρ : Measure (E d), (∀ᵐ z ∂ρ, ‖z‖ ≤ R) → ∀ y ∈ atoms ρ, ‖y‖ ≤ R := by
      intro ρ hρ y hy
      by_contra c
      apply hy
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [hρ] with z hz hzy
      rw [Set.mem_singleton_iff] at hzy
      exact c (hzy ▸ hz)
    rintro y (hy | hy)
    · exact key μ hμs y hy
    · exact key ν hνs y hy
  have hxA : ∀ i, x i ∈ (↑A : Set (E d)) := fun i => (A.equivFin.symm i).2
  -- thin strips
  obtain ⟨sμ, hsμ, hthinμ⟩ := strip_small hd μ R hR0 hμs (fun H => (hnull H).1) δ hδ0
  obtain ⟨sν, hsν, hthinν⟩ := strip_small hd ν R hR0 hνs (fun H => (hnull H).2) δ hδ0
  set s : ℝ := min sμ sν with hs
  have hs0 : 0 < s := lt_min hsμ hsν
  have hstrip : ∀ (H : Hyp d) (t : ℝ), s ≤ t → strip H s ⊆ strip H t := by
    intro H t h y hy
    exact le_trans (show Metric.infDist y H.set ≤ s from hy) h
  have Gμ : Good μ R δ s ↑A := by
    refine ⟨hμs, (measure_mono (Set.sdiff_subset_sdiff_right ?_)).trans htμ, fun H => ?_⟩
    · rw [hA, Finset.coe_union]; exact Set.subset_union_left
    · exact (measure_mono (Set.inter_subset_inter_left _
        (hstrip H sμ (min_le_left _ _)))).trans (hthinμ H).le
  have Gν : Good ν R δ s ↑A := by
    refine ⟨hνs, (measure_mono (Set.sdiff_subset_sdiff_right ?_)).trans htν, fun H => ?_⟩
    · rw [hA, Finset.coe_union]; exact Set.subset_union_right
    · exact (measure_mono (Set.inter_subset_inter_left _
        (hstrip H sν (min_le_right _ _)))).trans (hthinν H).le
  -- the radius
  set K : Set (E d) := Metric.closedBall 0 (R + 1) with hK
  obtain ⟨rκ, hrκ, Cκ, h64⟩ := SepMeasures.lemma_6_4 d hd n x hinj hgenx K
    Metric.isBounded_closedBall κ hκ0
  set C : ℝ := max Cκ 0 with hC
  have hC0 : 0 ≤ C := le_max_right _ _
  obtain ⟨Gc, hGc0, hGc⟩ := exists_const x hinj hgenx
  obtain ⟨r, hr, hr_κ, hr1, hrM, hrs, hrG⟩ : ∃ r : ℝ, 0 < r ∧ r < rκ ∧ r ≤ 1 ∧
      M * r ≤ τ / 6 ∧ (C + 1) * r ≤ s ∧ Gc * r < 1 := by
    set r := min (min (rκ / 2) 1) (min (min (τ / (6 * (M + 1))) (s / (C + 1))) (1 / (Gc + 1)))
      with hr
    have a1 : r ≤ rκ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have a2 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have a3 : r ≤ τ / (6 * (M + 1)) :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have a4 : r ≤ s / (C + 1) :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have a5 : r ≤ 1 / (Gc + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have r0 : 0 < r := by
      refine lt_min (lt_min (by linarith) one_pos) (lt_min (lt_min ?_ ?_) ?_)
      · exact div_pos hτ0 (by linarith)
      · exact div_pos hs0 (by linarith)
      · exact div_pos one_pos (by linarith)
    rw [le_div_iff₀ (by linarith : (0:ℝ) < 6 * (M + 1))] at a3
    rw [le_div_iff₀ (by linarith : (0:ℝ) < C + 1)] at a4
    rw [le_div_iff₀ (by linarith : (0:ℝ) < Gc + 1)] at a5
    refine ⟨r, r0, by linarith, a2, ?_, by linarith, ?_⟩
    · linarith [show r * (6 * (M + 1)) = 6 * (M * r) + 6 * r by ring]
    · linarith [show r * (Gc + 1) = Gc * r + r by ring]
  have hrs' : r ≤ s := by
    have := mul_nonneg hC0 hr.le
    linarith [show (C + 1) * r = C * r + r by ring]
  set μ' := sm r μ with hμ'
  set ν' := sm r ν with hν'
  haveI : IsProbabilityMeasure μ' := sm_prob r μ
  haveI : IsProbabilityMeasure ν' := sm_prob r ν
  have hμ'b : μ' (Metric.closedBall 0 (R + 1))ᶜ = 0 := sm_supp r R hr.le hr1 μ hμs
  have hν'b : ν' (Metric.closedBall 0 (R + 1))ᶜ = 0 := sm_supp r R hr.le hr1 ν hνs
  have hμ'f := finiteFirstMoment_of_bounded N hμ'b
  have hν'f := finiteFirstMoment_of_bounded N hν'b
  have hPbc : (μ', ν') ∈ Pbc d N :=
    mem_Pbc_of hd N hμ'f hν'f (sm_ac r hr μ) (sm_ac r hr ν) ⟨R + 1, hμ'b, hν'b⟩
  -- total distances
  have hMr : 0 ≤ M * r := mul_nonneg hM hr.le
  have hLL : |L - totalDist N μ' ν'| ≤ 2 * (M * r) := by
    have h := SepMeasures.lemma_2_6 d hd N hNd μ ν μ' ν' hμf hνf hμ'f hν'f
    have h2 := h.trans (add_le_add (W1_sm N M r hM hr.le hN μ) (W1_sm N M r hM hr.le hN ν))
    rw [← ENNReal.ofReal_add hMr hMr, ENNReal.ofReal_le_ofReal_iff (add_nonneg hMr hMr),
      ← two_mul] at h2
    exact h2
  set L' : ℝ := totalDist N μ' ν' with hL'
  have hτL : τ * (4 * (d + 1)) = ε * L := by
    rw [hτ]; field_simp
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hτsmall : 8 * τ ≤ L := by
    have h1 : ε * L ≤ 1 * L := mul_le_mul_of_nonneg_right hε1 hL.le
    have h2 : τ * 8 ≤ τ * (4 * (d + 1)) := mul_le_mul_of_nonneg_left (by linarith) hτ0.le
    linarith
  have hL'0 : 0 < L' := by
    have := (abs_le.mp hLL).2
    linarith
  -- number of balls met
  set m : Hyp d → Finset (Fin n) := fun H =>
    Finset.univ.filter (fun i => |sd H (x i)| ≤ r) with hm
  have hmmem : ∀ H i, i ∈ m H ↔ |sd H (x i)| ≤ r := fun H i => by simp [hm]
  have hmcard : ∀ H, (m H).card ≤ d := fun H =>
    card_near_le x Gc r hGc0 (fun J hJ => (hGc J (by omega)).2 hJ) hrG H (m H)
      (fun i hi => (hmmem H i).mp hi)
  -- one rounding step
  have hstep : ∀ H : Hyp d, ∀ i0 ∈ m H, ∃ H' : Hyp d, m H' ⊆ (m H).erase i0 ∧
      cutVal N μ' ν' H - τ ≤ cutVal N μ' ν' H' := by
    intro H i0 hi0
    have hmeet : (H.set ∩ Metric.closedBall (x i0) r).Nonempty :=
      (meets_iff H _ _).mpr ((hmmem H i0).mp hi0)
    obtain ⟨H1, a1, b1, c1, d1⟩ := h64 r hr hr_κ H i0 hmeet true
    obtain ⟨H2, a2, b2, c2, d2⟩ := h64 r hr hr_κ H i0 hmeet false
    have hsub : ∀ H' : Hyp d, H' = H1 ∨ H' = H2 → m H' ⊆ (m H).erase i0 := by
      intro H' hH' i hi
      have hmeet' := (meets_iff H' (x i) r).mpr ((hmmem H' i).mp hi)
      rw [Finset.mem_erase, hmmem, ← meets_iff]
      rcases hH' with rfl | rfl
      · refine ⟨fun e => ?_, a1 i hmeet'⟩
        rw [e, b1.1] at hmeet'
        exact Set.not_nonempty_empty hmeet'
      · refine ⟨fun e => ?_, a2 i hmeet'⟩
        rw [e, b2.1] at hmeet'
        exact Set.not_nonempty_empty hmeet'
    have hw : ∀ H' : Hyp d, H' = H1 ∨ H' = H2 → ∀ (ρ0 ρ : Measure (E d))
        [IsProbabilityMeasure ρ0] [IsFiniteMeasure ρ], ρ ≤ ρ0 → Good ρ0 R δ s ↑A →
        ρ {x i0} = 0 → (sm r ρ).real {y | H.sign y ≠ H'.sign y} ≤ κ + 2 * δ := by
      intro H' hH' ρ0 ρ _ _ hρle G hρx
      have hc : ∀ i, i ≠ i0 → volume (Metric.closedBall (x i) r ∩ symmDiff H.pos H'.pos) /
          volume (Metric.closedBall (x i) r) < ENNReal.ofReal κ := by
        rcases hH' with rfl | rfl
        exacts [c1, c2]
      have hdd : ∀ y ∈ K, H.sign y * H'.sign y ≤ 0 → Metric.infDist y H.set ≤ Cκ * r := by
        rcases hH' with rfl | rfl
        exacts [d1, d2]
      set W : Set (E d) := {y | H.sign y ≠ H'.sign y} with hW
      have hWm : MeasurableSet W :=
        (measurableSet_eq_fun (measurable_sign H) (measurable_sign H')).compl
      have h : sm r ρ W ≤ ENNReal.ofReal (κ + 2 * δ) := by
        rw [sm_apply r ρ hWm]
        refine split_bound ρ0 ρ hρle measure_univ A.measurableSet G H κ hκ0.le hδ0.le _ ?_
        have hne : ∀ᵐ z ∂ρ, z ≠ x i0 := measure_eq_zero_iff_ae_notMem.mp hρx
        have hρs : ∀ᵐ z ∂ρ, ‖z‖ ≤ R := ae_mono hρle G.supp
        filter_upwards [hne, hρs] with z hz hzR
        refine ⟨prob_le_one, ?_, ?_⟩
        · intro hzA
          rw [← hrange] at hzA
          obtain ⟨i, rfl⟩ := hzA
          have hii : i ≠ i0 := fun e => hz (by rw [e])
          rw [unif_shift _ r hr]
          refine le_trans (ENNReal.div_le_div_right ?_ _) (hc i hii).le
          have hnull0 : volume (H.set ∪ H'.set) = 0 :=
            measure_union_null (volume_hyp H) (volume_hyp H')
          calc volume (Metric.closedBall (x i) r ∩ W)
              ≤ volume ((Metric.closedBall (x i) r ∩ symmDiff H.pos H'.pos) ∪
                  (H.set ∪ H'.set)) := by
                refine measure_mono fun y hy => ?_
                rcases sign_ne_subset H H' hy.2 with h | h
                · exact Or.inl ⟨hy.1, h⟩
                · exact Or.inr h
            _ ≤ volume (Metric.closedBall (x i) r ∩ symmDiff H.pos H'.pos) +
                  volume (H.set ∪ H'.set) := measure_union_le _ _
            _ = _ := by rw [hnull0, add_zero]
        · intro _ h0
          obtain ⟨w, hw, hw1⟩ := unif_exists h0
          have hrw : ‖r • w‖ ≤ r := by
            rw [norm_smul, Real.norm_of_nonneg hr.le]
            exact mul_le_of_le_one_right hr.le hw1
          have hyK : z + r • w ∈ K := by
            rw [hK, Metric.mem_closedBall, dist_zero_right]
            exact (norm_add_le _ _).trans (by linarith)
          have h1 := hdd _ hyK (sign_ne_mul hw)
          have h2 : Metric.infDist (z + r • w) H.set ≤ C * r :=
            h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)
          have h3 := Metric.infDist_le_infDist_add_dist (s := H.set) (x := z) (y := z + r • w)
          rw [dist_self_add_right] at h3
          change Metric.infDist z H.set ≤ s
          linarith [show (C + 1) * r = C * r + r by ring]
      exact ENNReal.toReal_le_of_le_ofReal (by linarith) h
    have hb1 : Metric.closedBall (x i0) r ⊆ H1.pos := by simpa using b1.2
    have hb2 : Metric.closedBall (x i0) r ⊆ H2.neg := by simpa using b2.2
    have hx0R : ‖x i0‖ ≤ R := hAR _ (hAsub (hxA i0))
    have herr : 2 * M * r + 2 * D * (κ + 2 * δ) ≤ τ := by
      linarith [show 2 * D * (κ + 2 * δ) = 2 * (D * κ) + 4 * (D * δ) by ring]
    have hres : ∀ (α : Measure (E d)) [IsFiniteMeasure α], α.restrict {x i0}ᶜ {x i0} = 0 := by
      intro α _
      rw [Measure.restrict_apply (measurableSet_singleton _), Set.inter_compl_self, measure_empty]
    rcases hAsub (hxA i0) with hat | hat
    · have hνx : ν {x i0} = 0 := by
        by_contra c
        exact Set.disjoint_left.mp hdisj hat c
      obtain ⟨H', hH', h⟩ := round_step N M R D r hM hD0 hN hr hr1 hD μ ν hμs hνs (x i0) hx0R
        H H1 H2 hb1 hb2 (κ + 2 * δ) (fun H' hH' =>
          ⟨hw H' hH' ν ν le_rfl Gν hνx,
            hw H' hH' μ _ Measure.restrict_le_self Gμ (hres μ)⟩)
      refine ⟨H', hsub H' hH', ?_⟩
      rw [hμ', hν']
      linarith
    · have hμx : μ {x i0} = 0 := by
        by_contra c
        exact Set.disjoint_left.mp hdisj c hat
      obtain ⟨H', hH', h⟩ := round_step N M R D r hM hD0 hN hr hr1 hD ν μ hνs hμs (x i0) hx0R
        H H1 H2 hb1 hb2 (κ + 2 * δ) (fun H' hH' =>
          ⟨hw H' hH' μ μ le_rfl Gμ hμx,
            hw H' hH' ν _ Measure.restrict_le_self Gν (hres ν)⟩)
      refine ⟨H', hsub H' hH', ?_⟩
      rw [hμ', hν', cut_symm N (sm r μ), cut_symm N (sm r μ)]
      linarith
  -- iterate
  have hiter : ∀ (k : ℕ) (H : Hyp d), (m H).card ≤ k → ∃ H0 : Hyp d, m H0 = ∅ ∧
      cutVal N μ' ν' H - k * τ ≤ cutVal N μ' ν' H0 := by
    intro k
    induction k with
    | zero =>
      intro H h
      exact ⟨H, Finset.card_eq_zero.mp (by omega), by simp⟩
    | succ k ih =>
      intro H h
      rcases (m H).eq_empty_or_nonempty with he | ⟨i0, hi0⟩
      · refine ⟨H, he, ?_⟩
        have : (0:ℝ) ≤ ((k+1 : ℕ) : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτ0.le
        linarith
      · obtain ⟨H', hsub, h1⟩ := hstep H i0 hi0
        have hc : (m H').card ≤ k := by
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hi0] at this
          omega
        obtain ⟨H0, h0, h2⟩ := ih H' hc
        refine ⟨H0, h0, ?_⟩
        push_cast
        linarith [show ((k:ℝ) + 1) * τ = k * τ + τ by ring]
  refine ⟨μ', ν', hPbc, hL'0, fun H => ?_⟩
  rw [← hL', div_le_iff₀ hL'0]
  obtain ⟨H0, h0, h1⟩ := hiter d H (hmcard H)
  have hfar : ∀ y ∈ (↑A : Set (E d)), r < |sd H0 y| := by
    intro y hy
    rw [← hrange] at hy
    obtain ⟨i, rfl⟩ := hy
    by_contra c
    have : i ∈ m H0 := (hmmem H0 i).mpr (not_lt.mp c)
    rw [h0] at this
    simp at this
  have h2 := unsmooth N M R D r δ s hM hD0 hN hr hr1 hrs' hδ0.le hD μ ν ↑A A.measurableSet
    Gμ Gν H0 hfar
  rw [← hμ', ← hν'] at h2
  have h3 := hS H0
  have hSε : 0 ≤ S + ε := by linarith
  have h4 : (S + ε) * (L - 2 * (M * r)) ≤ (S + ε) * L' :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hLL).2]) hSε
  have h5 : (S + ε) * (M * r) ≤ 2 * (M * r) := mul_le_mul_of_nonneg_right (by linarith) hMr
  have h6 : (d:ℝ) * τ + 3 * τ ≤ ε * L := by
    have : 0 ≤ (3 * (d:ℝ) + 1) * τ := mul_nonneg (by linarith) hτ0.le
    linarith [show τ * (4 * ((d:ℝ) + 1)) = (d:ℝ) * τ + 3 * τ + (3 * (d:ℝ) + 1) * τ by ring]
  linarith [show (S + ε) * (L - 2 * (M * r)) = S * L + ε * L - 2 * ((S + ε) * (M * r)) by ring,
    show 4 * D * δ = 4 * (D * δ) by ring, show 2 * M * r = 2 * (M * r) by ring]

end SepMeasures.Dev.L62

namespace SepMeasures

open SepMeasures.Dev.Common SepMeasures.Dev.L62

theorem chk_lemma_6_2 (d : ℕ) (hd : 1 ≤ d) (N : Seminorm ℝ (E d)) (hN : ∀ x, N x = 0 → x = 0) :
    cutRatio N (Pbc d N) ≤ cutRatio N (Pb d N) := by
  obtain ⟨p0, hp0, hL0⟩ := Pbc_nonempty hd N hN
  haveI : Nonempty {p : Measure (E d) × Measure (E d) // p ∈ Pb d N ∧ 0 < totalDist N p.1 p.2} :=
    ⟨⟨p0, hp0.1, hL0⟩⟩
  haveI := hyp_nonempty hd
  conv_rhs => unfold cutRatio
  refine le_ciInf fun q => ?_
  obtain ⟨⟨μ, ν⟩, hq, hL⟩ := q
  change _ ≤ ⨆ H : Hyp d, cutVal N μ ν H / totalDist N μ ν
  change 0 < totalDist N μ ν at hL
  set S : ℝ := ⨆ H : Hyp d, cutVal N μ ν H / totalDist N μ ν with hSdef
  have hPf := hq.1.1
  haveI : IsProbabilityMeasure μ := hPf.1
  haveI : IsProbabilityMeasure ν := hPf.2.1
  have hμf : FiniteFirstMoment N μ := hPf.2.2.1
  have hνf : FiniteFirstMoment N ν := hPf.2.2.2
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun H =>
    div_nonneg (cutVal_nonneg _ _ _ _) (totalDist_nonneg _ _ _)
  have hS1 : S ≤ 1 := ciSup_le fun H =>
    div_le_one_of_le₀ (cutVal_le_totalDist N hμf hνf H) (totalDist_nonneg N μ ν)
  have hS : ∀ H : Hyp d, cutVal N μ ν H ≤ S * totalDist N μ ν := by
    intro H
    rw [← div_le_iff₀ hL]
    exact le_ciSup (bddAbove_ratio N hμf hνf) H
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨μ', ν', hmem, hL', h⟩ := approx hd N hN μ ν hq hL S (min ε 1) hS0 hS1
    (lt_min hε one_pos) (min_le_right _ _) hS
  have hle : cutRatio N (Pbc d N) ≤ ⨆ H : Hyp d, cutVal N μ' ν' H / totalDist N μ' ν' := by
    unfold cutRatio
    refine ciInf_le ⟨0, ?_⟩ (⟨(μ', ν'), hmem, hL'⟩ :
      {p : Measure (E d) × Measure (E d) // p ∈ Pbc d N ∧ 0 < totalDist N p.1 p.2})
    rintro _ ⟨t, rfl⟩
    exact Real.iSup_nonneg fun H => div_nonneg (cutVal_nonneg _ _ _ _) (totalDist_nonneg _ _ _)
  refine hle.trans ((ciSup_le h).trans ?_)
  have := min_le_left ε 1
  linarith

end SepMeasures
end

theorem solution : type_of% @SepMeasures.chk_lemma_6_2 := @SepMeasures.chk_lemma_6_2
