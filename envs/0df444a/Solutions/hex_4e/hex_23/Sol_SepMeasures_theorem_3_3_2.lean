-- Prove2me | solution 2 for SepMeasures.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:17:11.582991+00:00
-- url     : https://prove2.me/submissions/048cb69f-7f9c-40a3-bc24-1c2d5b070c2a

import Mathlib
import Definitions.hex_8d.hex_f5.Def_SepMeasures_CutValue
import Definitions.hex_0a.hex_75.Def_SepMeasures_Families
import Definitions.hex_9b.hex_4a.Def_SepMeasures_Bisects
import Theorems.hex_ee.hex_b6.Thm_SepMeasures_lemma_2_3
import Theorems.hex_25.hex_55.Thm_SepMeasures_lemma_6_1
import Theorems.hex_6e.hex_02.Thm_SepMeasures_lemma_6_2
import Theorems.hex_b1.hex_a2.Thm_SepMeasures_eq_8
import Theorems.hex_53.hex_a2.Thm_SepMeasures_pinelis_planar_norm_representation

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

theorem abs_sign_le (H : Hyp d) (x : E d) : |H.sign x| ≤ 1 := by
  unfold Hyp.sign; split_ifs <;> simp

theorem integrable_sign (μ : Measure (E d)) [IsFiniteMeasure μ] (H : Hyp d) :
    Integrable H.sign μ :=
  Integrable.of_bound (measurable_sign H).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by simpa using abs_sign_le H x)

theorem integral_sign (μ : Measure (E d)) [IsFiniteMeasure μ] (H : Hyp d) :
    ∫ x, H.sign x ∂μ = μ.real H.pos - μ.real H.neg := by
  rw [sign_eq_indicator]
  rw [integral_sub, integral_indicator_const _ (measurableSet_pos H),
    integral_indicator_const _ (measurableSet_neg H)]
  · simp
  · exact (integrable_const _).indicator (measurableSet_pos H)
  · exact (integrable_const _).indicator (measurableSet_neg H)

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

namespace SepMeasures.Dev.Bis

open SepMeasures.Dev.Common

variable {d : ℕ}

/-- Absolutely continuous and compactly supported. -/
def Good (s : SignedMeasure (E d)) : Prop :=
  (s ≪ᵥ (volume : Measure (E d)).toENNRealVectorMeasure) ∧
    ∃ K : Set (E d), IsCompact K ∧ ∀ A, MeasurableSet A → A ⊆ Kᶜ → s A = 0

theorem good_toSigned {m : Measure (E d)} [IsFiniteMeasure m] (hm : m ≪ volume) {R : ℝ}
    (hR : m (Metric.closedBall 0 R)ᶜ = 0) : Good m.toSignedMeasure := by
  refine ⟨VectorMeasure.AbsolutelyContinuous.mk fun A hA h => ?_,
    Metric.closedBall 0 R, isCompact_closedBall _ _, fun A hA hsub => ?_⟩
  · rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at h
    rw [Measure.toSignedMeasure_apply_measurable hA, measureReal_def, hm h]; rfl
  · rw [Measure.toSignedMeasure_apply_measurable hA, measureReal_def, measure_mono_null hsub hR]; rfl

theorem good_dens {m : Measure (E d)} [IsFiniteMeasure m] (hm : m ≪ volume) {R : ℝ}
    (hR : m (Metric.closedBall 0 R)ᶜ = 0) (H : Hyp d) : Good (m.withDensityᵥ H.sign) := by
  refine ⟨VectorMeasure.AbsolutelyContinuous.mk fun A hA h => ?_,
    Metric.closedBall 0 R, isCompact_closedBall _ _, fun A hA hsub => ?_⟩
  · rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at h
    rw [withDensityᵥ_apply (integrable_sign m H) hA, setIntegral_measure_zero _ (hm h)]
  · rw [withDensityᵥ_apply (integrable_sign m H) hA,
      setIntegral_measure_zero _ (measure_mono_null hsub hR)]

theorem pos_toSigned (m : Measure (E d)) [IsFiniteMeasure m] (A : Set (E d)) (hA : MeasurableSet A) :
    0 ≤ m.toSignedMeasure A := by
  rw [Measure.toSignedMeasure_apply_measurable hA]; exact measureReal_nonneg

theorem ne_toSigned (m : Measure (E d)) [IsProbabilityMeasure m] : m.toSignedMeasure ≠ 0 := by
  intro h
  have := congrArg (fun s : SignedMeasure (E d) => s Set.univ) h
  simp [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ] at this

theorem bis_toSigned (m : Measure (E d)) [IsFiniteMeasure m] (K : Hyp d)
    (h : Bisects m.toSignedMeasure K) : ∫ x, K.sign x ∂m = 0 := by
  unfold Bisects at h
  rw [Measure.toSignedMeasure_apply_measurable (measurableSet_pos K),
    Measure.toSignedMeasure_apply_measurable (measurableSet_neg K)] at h
  rw [integral_sign, h, sub_self]

theorem bis_dens (m : Measure (E d)) [IsFiniteMeasure m] (H K : Hyp d)
    (h : Bisects (m.withDensityᵥ H.sign) K) : ∫ x, K.sign x * H.sign x ∂m = 0 := by
  unfold Bisects at h
  rw [withDensityᵥ_apply (integrable_sign m H) (measurableSet_pos K),
    withDensityᵥ_apply (integrable_sign m H) (measurableSet_neg K)] at h
  have e : (fun x => K.sign x * H.sign x) =
      fun x => K.pos.indicator H.sign x - K.neg.indicator H.sign x := by
    funext x
    rw [sign_eq_indicator K]
    by_cases h1 : x ∈ K.pos <;> by_cases h2 : x ∈ K.neg <;> simp [h1, h2, sub_mul]
  rw [e, integral_sub ((integrable_sign m H).indicator (measurableSet_pos K))
    ((integrable_sign m H).indicator (measurableSet_neg K)),
    integral_indicator (measurableSet_pos K), integral_indicator (measurableSet_neg K), h, sub_self]

theorem third_of_sum (N : Seminorm ℝ (E d)) {μ ν : Measure (E d)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : FiniteFirstMoment N μ) (hν : FiniteFirstMoment N ν) (H₁ H₂ H₃ : Hyp d)
    (hL : 0 < totalDist N μ ν)
    (h : totalDist N μ ν ≤ cutVal N μ ν H₁ + cutVal N μ ν H₂ + cutVal N μ ν H₃) :
    (1 / 3 : ℝ) ≤ ⨆ H : Hyp d, cutVal N μ ν H / totalDist N μ ν := by
  have hb := bddAbove_ratio (d := d) N hμ hν
  have h1 := le_ciSup hb H₁
  have h2 := le_ciSup hb H₂
  have h3 := le_ciSup hb H₃
  have : (1:ℝ) ≤ cutVal N μ ν H₁ / totalDist N μ ν + cutVal N μ ν H₂ / totalDist N μ ν
      + cutVal N μ ν H₃ / totalDist N μ ν := by
    rw [← add_div, ← add_div, le_div_iff₀ hL, one_mul]; exact h
  linarith

end SepMeasures.Dev.Bis
end

section
set_option autoImplicit false

open MeasureTheory

namespace SepMeasures.Dev.T33

open SepMeasures.Dev.Common SepMeasures.Dev.Bis

/-- pairs strictly separated by the line `a · x = t` -/
def W : Set ((E 2 × ℝ) × (E 2 × E 2)) :=
  {q | (inner ℝ q.1.1 q.2.1 - q.1.2) * (inner ℝ q.1.1 q.2.2 - q.1.2) < 0}

theorem measurableSet_W : MeasurableSet W := by
  refine (isOpen_lt ?_ continuous_const).measurableSet
  fun_prop

def Wsec (a : E 2) (t : ℝ) : Set (E 2 × E 2) := Prod.mk (a, t) ⁻¹' W

theorem measurableSet_Wsec (a : E 2) (t : ℝ) : MeasurableSet (Wsec a t) :=
  measurable_prodMk_left measurableSet_W

theorem Wsec_eq_Sep (a : E 2) (t : ℝ) (ha : a ≠ 0) : Wsec a t = Sep (⟨a, t, ha⟩ : Hyp 2) := by
  ext ⟨x, y⟩
  change (inner ℝ a x - t) * (inner ℝ a y - t) < 0 ↔
    (t < inner ℝ a x ∧ inner ℝ a y < t) ∨ (inner ℝ a x < t ∧ t < inner ℝ a y)
  rw [mul_neg_iff]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · left; constructor <;> linarith
  · right; constructor <;> linarith
  · left; constructor <;> linarith
  · right; constructor <;> linarith

theorem vol_between (u v : ℝ) : volume {t : ℝ | (u - t) * (v - t) < 0} = ENNReal.ofReal |u - v| := by
  have : {t : ℝ | (u - t) * (v - t) < 0} = Set.Ioo (min u v) (max u v) := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, mul_neg_iff, min_lt_iff, lt_max_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inr (by linarith), Or.inl (by linarith)⟩
      · exact ⟨Or.inl (by linarith), Or.inr (by linarith)⟩
    · rintro ⟨h1 | h1, h2 | h2⟩
      · linarith
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · linarith
  rw [this, Real.volume_Ioo, max_sub_min_eq_abs, abs_sub_comm]

/-- Crofton-type identity: the `ρ ⊗ dt`-integral of the separated mass is the cut value. -/
theorem crofton (N : Seminorm ℝ (E 2)) (ρ : Measure (E 2)) [IsFiniteMeasure ρ]
    (hρ : ∀ z : E 2, ENNReal.ofReal (N z) = ∫⁻ a, ENNReal.ofReal |inner ℝ a z| ∂ρ)
    (m : Measure (E 2 × E 2)) [IsFiniteMeasure m] :
    ∫⁻ a, ∫⁻ t, m (Wsec a t) ∂volume ∂ρ = ∫⁻ p, ENNReal.ofReal (N (p.1 - p.2)) ∂m := by
  have hind : Measurable fun q : (E 2 × ℝ) × (E 2 × E 2) => W.indicator (fun _ => (1:ENNReal)) q :=
    measurable_const.indicator measurableSet_W
  have h1 : ∀ a t, m (Wsec a t) = ∫⁻ p, W.indicator (fun _ => (1:ENNReal)) ((a, t), p) ∂m := by
    intro a t
    rw [show (fun p => W.indicator (fun _ => (1:ENNReal)) ((a, t), p)) =
      (Wsec a t).indicator (fun _ => 1) from rfl, lintegral_indicator_const (measurableSet_Wsec a t),
      one_mul]
  simp_rw [h1]
  have h2 : ∀ a : E 2, ∫⁻ t, ∫⁻ p, W.indicator (fun _ => (1:ENNReal)) ((a, t), p) ∂m
      = ∫⁻ p, ENNReal.ofReal |inner ℝ a (p.1 - p.2)| ∂m := by
    intro a
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun p => ?_
      have : (fun t => W.indicator (fun _ => (1:ENNReal)) ((a, t), p)) =
          {t : ℝ | (inner ℝ a p.1 - t) * (inner ℝ a p.2 - t) < 0}.indicator (fun _ => 1) := rfl
      have hs : MeasurableSet {t : ℝ | (inner ℝ a p.1 - t) * (inner ℝ a p.2 - t) < 0} :=
        (isOpen_lt (by fun_prop) continuous_const).measurableSet
      rw [this, lintegral_indicator_const hs, one_mul, vol_between, inner_sub_right]
    · exact (hind.comp ((measurable_prodMk_left.comp measurable_fst).prodMk measurable_snd)).aemeasurable
  simp_rw [h2]
  rw [lintegral_lintegral_swap]
  · exact lintegral_congr fun p => (hρ _).symm
  · exact ((by fun_prop : Continuous fun q : E 2 × (E 2 × E 2) =>
      |inner ℝ q.1 (q.2.1 - q.2.2)|).measurable.ennreal_ofReal).aemeasurable

set_option maxHeartbeats 800000 in
theorem main (N : Seminorm ℝ (E 2)) (hN : ∀ x, N x = 0 → x = 0) (μ ν : Measure (E 2))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμm : FiniteFirstMoment N μ) (hνm : FiniteFirstMoment N ν)
    (hμac : μ ≪ volume) (hνac : ν ≪ volume)
    (H₁ H₂ H₃ : Hyp 2)
    (bμ₁ : ∫ x, H₁.sign x ∂μ = 0) (bμ₂ : ∫ x, H₂.sign x ∂μ = 0)
    (bμ₁₃ : ∫ x, H₁.sign x * H₃.sign x ∂μ = 0)
    (bν₁ : ∫ y, H₁.sign y ∂ν = 0) (bν₃ : ∫ y, H₃.sign y ∂ν = 0)
    (bν₁₂ : ∫ y, H₁.sign y * H₂.sign y ∂ν = 0) :
    totalDist N μ ν ≤ cutVal N μ ν H₁ + cutVal N μ ν H₂ + cutVal N μ ν H₃ := by
  obtain ⟨ρ, hρf, hρ0, hρ⟩ := pinelis_planar_norm_representation N hN
  obtain ⟨m, hm⟩ : ∃ m : Measure (E 2 × E 2), m = μ.prod ν := ⟨_, rfl⟩
  haveI : IsFiniteMeasure m := by rw [hm]; infer_instance
  have hae : ∀ᵐ a ∂ρ, a ≠ 0 := measure_eq_zero_iff_ae_notMem.mp hρ0
  have key : ∀ a : E 2, a ≠ 0 → ∀ t : ℝ, m (Wsec a t) ≤
      (m.restrict (Sep H₁)) (Wsec a t) + (m.restrict (Sep H₂)) (Wsec a t)
        + (m.restrict (Sep H₃)) (Wsec a t) := by
    intro a ha t
    set K : Hyp 2 := ⟨a, t, ha⟩ with hK
    have h := (eq_8 μ ν H₁ H₂ H₃ K
      (hμac (volume_hyp H₁)) (hμac (volume_hyp H₂)) (hμac (volume_hyp H₃)) (hμac (volume_hyp K))
      (hνac (volume_hyp H₁)) (hνac (volume_hyp H₂)) (hνac (volume_hyp H₃)) (hνac (volume_hyp K))
      bμ₁ bμ₂ bμ₁₃ bν₁ bν₃ bν₁₂).2
    rw [Wsec_eq_Sep a t ha, ← hK, Measure.restrict_apply (measurableSet_Sep K),
      Measure.restrict_apply (measurableSet_Sep K), Measure.restrict_apply (measurableSet_Sep K)]
    rw [← hm] at h
    have e : ∀ A : Set (E 2 × E 2), m A = ENNReal.ofReal (m.real A) := fun A =>
      (ofReal_measureReal (measure_ne_top _ _)).symm
    rw [e (Sep K), e (Sep K ∩ Sep H₁), e (Sep K ∩ Sep H₂), e (Sep K ∩ Sep H₃),
      ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
      ← ENNReal.ofReal_add (add_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal h
  have meas : ∀ (m' : Measure (E 2 × E 2)) [IsFiniteMeasure m'],
      Measurable fun q : E 2 × ℝ => m' (Wsec q.1 q.2) := by
    intro m' _
    have h : Measurable fun q : E 2 × ℝ => m' (Prod.mk q ⁻¹' W) :=
      measurable_measure_prodMk_left measurableSet_W
    exact h
  have meas1 : ∀ (m' : Measure (E 2 × E 2)) [IsFiniteMeasure m'] (a : E 2),
      Measurable fun t : ℝ => m' (Wsec a t) := by
    intro m' _ a
    exact Measurable.comp (g := fun q : E 2 × ℝ => m' (Wsec q.1 q.2)) (f := fun t : ℝ => (a, t))
      (meas m') measurable_prodMk_left
  have meas2 : ∀ (m' : Measure (E 2 × E 2)) [IsFiniteMeasure m'],
      Measurable fun a : E 2 => ∫⁻ t, m' (Wsec a t) ∂volume := by
    intro m' _
    exact Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
      (f := fun q : E 2 × ℝ => m' (Wsec q.1 q.2)) (meas m')
  set m1 := m.restrict (Sep H₁) with hm1
  set m2 := m.restrict (Sep H₂) with hm2
  set m3 := m.restrict (Sep H₃) with hm3
  have hsum : ∀ (m' m'' : Measure (E 2 × E 2)) [IsFiniteMeasure m'] [IsFiniteMeasure m''],
      ∫⁻ a, ∫⁻ t, (m' (Wsec a t) + m'' (Wsec a t)) ∂volume ∂ρ
        = (∫⁻ a, ∫⁻ t, m' (Wsec a t) ∂volume ∂ρ) + ∫⁻ a, ∫⁻ t, m'' (Wsec a t) ∂volume ∂ρ := by
    intro m' m'' _ _
    rw [← lintegral_add_left (meas2 m')]
    exact lintegral_congr fun a => lintegral_add_left (meas1 m' a) _
  have hsum3 : ∫⁻ a, ∫⁻ t, (m1 (Wsec a t) + m2 (Wsec a t) + m3 (Wsec a t)) ∂volume ∂ρ
      = (∫⁻ a, ∫⁻ t, m1 (Wsec a t) ∂volume ∂ρ) + (∫⁻ a, ∫⁻ t, m2 (Wsec a t) ∂volume ∂ρ)
        + ∫⁻ a, ∫⁻ t, m3 (Wsec a t) ∂volume ∂ρ := by
    rw [← hsum m1 m2]
    have h12 : Measurable fun a : E 2 => ∫⁻ t, (m1 (Wsec a t) + m2 (Wsec a t)) ∂volume :=
      Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
        (f := fun q : E 2 × ℝ => m1 (Wsec q.1 q.2) + m2 (Wsec q.1 q.2)) ((meas m1).add (meas m2))
    rw [← lintegral_add_left h12]
    exact lintegral_congr fun a =>
      lintegral_add_left ((meas1 m1 a).add (meas1 m2 a)) (fun t => m3 (Wsec a t))
  have hle : ∫⁻ a, ∫⁻ t, m (Wsec a t) ∂volume ∂ρ ≤
      (∫⁻ a, ∫⁻ t, m1 (Wsec a t) ∂volume ∂ρ) + (∫⁻ a, ∫⁻ t, m2 (Wsec a t) ∂volume ∂ρ)
        + ∫⁻ a, ∫⁻ t, m3 (Wsec a t) ∂volume ∂ρ := by
    rw [← hsum3]
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with a ha
    exact lintegral_mono fun t => key a ha t
  rw [crofton N ρ hρ m, crofton N ρ hρ m1, crofton N ρ hρ m2, crofton N ρ hρ m3] at hle
  have hfi : Integrable (fun p : E 2 × E 2 => N (p.1 - p.2)) m := by rw [hm]; exact integrable_dist N hμm hνm
  have hnn : ∀ (m' : Measure (E 2 × E 2)), 0 ≤ᵐ[m'] fun p : E 2 × E 2 => N (p.1 - p.2) :=
    fun m' => Filter.Eventually.of_forall fun p => apply_nonneg N _
  have tot : ENNReal.ofReal (totalDist N μ ν) = ∫⁻ p, ENNReal.ofReal (N (p.1 - p.2)) ∂m :=
    by unfold totalDist; rw [← hm]; exact ofReal_integral_eq_lintegral_ofReal hfi (hnn _)
  have cut : ∀ H : Hyp 2, ENNReal.ofReal (cutVal N μ ν H)
      = ∫⁻ p, ENNReal.ofReal (N (p.1 - p.2)) ∂(m.restrict (Sep H)) := fun H => by
    unfold cutVal; rw [← hm]; exact ofReal_integral_eq_lintegral_ofReal hfi.restrict (hnn _)
  rw [← tot, ← cut, ← cut, ← cut, ← ENNReal.ofReal_add (cutVal_nonneg _ _ _ _) (cutVal_nonneg _ _ _ _),
    ← ENNReal.ofReal_add (add_nonneg (cutVal_nonneg _ _ _ _) (cutVal_nonneg _ _ _ _))
      (cutVal_nonneg _ _ _ _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg (cutVal_nonneg _ _ _ _)
    (cutVal_nonneg _ _ _ _)) (cutVal_nonneg _ _ _ _))).mp hle

end SepMeasures.Dev.T33

namespace SepMeasures

open SepMeasures.Dev.Common SepMeasures.Dev.Bis SepMeasures.Dev.T33 in
theorem chk_theorem_3_3 (N : Seminorm ℝ (E 2)) (hN : ∀ x, N x = 0 → x = 0) :
    (1 / 3 : ℝ) ≤ cutRatio N (P 2 N) := by
  have hd1 : 1 ≤ 2 := by omega
  refine le_trans ?_ (le_trans (lemma_6_2 2 hd1 N hN) (lemma_6_1 2 hd1 N hN))
  obtain ⟨p0, hp0, hL0⟩ := Pbc_nonempty hd1 N hN
  haveI : Nonempty {p : Measure (E 2) × Measure (E 2) // p ∈ Pbc 2 N ∧ 0 < totalDist N p.1 p.2} :=
    ⟨⟨p0, hp0, hL0⟩⟩
  unfold cutRatio
  refine le_ciInf ?_
  rintro ⟨⟨μ, ν⟩, hp, hL⟩
  obtain ⟨⟨⟨⟨hμp, hνp, hμm, hνm⟩, -, -, -⟩, R, hμR, hνR⟩, hμac, hνac⟩ := hp
  dsimp only at hμp hνp hμm hνm hμR hνR hμac hνac hL ⊢
  have gμ := good_toSigned hμac hμR
  have gν := good_toSigned hνac hνR
  have ex1 : ∃ H : Hyp 2, Bisects μ.toSignedMeasure H ∧ Bisects ν.toSignedMeasure H := by
    obtain ⟨H, h⟩ := lemma_2_3 2 2 le_rfl two_pos ![μ.toSignedMeasure, ν.toSignedMeasure]
      (fun i => by fin_cases i; exacts [gμ.1, gν.1]) (fun i => by fin_cases i; exacts [gμ.2, gν.2])
      (fun A hA => pos_toSigned μ A hA) (ne_toSigned μ)
    exact ⟨H, h 0, h 1⟩
  obtain ⟨H₁, h1, h1'⟩ := ex1
  have ex2 : ∃ H : Hyp 2, Bisects μ.toSignedMeasure H ∧ Bisects (ν.withDensityᵥ H₁.sign) H := by
    have g := good_dens hνac hνR H₁
    obtain ⟨H, h⟩ := lemma_2_3 2 2 le_rfl two_pos ![μ.toSignedMeasure, ν.withDensityᵥ H₁.sign]
      (fun i => by fin_cases i; exacts [gμ.1, g.1]) (fun i => by fin_cases i; exacts [gμ.2, g.2])
      (fun A hA => pos_toSigned μ A hA) (ne_toSigned μ)
    exact ⟨H, h 0, h 1⟩
  obtain ⟨H₂, h2, h2'⟩ := ex2
  have ex3 : ∃ H : Hyp 2, Bisects ν.toSignedMeasure H ∧ Bisects (μ.withDensityᵥ H₁.sign) H := by
    have g := good_dens hμac hμR H₁
    obtain ⟨H, h⟩ := lemma_2_3 2 2 le_rfl two_pos ![ν.toSignedMeasure, μ.withDensityᵥ H₁.sign]
      (fun i => by fin_cases i; exacts [gν.1, g.1]) (fun i => by fin_cases i; exacts [gν.2, g.2])
      (fun A hA => pos_toSigned ν A hA) (ne_toSigned ν)
    exact ⟨H, h 0, h 1⟩
  obtain ⟨H₃, h3, h31⟩ := ex3
  have e13 : ∫ x, H₁.sign x * H₃.sign x ∂μ = 0 := by
    rw [← bis_dens μ H₁ H₃ h31]; simp only [mul_comm]
  have f12 : ∫ x, H₁.sign x * H₂.sign x ∂ν = 0 := by
    rw [← bis_dens ν H₁ H₂ h2']; simp only [mul_comm]
  have key := main N hN μ ν hμm hνm hμac hνac H₁ H₂ H₃ (bis_toSigned μ H₁ h1)
    (bis_toSigned μ H₂ h2) e13 (bis_toSigned ν H₁ h1') (bis_toSigned ν H₃ h3) f12
  exact third_of_sum N hμm hνm H₁ H₂ H₃ hL key

end SepMeasures
end

theorem solution : type_of% @SepMeasures.chk_theorem_3_3 := @SepMeasures.chk_theorem_3_3
