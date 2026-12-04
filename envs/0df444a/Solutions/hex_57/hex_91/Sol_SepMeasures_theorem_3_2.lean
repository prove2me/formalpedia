-- Prove2me | solution 1 for SepMeasures.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:01:17.969028+00:00
-- url     : https://prove2.me/submissions/dc160023-4208-40e0-ab6b-fa8424f4d143

import Mathlib
import Definitions.hex_8d.hex_f5.Def_SepMeasures_CutValue
import Definitions.hex_0a.hex_75.Def_SepMeasures_Families
import Definitions.hex_9b.hex_4a.Def_SepMeasures_Bisects
import Theorems.hex_ee.hex_b6.Thm_SepMeasures_lemma_2_3
import Theorems.hex_25.hex_55.Thm_SepMeasures_lemma_6_1
import Theorems.hex_6e.hex_02.Thm_SepMeasures_lemma_6_2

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

theorem sign_cases {H : Hyp d} {x : E d} (h : x ∉ H.set) : H.sign x = 1 ∨ H.sign x = -1 := by
  unfold Hyp.sign
  have : inner ℝ H.u x ≠ H.c := h
  rcases lt_or_gt_of_ne this with h1 | h1
  · right; rw [if_neg (by linarith), if_pos h1]
  · left; rw [if_pos h1]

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

namespace SepMeasures.Dev.T32

open SepMeasures.Dev.Common SepMeasures.Dev.Bis

variable {d : ℕ}

def sg (b : Bool) : ℝ := if b then 1 else -1

theorem sg_not (b : Bool) : sg (!b) = - sg b := by cases b <;> simp [sg]

theorem sg_cases (b : Bool) : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]

theorem key_ineq (P Q R t1 t2 t3 : ℝ) (h1 : t1 = 1 ∨ t1 = -1) (h2 : t2 = 1 ∨ t2 = -1)
    (h3 : t3 = 1 ∨ t3 = -1) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (a1 : R ≤ P + Q) (a2 : P - Q ≤ R)
    (a3 : Q - P ≤ R) :
    R * (-(t3 + t1 * t2) / 2) ≤
      ((1 - t1) / 2 + (1 - t2) / 2 + (1 - t3) / 2 - 1) * P +
      ((1 + t1) / 2 + (1 + t2) / 2 + (1 - t3) / 2 - 1) * Q := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    norm_num <;> linarith

noncomputable def ind (H : Hyp d) (p : E d × E d) : ℝ := (Sep H).indicator (fun _ => (1:ℝ)) p

theorem ind_eq (H : Hyp d) {x y : E d} (hx : x ∉ H.set) (hy : y ∉ H.set) (s : ℝ)
    (hs : s = 1 ∨ s = -1) (hxs : H.sign x = s) : ind H (x, y) = (1 - s * H.sign y) / 2 := by
  have hm := mem_Sep_iff H x y
  rw [hxs] at hm
  unfold ind
  classical
  rw [Set.indicator_apply]
  simp only [hm]
  rcases sign_cases hy with h | h <;> rcases hs with rfl | rfl <;> rw [h] <;> norm_num

theorem measurable_ind (H : Hyp d) : Measurable (ind H) :=
  measurable_const.indicator (measurableSet_Sep H)

theorem abs_ind (H : Hyp d) (p : E d × E d) : 0 ≤ ind H p ∧ ind H p ≤ 1 := by
  unfold ind
  by_cases h : p ∈ Sep H <;> simp [h]

theorem main (N : Seminorm ℝ (E d)) (μ ν : Measure (E d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμm : FiniteFirstMoment N μ) (hνm : FiniteFirstMoment N ν)
    (H₁ H₂ H₃ : Hyp d)
    (nμ₁ : μ H₁.set = 0) (nμ₂ : μ H₂.set = 0) (nμ₃ : μ H₃.set = 0)
    (nν₁ : ν H₁.set = 0) (nν₂ : ν H₂.set = 0) (nν₃ : ν H₃.set = 0)
    (e1 : ∫ x, H₁.sign x ∂μ = 0) (e2 : ∫ x, H₂.sign x ∂μ = 0)
    (e13 : ∫ x, H₁.sign x * H₃.sign x ∂μ = 0) (e23 : ∫ x, H₂.sign x * H₃.sign x ∂μ = 0)
    (f3 : ∫ x, H₃.sign x ∂ν = 0) (f12 : ∫ x, H₁.sign x * H₂.sign x ∂ν = 0) :
    totalDist N μ ν ≤ cutVal N μ ν H₁ + cutVal N μ ν H₂ + cutVal N μ ν H₃ := by
  set f : E d × E d → ℝ := fun p => N (p.1 - p.2) with hf
  have hfi : Integrable f (μ.prod ν) := integrable_dist N hμm hνm
  have hfm : Measurable f :=
    ((seminorm_continuous N).comp (continuous_fst.sub continuous_snd)).measurable
  set F : E d × E d → ℝ := fun p => (ind H₁ p + ind H₂ p + ind H₃ p - 1) * f p with hF
  have hFm : Measurable F :=
    ((((measurable_ind H₁).add (measurable_ind H₂)).add (measurable_ind H₃)).sub
      measurable_const).mul hfm
  have hFb : ∀ p, ‖F p‖ ≤ 2 * f p := by
    intro p
    have h1 := abs_ind H₁ p
    have h2 := abs_ind H₂ p
    have h3 := abs_ind H₃ p
    have h0 : 0 ≤ f p := apply_nonneg N _
    rw [hF, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
    refine mul_le_mul_of_nonneg_right ?_ h0
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hFi : Integrable F (μ.prod ν) :=
    (hfi.const_mul 2).mono' hFm.aestronglyMeasurable (Filter.Eventually.of_forall hFb)
  have hcut : ∀ H : Hyp d, ∫ p, ind H p * f p ∂(μ.prod ν) = cutVal N μ ν H := by
    intro H
    unfold cutVal
    rw [← integral_indicator (measurableSet_Sep H)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    by_cases h : p ∈ Sep H <;> simp [ind, h, hf]
  have hci : ∀ H : Hyp d, Integrable (fun p => ind H p * f p) (μ.prod ν) := by
    intro H
    refine hfi.mono' ((measurable_ind H).mul hfm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    have h := abs_ind H p
    have h0 : 0 ≤ f p := apply_nonneg N _
    rw [Real.norm_of_nonneg (mul_nonneg h.1 h0)]
    exact mul_le_of_le_one_left h0 h.2
  have hFint : ∫ p, F p ∂(μ.prod ν) =
      cutVal N μ ν H₁ + cutVal N μ ν H₂ + cutVal N μ ν H₃ - totalDist N μ ν := by
    have : F = fun p => ind H₁ p * f p + ind H₂ p * f p + ind H₃ p * f p - f p := by
      funext p; simp only [hF]; ring
    have h12 : Integrable (fun p => ind H₁ p * f p + ind H₂ p * f p) (μ.prod ν) :=
      (hci H₁).add (hci H₂)
    have h123 : Integrable (fun p => ind H₁ p * f p + ind H₂ p * f p + ind H₃ p * f p)
        (μ.prod ν) := h12.add (hci H₃)
    rw [this, integral_sub h123 hfi, integral_add h12 (hci H₃), integral_add (hci H₁) (hci H₂),
      hcut, hcut, hcut]
    rfl
  suffices h : 0 ≤ ∫ p, F p ∂(μ.prod ν) by rw [hFint] at h; linarith
  rw [integral_prod F hFi]
  set g : E d → ℝ := fun x => ∫ y, F (x, y) ∂ν with hg
  have hgi : Integrable g μ := hFi.integral_prod_left
  have hFx : ∀ x : E d, Integrable (fun y => F (x, y)) ν := by
    intro x
    have hfx : Integrable (fun y => f (x, y)) ν := by
      refine ((integrable_const (N x)).add (integrable_norm N hνm)).mono'
        (hfm.comp measurable_prodMk_left).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (show 0 ≤ f (x, y) from apply_nonneg N _)]
      exact map_sub_le_add N x y
    exact (hfx.const_mul 2).mono' (hFm.comp measurable_prodMk_left).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hFb (x, y))
  set C : Bool → Bool → Bool → Set (E d) := fun a b c =>
    {x | H₁.sign x = sg a ∧ H₂.sign x = sg b ∧ H₃.sign x = sg c} with hC
  have hCm : ∀ a b c, MeasurableSet (C a b c) := fun a b c =>
    (measurableSet_eq_fun (measurable_sign H₁) measurable_const).inter
      ((measurableSet_eq_fun (measurable_sign H₂) measurable_const).inter
        (measurableSet_eq_fun (measurable_sign H₃) measurable_const))
  have hnotin : ∀ (m : Measure (E d)) (H : Hyp d), m H.set = 0 → ∀ᵐ x ∂m, x ∉ H.set :=
    fun m H h => measure_eq_zero_iff_ae_notMem.mp h
  have haeμ : ∀ᵐ x ∂μ, x ∉ H₁.set ∧ x ∉ H₂.set ∧ x ∉ H₃.set := by
    filter_upwards [hnotin μ H₁ nμ₁, hnotin μ H₂ nμ₂, hnotin μ H₃ nμ₃] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have haeν : ∀ᵐ x ∂ν, x ∉ H₁.set ∧ x ∉ H₂.set ∧ x ∉ H₃.set := by
    filter_upwards [hnotin ν H₁ nν₁, hnotin ν H₂ nν₂, hnotin ν H₃ nν₃] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have i1 := integrable_sign μ H₁
  have i2 := integrable_sign μ H₂
  have i3 := integrable_sign μ H₃
  have imul : ∀ (m : Measure (E d)) [IsFiniteMeasure m] (H K : Hyp d),
      Integrable (fun x => H.sign x * K.sign x) m := by
    intro m _ H K
    refine Integrable.of_bound ((measurable_sign H).mul (measurable_sign K)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_one₀ (by simpa using abs_sign_le H x) (norm_nonneg _) (by simpa using abs_sign_le K x)
  -- the two paired cells have equal mass
  have hmass : ∀ a b c, μ.real (C a b c) = μ.real (C (!a) (!b) c) := by
    intro a b c
    have hind : ∀ a b c, ∀ᵐ x ∂μ, (C a b c).indicator (fun _ => (1:ℝ)) x =
        (1 + sg a * H₁.sign x) * (1 + sg b * H₂.sign x) * (1 + sg c * H₃.sign x) / 8 := by
      intro a b c
      filter_upwards [haeμ] with x hx
      have h1 := sign_cases hx.1
      have h2 := sign_cases hx.2.1
      have h3 := sign_cases hx.2.2
      by_cases hm : x ∈ C a b c
      · rw [Set.indicator_of_mem hm]
        obtain ⟨m1, m2, m3⟩ := hm
        rw [m1, m2, m3]
        rcases sg_cases a with ha | ha <;> rcases sg_cases b with hb | hb <;>
          rcases sg_cases c with hc | hc <;> rw [ha, hb, hc] <;> norm_num
      · rw [Set.indicator_of_notMem hm]
        simp only [hC, Set.mem_setOf_eq] at hm
        rcases sg_cases a with ha | ha <;> rcases sg_cases b with hb | hb <;>
          rcases sg_cases c with hc | hc <;> rcases h1 with h1 | h1 <;>
          rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
          simp only [ha, hb, hc, h1, h2, h3] at hm ⊢ <;>
          first
          | (exfalso; exact hm ⟨trivial, trivial, trivial⟩)
          | norm_num
    have hreal : ∀ a b c, μ.real (C a b c) =
        ∫ x, (1 + sg a * H₁.sign x) * (1 + sg b * H₂.sign x) * (1 + sg c * H₃.sign x) / 8 ∂μ := by
      intro a b c
      rw [← integral_congr_ae (hind a b c), integral_indicator_const _ (hCm a b c)]
      simp
    have hint : ∀ a b c, Integrable (fun x => (C a b c).indicator (fun _ => (1:ℝ)) x) μ :=
      fun a b c => (integrable_const _).indicator (hCm a b c)
    have h0 : ∫ x, ((1 + sg a * H₁.sign x) * (1 + sg b * H₂.sign x) * (1 + sg c * H₃.sign x) / 8
        - (1 + sg (!a) * H₁.sign x) * (1 + sg (!b) * H₂.sign x) * (1 + sg c * H₃.sign x) / 8) ∂μ
        = 0 := by
      have e : (fun x => (1 + sg a * H₁.sign x) * (1 + sg b * H₂.sign x) * (1 + sg c * H₃.sign x) / 8
          - (1 + sg (!a) * H₁.sign x) * (1 + sg (!b) * H₂.sign x) * (1 + sg c * H₃.sign x) / 8)
          = fun x => (sg a / 4) * H₁.sign x + (sg b / 4) * H₂.sign x
            + (sg a * sg c / 4) * (H₁.sign x * H₃.sign x)
            + (sg b * sg c / 4) * (H₂.sign x * H₃.sign x) := by
        funext x; rw [sg_not, sg_not]; ring
      have j1 : Integrable (fun x => (sg a / 4) * H₁.sign x) μ := i1.const_mul _
      have j2 : Integrable (fun x => (sg b / 4) * H₂.sign x) μ := i2.const_mul _
      have j3 : Integrable (fun x => (sg a * sg c / 4) * (H₁.sign x * H₃.sign x)) μ :=
        (imul μ H₁ H₃).const_mul _
      have j4 : Integrable (fun x => (sg b * sg c / 4) * (H₂.sign x * H₃.sign x)) μ :=
        (imul μ H₂ H₃).const_mul _
      have j12 : Integrable (fun x => (sg a / 4) * H₁.sign x + (sg b / 4) * H₂.sign x) μ := j1.add j2
      have j123 : Integrable (fun x => (sg a / 4) * H₁.sign x + (sg b / 4) * H₂.sign x
          + (sg a * sg c / 4) * (H₁.sign x * H₃.sign x)) μ := j12.add j3
      rw [e, integral_add j123 j4, integral_add j12 j3, integral_add j1 j2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        e1, e2, e13, e23]
      ring
    rw [integral_sub, ← hreal, ← hreal] at h0
    · linarith
    · exact (hint a b c).congr (hind a b c)
    · exact (hint _ _ c).congr (hind _ _ c)
  -- pointwise inequality on paired cells
  have hpt : ∀ a b c, ∀ x ∈ C a b c, ∀ x' ∈ C (!a) (!b) c, 0 ≤ g x + g x' := by
    intro a b c x hx x' hx'
    have xn : ∀ (H : Hyp d) (z : E d) (s : Bool), H.sign z = sg s → z ∉ H.set := by
      intro H z s h hz
      have h0 : H.sign z = 0 := by
        have : inner ℝ H.u z = H.c := hz
        unfold Hyp.sign
        rw [this, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
      rw [h0] at h
      rcases sg_cases s with hs | hs <;> rw [hs] at h <;> norm_num at h
    have hlow : ∫ y, N (x - x') * (-(sg c * H₃.sign y + sg a * sg b * (H₁.sign y * H₂.sign y)) / 2) ∂ν
        = 0 := by
      have e : (fun y => N (x - x') * (-(sg c * H₃.sign y
            + sg a * sg b * (H₁.sign y * H₂.sign y)) / 2))
          = fun y => (-(N (x - x')) * sg c / 2) * H₃.sign y
            + (-(N (x - x')) * (sg a * sg b) / 2) * (H₁.sign y * H₂.sign y) := by
        funext y; ring
      rw [e, integral_add ((integrable_sign ν H₃).const_mul _) ((imul ν H₁ H₂).const_mul _),
        integral_const_mul, integral_const_mul, f3, f12]
      ring
    change 0 ≤ (∫ y, F (x, y) ∂ν) + ∫ y, F (x', y) ∂ν
    rw [← integral_add (hFx x) (hFx x'), ← hlow]
    refine integral_mono_ae ?_ ((hFx x).add (hFx x')) ?_
    · exact ((((integrable_sign ν H₃).const_mul _).add ((imul ν H₁ H₂).const_mul _)).neg.div_const
        2).const_mul _
    filter_upwards [haeν] with y hy
    have hsa := sg_cases a
    have hsb := sg_cases b
    have hsc := sg_cases c
    have hsna := sg_cases (!a)
    have hsnb := sg_cases (!b)
    have A1 := ind_eq H₁ (xn H₁ x a hx.1) hy.1 _ hsa hx.1
    have A2 := ind_eq H₂ (xn H₂ x b hx.2.1) hy.2.1 _ hsb hx.2.1
    have A3 := ind_eq H₃ (xn H₃ x c hx.2.2) hy.2.2 _ hsc hx.2.2
    have B1 := ind_eq H₁ (xn H₁ x' _ hx'.1) hy.1 _ hsna hx'.1
    have B2 := ind_eq H₂ (xn H₂ x' _ hx'.2.1) hy.2.1 _ hsnb hx'.2.1
    have B3 := ind_eq H₃ (xn H₃ x' c hx'.2.2) hy.2.2 _ hsc hx'.2.2
    rw [sg_not] at B1 B2
    have t : ∀ (s v : ℝ), (s = 1 ∨ s = -1) → (v = 1 ∨ v = -1) → s * v = 1 ∨ s * v = -1 := by
      rintro s v (rfl | rfl) (rfl | rfl) <;> norm_num
    have k := key_ineq (N (x - y)) (N (x' - y)) (N (x - x')) (sg a * H₁.sign y)
      (sg b * H₂.sign y) (sg c * H₃.sign y) (t _ _ hsa (sign_cases hy.1))
      (t _ _ hsb (sign_cases hy.2.1)) (t _ _ hsc (sign_cases hy.2.2))
      (apply_nonneg N _) (apply_nonneg N _)
      (by
        have := map_add_le_add N (x - y) (y - x')
        rw [sub_add_sub_cancel] at this
        rwa [map_sub_rev N y x'] at this)
      (by
        have := map_add_le_add N (x - x') (x' - y)
        rw [sub_add_sub_cancel] at this
        linarith)
      (by
        have := map_add_le_add N (x' - x) (x - y)
        rw [sub_add_sub_cancel, map_sub_rev N x' x] at this
        linarith)
    change _ ≤ F (x, y) + F (x', y)
    simp only [hF, hf]
    rw [A1, A2, A3, B1, B2, B3]
    have e1' : (1 - -sg a * H₁.sign y) / 2 = (1 + sg a * H₁.sign y) / 2 := by ring
    have e2' : (1 - -sg b * H₂.sign y) / 2 = (1 + sg b * H₂.sign y) / 2 := by ring
    rw [e1', e2']
    refine le_trans (le_of_eq ?_) k
    ring
  -- integrate over the paired cells
  have hpair : ∀ a b c, 0 ≤ (∫ x in C a b c, g x ∂μ) + ∫ x in C (!a) (!b) c, g x ∂μ := by
    intro a b c
    set A := C a b c with hA
    set B := C (!a) (!b) c with hB
    have hm : μ.real A = μ.real B := hmass a b c
    by_cases h0 : μ.real A = 0
    · have hA0 : μ A = 0 := by
        rwa [measureReal_eq_zero_iff] at h0
      have hB0 : μ B = 0 := by
        rw [hm, measureReal_eq_zero_iff] at h0; exact h0
      rw [setIntegral_measure_zero _ hA0, setIntegral_measure_zero _ hB0, add_zero]
    have hpos : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    have h1 : ∀ x ∈ A, 0 ≤ μ.real B * g x + ∫ x' in B, g x' ∂μ := by
      intro x hx
      have : 0 ≤ ∫ x' in B, (g x + g x') ∂μ :=
        setIntegral_nonneg (hCm _ _ _) fun x' hx' => hpt a b c x hx x' hx'
      rwa [integral_add (integrable_const _) hgi.integrableOn, setIntegral_const,
        smul_eq_mul] at this
    have h2 : 0 ≤ ∫ x in A, (μ.real B * g x + ∫ x' in B, g x' ∂μ) ∂μ :=
      setIntegral_nonneg (hCm _ _ _) h1
    rw [integral_add (hgi.integrableOn.const_mul _) (integrable_const _), setIntegral_const,
      integral_const_mul, smul_eq_mul, ← hm, ← mul_add] at h2
    exact nonneg_of_mul_nonneg_right h2 hpos
  -- sum over all cells
  have hsum : ∫ x, g x ∂μ = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∫ x in C a b c, g x ∂μ := by
    have hae : g =ᵐ[μ] fun x => ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, (C a b c).indicator g x := by
      filter_upwards [haeμ] with x hx
      have ex : ∀ (H : Hyp d), x ∉ H.set → ∃ s : Bool, ∀ t : Bool, H.sign x = sg t ↔ t = s := by
        intro H h
        rcases sign_cases h with h | h
        · exact ⟨true, fun t => by cases t <;> norm_num [h, sg]⟩
        · exact ⟨false, fun t => by cases t <;> norm_num [h, sg]⟩
      obtain ⟨a0, h1⟩ := ex H₁ hx.1
      obtain ⟨b0, h2⟩ := ex H₂ hx.2.1
      obtain ⟨c0, h3⟩ := ex H₃ hx.2.2
      have : ∀ a b c, (C a b c).indicator g x =
          if a = a0 then (if b = b0 then (if c = c0 then g x else 0) else 0) else 0 := by
        intro a b c
        have hm : x ∈ C a b c ↔ a = a0 ∧ b = b0 ∧ c = c0 := by
          simp only [hC, Set.mem_setOf_eq, h1, h2, h3]
        rw [Set.indicator_apply]
        simp only [hm, ite_and]
      simp [this, Finset.sum_ite_eq']
    have hii : ∀ a b c, Integrable ((C a b c).indicator g) μ := fun a b c => hgi.indicator (hCm a b c)
    rw [integral_congr_ae hae, integral_finsetSum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [integral_finsetSum _ fun c _ => hii a b c]
        exact Finset.sum_congr rfl fun c _ => integral_indicator (hCm a b c)
      · exact fun b _ => integrable_finsetSum _ fun c _ => hii a b c
    · exact fun a _ => integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hii a b c
  have p1 := hpair true true true
  have p2 := hpair true true false
  have p3 := hpair true false true
  have p4 := hpair true false false
  simp only [Bool.not_true, Bool.not_false] at p1 p2 p3 p4
  rw [hsum]
  simp only [Fintype.sum_bool]
  linarith

end SepMeasures.Dev.T32

namespace SepMeasures

open SepMeasures.Dev.Common SepMeasures.Dev.Bis SepMeasures.Dev.T32 in
theorem chk_theorem_3_2 (d : ℕ) (hd : 3 ≤ d) (N : Seminorm ℝ (E d)) (hN : ∀ x, N x = 0 → x = 0) :
    (1 / 3 : ℝ) ≤ cutRatio N (P d N) := by
  have hd1 : 1 ≤ d := by omega
  refine le_trans ?_ (le_trans (lemma_6_2 d hd1 N hN) (lemma_6_1 d hd1 N hN))
  obtain ⟨p0, hp0, hL0⟩ := Pbc_nonempty hd1 N hN
  haveI : Nonempty {p : Measure (E d) × Measure (E d) // p ∈ Pbc d N ∧ 0 < totalDist N p.1 p.2} :=
    ⟨⟨p0, hp0, hL0⟩⟩
  unfold cutRatio
  refine le_ciInf ?_
  rintro ⟨⟨μ, ν⟩, hp, hL⟩
  obtain ⟨⟨⟨⟨hμp, hνp, hμm, hνm⟩, -, -, -⟩, R, hμR, hνR⟩, hμac, hνac⟩ := hp
  dsimp only at hμp hνp hμm hνm hμR hνR hμac hνac hL ⊢
  have gμ := good_toSigned hμac hμR
  have gν := good_toSigned hνac hνR
  -- H₁ bisects μ
  have ex1 : ∃ H : Hyp d, Bisects μ.toSignedMeasure H := by
    obtain ⟨H, h⟩ := lemma_2_3 d 1 (by omega) one_pos ![μ.toSignedMeasure]
      (fun i => by fin_cases i; exact gμ.1) (fun i => by fin_cases i; exact gμ.2)
      (fun A hA => pos_toSigned μ A hA) (ne_toSigned μ)
    exact ⟨H, h 0⟩
  obtain ⟨H₁, h1⟩ := ex1
  have ex2 : ∃ H : Hyp d, Bisects μ.toSignedMeasure H ∧ Bisects (ν.withDensityᵥ H₁.sign) H := by
    have g := good_dens hνac hνR H₁
    obtain ⟨H, h⟩ := lemma_2_3 d 2 (by omega) two_pos ![μ.toSignedMeasure, ν.withDensityᵥ H₁.sign]
      (fun i => by fin_cases i; exacts [gμ.1, g.1]) (fun i => by fin_cases i; exacts [gμ.2, g.2])
      (fun A hA => pos_toSigned μ A hA) (ne_toSigned μ)
    exact ⟨H, h 0, h 1⟩
  obtain ⟨H₂, h2, h2'⟩ := ex2
  have ex3 : ∃ H : Hyp d, Bisects ν.toSignedMeasure H ∧ Bisects (μ.withDensityᵥ H₁.sign) H ∧
      Bisects (μ.withDensityᵥ H₂.sign) H := by
    have g1 := good_dens hμac hμR H₁
    have g2 := good_dens hμac hμR H₂
    obtain ⟨H, h⟩ := lemma_2_3 d 3 hd three_pos
      ![ν.toSignedMeasure, μ.withDensityᵥ H₁.sign, μ.withDensityᵥ H₂.sign]
      (fun i => by fin_cases i; exacts [gν.1, g1.1, g2.1])
      (fun i => by fin_cases i; exacts [gν.2, g1.2, g2.2])
      (fun A hA => pos_toSigned ν A hA) (ne_toSigned ν)
    exact ⟨H, h 0, h 1, h 2⟩
  obtain ⟨H₃, h3, h31, h32⟩ := ex3
  have e13 : ∫ x, H₁.sign x * H₃.sign x ∂μ = 0 := by
    rw [← bis_dens μ H₁ H₃ h31]; simp only [mul_comm]
  have e23 : ∫ x, H₂.sign x * H₃.sign x ∂μ = 0 := by
    rw [← bis_dens μ H₂ H₃ h32]; simp only [mul_comm]
  have f12 : ∫ x, H₁.sign x * H₂.sign x ∂ν = 0 := by
    rw [← bis_dens ν H₁ H₂ h2']; simp only [mul_comm]
  have key := main N μ ν hμm hνm H₁ H₂ H₃
    (hμac (volume_hyp H₁)) (hμac (volume_hyp H₂)) (hμac (volume_hyp H₃))
    (hνac (volume_hyp H₁)) (hνac (volume_hyp H₂)) (hνac (volume_hyp H₃))
    (bis_toSigned μ H₁ h1) (bis_toSigned μ H₂ h2) e13 e23 (bis_toSigned ν H₃ h3) f12
  exact third_of_sum N hμm hνm H₁ H₂ H₃ hL key

end SepMeasures
end

theorem solution : type_of% @SepMeasures.chk_theorem_3_2 := @SepMeasures.chk_theorem_3_2
