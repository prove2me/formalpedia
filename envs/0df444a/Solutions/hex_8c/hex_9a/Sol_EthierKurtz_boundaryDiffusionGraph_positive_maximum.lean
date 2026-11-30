-- Prove2me | solution 1 for EthierKurtz.boundaryDiffusionGraph_positive_maximum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:37:14.886363+00:00
-- url     : https://prove2.me/submissions/93e27da0-396e-4e7c-a4ed-9f2edb14797d

import Theorems.hex_50.hex_61.Thm_EthierKurtz_boundaryDiffusionGraph_reflect
import Definitions.hex_fe.hex_73.Def_EthierKurtz_diffusionBoundaryTests
import Definitions.hex_85.hex_86.Def_EthierKurtz_boundaryDiffusionGraph


open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace EKAux

open EthierKurtz

/-- the open real interior -/
def JJ (r₀ r₁ : EReal) : Set ℝ := {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁}

/-- one-sided endpoint filter -/
noncomputable def FF (r₀ r₁ e : EReal) : Filter ℝ :=
  Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] e)

instance FF_countablyGenerated (r₀ r₁ e : EReal) : (FF r₀ r₁ e).IsCountablyGenerated := by
  unfold FF; infer_instance

lemma isOpen_JJ (r₀ r₁ : EReal) : IsOpen (JJ r₀ r₁) :=
  (isOpen_Ioo (a := r₀) (b := r₁)).preimage continuous_coe_real_ereal

lemma JJ_mem_FF (r₀ r₁ e : EReal) : JJ r₀ r₁ ∈ FF r₀ r₁ e :=
  Filter.preimage_mem_comap self_mem_nhdsWithin

lemma uIcc_subset_JJ {r₀ r₁ : EReal} {x y : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁) :
    Set.uIcc x y ⊆ JJ r₀ r₁ := by
  intro z hz
  rcases Set.mem_uIcc.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨lt_of_lt_of_le hx.1 (EReal.coe_le_coe_iff.2 h1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.2 h2) hy.2⟩
  · exact ⟨lt_of_lt_of_le hy.1 (EReal.coe_le_coe_iff.2 h1),
      lt_of_le_of_lt (EReal.coe_le_coe_iff.2 h2) hx.2⟩

lemma Icc_subset_JJ {r₀ r₁ : EReal} {x y : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁) :
    Set.Icc x y ⊆ JJ r₀ r₁ :=
  Set.Icc_subset_uIcc.trans (uIcc_subset_JJ hx hy)

lemma mem_JJ_of_between {r₀ r₁ : EReal} {x y z : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁)
    (h1 : x ≤ z) (h2 : z ≤ y) : z ∈ JJ r₀ r₁ := Icc_subset_JJ hx hy ⟨h1, h2⟩

lemma JJ_mem_nhds {r₀ r₁ : EReal} {x : ℝ} (hx : x ∈ JJ r₀ r₁) : JJ r₀ r₁ ∈ 𝓝 x :=
  (isOpen_JJ r₀ r₁).mem_nhds hx

lemma mem_Icc_of_JJ {r₀ r₁ : EReal} {x : ℝ} (hx : x ∈ JJ r₀ r₁) :
    (x : EReal) ∈ Set.Icc r₀ r₁ := ⟨hx.1.le, hx.2.le⟩

lemma R_apply_of_mem {r₀ r₁ : EReal} (f : C(Set.Icc r₀ r₁, ℝ)) {x : ℝ}
    (hx : (x : EReal) ∈ Set.Icc r₀ r₁) :
    intervalRealRestriction f x = f ⟨x, hx⟩ := by
  unfold intervalRealRestriction; rw [dif_pos hx]

lemma R_add {r₀ r₁ : EReal} (f g : C(Set.Icc r₀ r₁, ℝ)) :
    intervalRealRestriction (f + g) = intervalRealRestriction f + intervalRealRestriction g := by
  funext x; simp only [intervalRealRestriction, Pi.add_apply]
  by_cases h : (x : EReal) ∈ Set.Icc r₀ r₁
  · rw [dif_pos h, dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h, dif_neg h]; simp

lemma R_sub {r₀ r₁ : EReal} (f g : C(Set.Icc r₀ r₁, ℝ)) :
    intervalRealRestriction (f - g) = intervalRealRestriction f - intervalRealRestriction g := by
  funext x; simp only [intervalRealRestriction, Pi.sub_apply]
  by_cases h : (x : EReal) ∈ Set.Icc r₀ r₁
  · rw [dif_pos h, dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h, dif_neg h]; simp

lemma R_smul {r₀ r₁ : EReal} (c : ℝ) (f : C(Set.Icc r₀ r₁, ℝ)) :
    intervalRealRestriction (c • f) = c • intervalRealRestriction f := by
  funext x; simp only [intervalRealRestriction, Pi.smul_apply]
  by_cases h : (x : EReal) ∈ Set.Icc r₀ r₁
  · rw [dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h]; simp

lemma R_zero {r₀ r₁ : EReal} :
    intervalRealRestriction (0 : C(Set.Icc r₀ r₁, ℝ)) = 0 := by
  funext x; simp only [intervalRealRestriction]
  by_cases h : (x : EReal) ∈ Set.Icc r₀ r₁
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]; rfl

/-- Unfolded membership. -/
lemma mem_iff (r₀ r₁ : EReal) (a b : ℝ → ℝ) (r : ℝ) (q : Fin 2 → ℝ)
    (f g : C(Set.Icc r₀ r₁, ℝ)) :
    (f, g) ∈ boundaryDiffusionGraph r₀ r₁ a b r q ↔
      (ContDiffOn ℝ 2 (intervalRealRestriction f) (JJ r₀ r₁) ∧
        (∀ x ∈ JJ r₀ r₁, intervalRealRestriction g x =
          (a x / 2) * deriv (deriv (intervalRealRestriction f)) x +
            b x * deriv (intervalRealRestriction f) x) ∧
        ∀ i : Fin 2,
          ((diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).1 < ∞ →
            (diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).2 = ∞ →
            Tendsto (intervalRealRestriction g) (FF r₀ r₁ (if i = 0 then r₀ else r₁)) (𝓝 0)) ∧
          ((diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).1 < ∞ →
            (diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).2 < ∞ → ∃ L H : ℝ,
            Tendsto (intervalRealRestriction g) (FF r₀ r₁ (if i = 0 then r₀ else r₁)) (𝓝 H) ∧
            Tendsto (fun x => Real.exp (boundaryDriftPrimitive a b r x) *
                deriv (intervalRealRestriction f) x)
              (FF r₀ r₁ (if i = 0 then r₀ else r₁)) (𝓝 L) ∧
            q i * H = (if i = 0 then 1 else -1) * (1 - q i) * L)) := Iff.rfl

/-- The restriction of a continuous function tends to its value at a point along the
one-sided filter. -/
lemma tendsto_R {r₀ r₁ : EReal} (h : C(Set.Icc r₀ r₁, ℝ)) (x : Set.Icc r₀ r₁) :
    Tendsto (intervalRealRestriction h) (FF r₀ r₁ x.1) (𝓝 (h x)) := by
  have hJ : JJ r₀ r₁ ∈ FF r₀ r₁ x.1 := JJ_mem_FF r₀ r₁ x.1
  -- the map y ↦ ⟨y, _⟩ into Icc
  let ι : ℝ → Set.Icc r₀ r₁ := fun y =>
    if hy : (y : EReal) ∈ Set.Icc r₀ r₁ then ⟨y, hy⟩ else x
  have hι : Tendsto ι (FF r₀ r₁ x.1) (𝓝 x) := by
    rw [nhds_subtype, tendsto_comap_iff]
    have h1 : Tendsto (fun y : ℝ => (y : EReal)) (FF r₀ r₁ x.1) (𝓝 x.1) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [hJ] with y hy
    simp only [Function.comp, ι, dif_pos (mem_Icc_of_JJ hy)]
  refine ((h.continuous.tendsto x).comp hι).congr' ?_
  filter_upwards [hJ] with y hy
  simp only [Function.comp, ι, dif_pos (mem_Icc_of_JJ hy)]
  rw [R_apply_of_mem h (mem_Icc_of_JJ hy)]

lemma FF_neBot {r₀ r₁ : EReal} (hends : r₀ < r₁) (x : Set.Icc r₀ r₁) :
    (FF r₀ r₁ x.1).NeBot := by
  have h1 : (𝓝[Set.Ioo r₀ r₁] x.1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hends.ne]
    exact x.2
  refine h1.comap_of_range_mem ?_
  refine mem_of_superset self_mem_nhdsWithin ?_
  intro z hz
  induction z using EReal.rec with
  | bot => exact absurd hz.1 (not_lt_bot)
  | top => exact absurd hz.2 (not_top_lt)
  | coe t => exact ⟨t, rfl⟩

lemma FF_neBot' {r₀ r₁ : EReal} (hends : r₀ < r₁) (e : EReal) (he : e ∈ Set.Icc r₀ r₁) :
    (FF r₀ r₁ e).NeBot := FF_neBot hends ⟨e, he⟩

/-- right endpoint: eventually along the filter means on a final real interval -/
lemma eventually_FF_right {r₀ r₁ : EReal} (hends : r₀ < r₁) {P : ℝ → Prop}
    (h : ∀ᶠ y in FF r₀ r₁ r₁, P y) :
    ∃ x0 : ℝ, x0 ∈ JJ r₀ r₁ ∧ ∀ y : ℝ, x0 < y → (y : EReal) < r₁ → P y := by
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.1 h
  rw [mem_nhdsWithin] at ht
  obtain ⟨U, hU, hrU, hUt⟩ := ht
  -- U open containing r₁: contains (c, r₁] for some c < r₁
  have : ∃ c, c < r₁ ∧ Set.Ioc c r₁ ⊆ U := by
    have hU' : U ∈ 𝓝 r₁ := hU.mem_nhds hrU
    obtain ⟨c, hc, hcU⟩ := exists_Ioc_subset_of_mem_nhds hU' ⟨r₀, hends⟩
    exact ⟨c, hc, hcU⟩
  obtain ⟨c, hc, hcU⟩ := this
  obtain ⟨x0, hx0a, hx0b⟩ := EReal.lt_iff_exists_real_btwn.1 (max_lt hc hends)
  refine ⟨x0, ⟨lt_of_le_of_lt (le_max_right _ _) hx0a, hx0b⟩, fun y hy1 hy2 => hsub ?_⟩
  have hy1' : (x0 : EReal) < y := EReal.coe_lt_coe_iff.2 hy1
  apply hUt
  refine ⟨hcU ⟨lt_trans (lt_of_le_of_lt (le_max_left _ _) hx0a) hy1', hy2.le⟩, ?_, hy2⟩
  exact lt_trans (lt_of_le_of_lt (le_max_right _ _) hx0a) hy1'

/-- left endpoint version -/
lemma eventually_FF_left {r₀ r₁ : EReal} (hends : r₀ < r₁) {P : ℝ → Prop}
    (h : ∀ᶠ y in FF r₀ r₁ r₀, P y) :
    ∃ x0 : ℝ, x0 ∈ JJ r₀ r₁ ∧ ∀ y : ℝ, y < x0 → r₀ < (y : EReal) → P y := by
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.1 h
  rw [mem_nhdsWithin] at ht
  obtain ⟨U, hU, hrU, hUt⟩ := ht
  have : ∃ c, r₀ < c ∧ Set.Ico r₀ c ⊆ U := by
    have hU' : U ∈ 𝓝 r₀ := hU.mem_nhds hrU
    obtain ⟨c, hc, hcU⟩ := exists_Ico_subset_of_mem_nhds hU' ⟨r₁, hends⟩
    exact ⟨c, hc, hcU⟩
  obtain ⟨c, hc, hcU⟩ := this
  obtain ⟨x0, hx0a, hx0b⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_min hc hends)
  refine ⟨x0, ⟨hx0a, lt_of_lt_of_le hx0b (min_le_right _ _)⟩, fun y hy1 hy2 => hsub ?_⟩
  have hy1' : (y : EReal) < x0 := EReal.coe_lt_coe_iff.2 hy1
  apply hUt
  refine ⟨hcU ⟨hy2.le, lt_trans hy1' (lt_of_lt_of_le hx0b (min_le_left _ _))⟩, hy2, ?_⟩
  exact lt_trans hy1' (lt_of_lt_of_le hx0b (min_le_right _ _))

/-- converse: a final real interval is eventually -/
lemma FF_right_of_interval {r₀ r₁ : EReal} {P : ℝ → Prop} (x0 : ℝ)
    (h : ∀ y : ℝ, x0 < y → (y : EReal) < r₁ → P y) (hx0 : (x0 : EReal) < r₁) :
    ∀ᶠ y in FF r₀ r₁ r₁, P y := by
  have h1 : Set.Ioi (x0 : EReal) ∈ 𝓝 r₁ := isOpen_Ioi.mem_nhds hx0
  have h2 : Set.Ioo r₀ r₁ ∩ Set.Ioi (x0 : EReal) ∈ 𝓝[Set.Ioo r₀ r₁] r₁ :=
    inter_mem_nhdsWithin _ h1
  refine Filter.mem_comap.2 ⟨_, h2, fun y hy => h y (EReal.coe_lt_coe_iff.1 hy.2) hy.1.2⟩

lemma FF_left_of_interval {r₀ r₁ : EReal} {P : ℝ → Prop} (x0 : ℝ)
    (h : ∀ y : ℝ, y < x0 → r₀ < (y : EReal) → P y) (hx0 : r₀ < (x0 : EReal)) :
    ∀ᶠ y in FF r₀ r₁ r₀, P y := by
  have h1 : Set.Iio (x0 : EReal) ∈ 𝓝 r₀ := isOpen_Iio.mem_nhds hx0
  have h2 : Set.Ioo r₀ r₁ ∩ Set.Iio (x0 : EReal) ∈ 𝓝[Set.Ioo r₀ r₁] r₀ :=
    inter_mem_nhdsWithin _ h1
  refine Filter.mem_comap.2 ⟨_, h2, fun y hy => h y (EReal.coe_lt_coe_iff.1 hy.2) hy.1.1⟩

/-! ## Calculus on the interior -/

section Calc

variable {r₀ r₁ : EReal} {a b : ℝ → ℝ} {r : ℝ}

lemma contOn_ratio (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) :
    ContinuousOn (fun y => 2 * b y / a y) (JJ r₀ r₁) :=
  (continuousOn_const.mul hb).div ha (fun x hx => (hpos x hx.1 hx.2).ne')

lemma hasDerivAt_B (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {x : ℝ}
    (hx : x ∈ JJ r₀ r₁) :
    HasDerivAt (boundaryDriftPrimitive a b r) (2 * b x / a x) x := by
  have hc := contOn_ratio ha hb hpos
  unfold boundaryDriftPrimitive
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (hc.mono (uIcc_subset_JJ hr hx)).intervalIntegrable
  · exact hc.stronglyMeasurableAtFilter (isOpen_JJ r₀ r₁) x hx
  · exact hc.continuousAt (JJ_mem_nhds hx)

lemma continuousOn_B (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) :
    ContinuousOn (boundaryDriftPrimitive a b r) (JJ r₀ r₁) :=
  fun x hx => (hasDerivAt_B hr ha hb hpos hx).continuousAt.continuousWithinAt

/-- the speed density m' = 2 e^B / a -/
noncomputable def mden (a b : ℝ → ℝ) (r : ℝ) (x : ℝ) : ℝ :=
  2 * Real.exp (boundaryDriftPrimitive a b r x) / a x

/-- the scale density p' = e^{-B} -/
noncomputable def pden (a b : ℝ → ℝ) (r : ℝ) (x : ℝ) : ℝ :=
  Real.exp (-boundaryDriftPrimitive a b r x)

lemma mden_pos (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {x : ℝ}
    (hx : x ∈ JJ r₀ r₁) : 0 < mden a b r x :=
  div_pos (mul_pos two_pos (Real.exp_pos _)) (hpos x hx.1 hx.2)

lemma pden_pos {x : ℝ} : 0 < pden a b r x := Real.exp_pos _

lemma continuousOn_mden (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) :
    ContinuousOn (mden a b r) (JJ r₀ r₁) :=
  (continuousOn_const.mul (continuousOn_B hr ha hb hpos).rexp).div ha
    (fun x hx => (hpos x hx.1 hx.2).ne')

lemma continuousOn_pden (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) :
    ContinuousOn (pden a b r) (JJ r₀ r₁) :=
  (continuousOn_B hr ha hb hpos).neg.rexp

/-- Key identity: (e^B f')' = m' * Gf. -/
lemma hasDerivAt_scaleDeriv (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (JJ r₀ r₁))
    (hg : ∀ x ∈ JJ r₀ r₁, g x = (a x / 2) * deriv (deriv f) x + b x * deriv f x)
    {x : ℝ} (hx : x ∈ JJ r₀ r₁) :
    HasDerivAt (fun y => Real.exp (boundaryDriftPrimitive a b r y) * deriv f y)
      (mden a b r x * g x) x := by
  have hB := hasDerivAt_B hr ha hb hpos hx
  have hf1 : ContDiffOn ℝ 1 (deriv f) (JJ r₀ r₁) :=
    hf.deriv_of_isOpen (isOpen_JJ r₀ r₁) (by norm_num)
  have hd : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
    ((hf1.differentiableOn (by norm_num)).differentiableAt (JJ_mem_nhds hx)).hasDerivAt
  have := (hB.exp).mul hd
  refine this.congr_deriv ?_
  have hax : a x ≠ 0 := (hpos x hx.1 hx.2).ne'
  rw [hg x hx, mden]
  field_simp
  ring

lemma hasDerivAt_f_of_contDiff {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (JJ r₀ r₁)) {x : ℝ}
    (hx : x ∈ JJ r₀ r₁) : HasDerivAt f (deriv f x) x :=
  ((hf.differentiableOn (by norm_num)).differentiableAt (JJ_mem_nhds hx)).hasDerivAt

/-- f' = p' * (e^B f') -/
lemma deriv_eq_pden_mul {f : ℝ → ℝ} (x : ℝ) :
    deriv f x = pden a b r x * (Real.exp (boundaryDriftPrimitive a b r x) * deriv f x) := by
  rw [pden, ← mul_assoc, ← Real.exp_add]; simp

end Calc


/-! ## Helpers on final intervals -/

section Helpers

/-- right final interval -/
def SR (r₁ : EReal) (x0 : ℝ) : Set ℝ := {y : ℝ | x0 < y ∧ (y : EReal) < r₁}

lemma SR_subset {r₀ r₁ : EReal} {x0 : ℝ} (hx0 : x0 ∈ JJ r₀ r₁) : SR r₁ x0 ⊆ JJ r₀ r₁ :=
  fun _ hy => ⟨lt_trans hx0.1 (EReal.coe_lt_coe_iff.2 hy.1), hy.2⟩

lemma SR_ordConnected (r₁ : EReal) (x0 : ℝ) : (SR r₁ x0).OrdConnected := by
  constructor
  intro y hy z hz w hw
  exact ⟨lt_of_lt_of_le hy.1 hw.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hw.2) hz.2⟩

lemma exists_SR {r₁ : EReal} {x0 : ℝ} (h : (x0 : EReal) < r₁) : ∃ y, y ∈ SR r₁ x0 := by
  obtain ⟨y, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  exact ⟨y, EReal.coe_lt_coe_iff.1 h1, h2⟩

lemma SR_mono {r₁ : EReal} {x0 y : ℝ} (hy : y ∈ SR r₁ x0) : SR r₁ y ⊆ SR r₁ x0 :=
  fun _ hz => ⟨lt_trans hy.1 hz.1, hz.2⟩

lemma measurableSet_SR (r₁ : EReal) (x0 : ℝ) : MeasurableSet (SR r₁ x0) :=
  measurableSet_Ioi.inter (measurableSet_lt continuous_coe_real_ereal.measurable measurable_const)

lemma eventually_SR {r₀ r₁ : EReal} {x0 : ℝ} (hx0 : (x0 : EReal) < r₁) :
    ∀ᶠ y in FF r₀ r₁ r₁, y ∈ SR r₁ x0 :=
  FF_right_of_interval x0 (fun _ h1 h2 => ⟨h1, h2⟩) hx0

lemma strictMonoOn_of_hasDeriv {S : Set ℝ} (hS : S.OrdConnected) {φ φ' : ℝ → ℝ}
    (hd : ∀ y ∈ S, HasDerivAt φ (φ' y) y) (hp : ∀ y ∈ S, 0 < φ' y) : StrictMonoOn φ S := by
  intro y1 hy1 y2 hy2 hlt
  have hsub : Icc y1 y2 ⊆ S := hS.out hy1 hy2
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
    (fun z hz => (hd z (hsub hz)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (hsub (Ioo_subset_Icc_self hz)))
  have h1 := hp c (hsub (Ioo_subset_Icc_self hc))
  rw [hcd] at h1
  have h2 : 0 < y2 - y1 := sub_pos.2 hlt
  have h3 := (div_pos_iff_of_pos_right h2).1 h1
  linarith

lemma monotoneOn_of_hasDeriv {S : Set ℝ} (hS : S.OrdConnected) {φ φ' : ℝ → ℝ}
    (hd : ∀ y ∈ S, HasDerivAt φ (φ' y) y) (hp : ∀ y ∈ S, 0 ≤ φ' y) : MonotoneOn φ S := by
  intro y1 hy1 y2 hy2 hle
  rcases hle.lt_or_eq with hlt | heq
  · have hsub : Icc y1 y2 ⊆ S := hS.out hy1 hy2
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
      (fun z hz => (hd z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz => hd z (hsub (Ioo_subset_Icc_self hz)))
    have h1 := hp c (hsub (Ioo_subset_Icc_self hc))
    rw [hcd] at h1
    have h2 : 0 < y2 - y1 := sub_pos.2 hlt
    have h3 := (div_nonneg_iff.1 h1)
    rcases h3 with ⟨h4, _⟩ | ⟨_, h5⟩
    · linarith
    · linarith
  · rw [heq]

lemma strictAntiOn_of_hasDeriv {S : Set ℝ} (hS : S.OrdConnected) {φ φ' : ℝ → ℝ}
    (hd : ∀ y ∈ S, HasDerivAt φ (φ' y) y) (hp : ∀ y ∈ S, φ' y < 0) : StrictAntiOn φ S := by
  have := strictMonoOn_of_hasDeriv hS (φ := fun y => -φ y) (φ' := fun y => -φ' y)
    (fun y hy => (hd y hy).neg) (fun y hy => by linarith [hp y hy])
  intro y1 hy1 y2 hy2 hlt
  have := this hy1 hy2 hlt
  simp only at this
  linarith

/-- Fatou bound for the improper integral over a right final interval. -/
lemma lintegral_SR_le {r₀ r₁ : EReal} (hends : r₀ < r₁) {x0 : ℝ} (hx0 : x0 ∈ JJ r₀ r₁)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁)) {K : ℝ}
    (hK : ∀ y ∈ SR r₁ x0, ∫ z in x0..y, φ z ≤ K) (hnn : ∀ y ∈ SR r₁ x0, 0 ≤ φ y) :
    ∫⁻ z in SR r₁ x0, ENNReal.ofReal (φ z) ≤ ENNReal.ofReal K := by
  have := FF_neBot' hends r₁ ⟨hends.le, le_rfl⟩
  have hmeasS := measurableSet_SR r₁ x0
  set f : ℝ → ℝ → ℝ≥0∞ := fun y => (Ioc x0 y ∩ SR r₁ x0).indicator (fun z => ENNReal.ofReal (φ z))
    with hf
  have h1 : ∀ z, (SR r₁ x0).indicator (fun z => ENNReal.ofReal (φ z)) z ≤
      liminf (fun y => f y z) (FF r₀ r₁ r₁) := by
    intro z
    by_cases hz : z ∈ SR r₁ x0
    · rw [indicator_of_mem hz]
      have : ∀ᶠ y in FF r₀ r₁ r₁, f y z = ENNReal.ofReal (φ z) := by
        filter_upwards [eventually_SR (r₀ := r₀) hz.2] with y hy
        simp only [hf]
        rw [Set.indicator_of_mem (show z ∈ Ioc x0 y ∩ SR r₁ x0 from ⟨⟨hz.1, hy.1.le⟩, hz⟩)]
      rw [liminf_congr this, liminf_const]
    · rw [indicator_of_notMem hz]; exact zero_le
  have h2 : ∀ᶠ y in FF r₀ r₁ r₁, ∫⁻ z, f y z ≤ ENNReal.ofReal K := by
    filter_upwards [eventually_SR (r₀ := r₀) hx0.2] with y hy
    have hset : Ioc x0 y ∩ SR r₁ x0 = Ioc x0 y := by
      ext z; constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, h.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 h.2) hy.2⟩
    simp only [hf]
    rw [hset, lintegral_indicator measurableSet_Ioc]
    have hsub : Icc x0 y ⊆ JJ r₀ r₁ := Icc_subset_JJ hx0 (SR_subset hx0 hy)
    have hint : IntegrableOn φ (Ioc x0 y) :=
      ((hφ.mono hsub).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint ?_]
    · rw [← intervalIntegral.integral_of_le hy.1.le]; exact ENNReal.ofReal_le_ofReal (hK y hy)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact hnn z ⟨hz.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hz.2) hy.2⟩
  have hmeas : ∀ y, AEMeasurable (f y) := by
    intro y
    have hm2 : MeasurableSet (Ioc x0 y ∩ SR r₁ x0) := measurableSet_Ioc.inter hmeasS
    refine (aemeasurable_indicator_iff hm2).2 ?_
    exact ((hφ.mono ((inter_subset_right).trans (SR_subset hx0))).aemeasurable hm2).ennreal_ofReal
  calc ∫⁻ z in SR r₁ x0, ENNReal.ofReal (φ z)
      = ∫⁻ z, (SR r₁ x0).indicator (fun z => ENNReal.ofReal (φ z)) z :=
        (lintegral_indicator hmeasS _).symm
    _ ≤ ∫⁻ z, liminf (fun y => f y z) (FF r₀ r₁ r₁) := lintegral_mono h1
    _ ≤ liminf (fun y => ∫⁻ z, f y z) (FF r₀ r₁ r₁) := lintegral_liminf_le' hmeas
    _ ≤ ENNReal.ofReal K := liminf_le_of_frequently_le' h2.frequently

/-- finite lintegral of a continuous function over a compact subinterval of the interior -/
lemma lintegral_Icc_lt_top {r₀ r₁ : EReal} {x y : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁)) :
    ∫⁻ z in Icc x y, ENNReal.ofReal (φ z) < ∞ :=
  ((hφ.mono (Icc_subset_JJ hx hy)).integrableOn_Icc).lintegral_lt_top

lemma hasDerivAt_primitive {r₀ r₁ : EReal} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁))
    {c x : ℝ} (hc : c ∈ JJ r₀ r₁) (hx : x ∈ JJ r₀ r₁) :
    HasDerivAt (fun z => ∫ w in c..z, φ w) (φ x) x :=
  intervalIntegral.integral_hasDerivAt_right
    ((hφ.mono (uIcc_subset_JJ hc hx)).intervalIntegrable)
    (hφ.stronglyMeasurableAtFilter (isOpen_JJ r₀ r₁) x hx)
    (hφ.continuousAt (JJ_mem_nhds hx))

lemma continuousOn_primitive {r₀ r₁ : EReal} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁))
    {c : ℝ} (hc : c ∈ JJ r₀ r₁) :
    ContinuousOn (fun z => ∫ w in c..z, φ w) (JJ r₀ r₁) :=
  fun _ hx => (hasDerivAt_primitive hφ hc hx).continuousAt.continuousWithinAt

lemma intervalIntegrable_JJ {r₀ r₁ : EReal} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁))
    {x y : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁) : IntervalIntegrable φ volume x y :=
  (hφ.mono (uIcc_subset_JJ hx hy)).intervalIntegrable

end Helpers

end EKAux


open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace EKPmp
open EthierKurtz EKAux

variable {r₀ r₁ : EReal} {a b : ℝ → ℝ} {r : ℝ}

lemma tests_fst_right (hr : r ∈ JJ r₀ r₁) :
    (diffusionBoundaryTests a b r r₁).1 =
      ∫⁻ z in SR r₁ r, ENNReal.ofReal (|∫ y in r..z, mden a b r y| * pden a b r z) := by
  unfold diffusionBoundaryTests
  have hmin : min r₁ (r : EReal) = r := min_eq_right hr.2.le
  have hmax : max r₁ (r : EReal) = r₁ := max_eq_left hr.2.le
  simp only [hmin, hmax]
  have hset : {x : ℝ | (r : EReal) < (x : EReal) ∧ (x : EReal) < r₁} = SR r₁ r := by
    ext x; simp [SR, EReal.coe_lt_coe_iff]
  rw [hset]
  rfl

/-- If the weighted scale integrals stay bounded, the test `u(r₁)` is finite. -/
lemma u_lt_top_of_bound (hends : r₀ < r₁) (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {y1 : ℝ} (hy1 : y1 ∈ JJ r₀ r₁) {K : ℝ}
    (hK : ∀ y ∈ SR r₁ y1, ∫ z in y1..y, pden a b r z * ∫ w in y1..z, mden a b r w ≤ K) :
    (diffusionBoundaryTests a b r r₁).1 < ∞ := by
  have hm := continuousOn_mden hr ha hb hpos
  have hp := continuousOn_pden (a := a) (b := b) hr ha hb hpos
  have hmax : max y1 r ∈ JJ r₀ r₁ := by
    rcases le_total y1 r with h | h
    · rw [max_eq_right h]; exact hr
    · rw [max_eq_left h]; exact hy1
  obtain ⟨y2, hy2⟩ := exists_SR hmax.2
  have hy2J : y2 ∈ JJ r₀ r₁ := SR_subset hmax hy2
  have hy12 : y1 < y2 := lt_of_le_of_lt (le_max_left _ _) hy2.1
  have hr2 : r < y2 := lt_of_le_of_lt (le_max_right _ _) hy2.1
  set Ms : ℝ → ℝ := fun z => ∫ w in y1..z, mden a b r w with hMs
  have hMs_nonneg : ∀ z, y1 ≤ z → z ∈ JJ r₀ r₁ → 0 ≤ Ms z := by
    intro z hz hzJ
    exact intervalIntegral.integral_nonneg hz (fun w hw =>
      (mden_pos hpos (mem_JJ_of_between hy1 hzJ hw.1 hw.2)).le)
  set δ := Ms y2 with hδ
  have hδpos : 0 < δ := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_JJ hm hy1 hy2J) _ hy12
    intro w hw
    exact mden_pos hpos (mem_JJ_of_between hy1 hy2J hw.1.le hw.2.le)
  set A := ∫ w in r..y1, mden a b r w with hA
  set C := 1 + |A| / δ with hC
  have hCpos : 0 ≤ C := by positivity
  -- pointwise bound on the final interval
  have hpt : ∀ z ∈ SR r₁ y2, |∫ y in r..z, mden a b r y| * pden a b r z ≤
      C * Ms z * pden a b r z := by
    intro z hz
    have hzJ : z ∈ JJ r₀ r₁ := SR_subset hy2J hz
    have hsplit : ∫ y in r..z, mden a b r y = A + Ms z :=
      (intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_JJ hm hr hy1)
        (intervalIntegrable_JJ hm hy1 hzJ)).symm
    have hMz : δ ≤ Ms z := by
      have h1 : Ms z = δ + ∫ w in y2..z, mden a b r w :=
        (intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_JJ hm hy1 hy2J)
          (intervalIntegrable_JJ hm hy2J hzJ)).symm
      have h2 : 0 ≤ ∫ w in y2..z, mden a b r w :=
        intervalIntegral.integral_nonneg hz.1.le (fun w hw =>
          (mden_pos hpos (mem_JJ_of_between hy2J hzJ hw.1 hw.2)).le)
      linarith
    have hpz : 0 < pden a b r z := pden_pos
    apply mul_le_mul_of_nonneg_right _ hpz.le
    rw [hsplit]
    have h3 : |A| ≤ |A| / δ * Ms z := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδpos]
      exact mul_le_mul_of_nonneg_left hMz (abs_nonneg A)
    have h4 : |A + Ms z| ≤ |A| + Ms z := by
      have := abs_add_le A (Ms z)
      rwa [abs_of_nonneg (le_trans hδpos.le hMz)] at this
    calc |A + Ms z| ≤ |A| + Ms z := h4
      _ ≤ |A| / δ * Ms z + Ms z := by linarith
      _ = C * Ms z := by rw [hC]; ring
  -- continuity of the pieces
  have hMcont : ContinuousOn Ms (JJ r₀ r₁) := continuousOn_primitive hm hy1
  have hφcont : ContinuousOn (fun z => C * Ms z * pden a b r z) (JJ r₀ r₁) :=
    (continuousOn_const.mul hMcont).mul hp
  have hbound2 : ∫⁻ z in SR r₁ y2, ENNReal.ofReal (C * Ms z * pden a b r z) ≤
      ENNReal.ofReal (C * K) := by
    apply lintegral_SR_le hends hy2J hφcont
    · intro y hy
      have hyJ : y ∈ JJ r₀ r₁ := SR_subset hy2J hy
      have hint : ∀ u v, u ∈ JJ r₀ r₁ → v ∈ JJ r₀ r₁ →
          IntervalIntegrable (fun z => Ms z * pden a b r z) volume u v :=
        fun u v hu hv => intervalIntegrable_JJ (hMcont.mul hp) hu hv
      have hsplit : ∫ z in y1..y, Ms z * pden a b r z =
          (∫ z in y1..y2, Ms z * pden a b r z) + ∫ z in y2..y, Ms z * pden a b r z :=
        (intervalIntegral.integral_add_adjacent_intervals (hint _ _ hy1 hy2J)
          (hint _ _ hy2J hyJ)).symm
      have hnn : 0 ≤ ∫ z in y1..y2, Ms z * pden a b r z :=
        intervalIntegral.integral_nonneg hy12.le (fun w hw =>
          mul_nonneg (hMs_nonneg w hw.1 (mem_JJ_of_between hy1 hy2J hw.1 hw.2)) pden_pos.le)
      have hKy := hK y (SR_mono ⟨hy12, hy2.2⟩ hy)
      have heq : ∫ z in y1..y, pden a b r z * Ms z = ∫ z in y1..y, Ms z * pden a b r z := by
        congr 1; funext z; ring
      have hint2 : ∫ z in y2..y, C * Ms z * pden a b r z =
          C * ∫ z in y2..y, Ms z * pden a b r z := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; funext z; ring
      rw [hint2]
      have : ∫ z in y2..y, Ms z * pden a b r z ≤ K := by
        have : ∫ z in y1..y, Ms z * pden a b r z ≤ K := by rw [← heq]; exact hKy
        linarith
      exact mul_le_mul_of_nonneg_left this hCpos
    · intro y hy
      have hyJ : y ∈ JJ r₀ r₁ := SR_subset hy2J hy
      exact mul_nonneg (mul_nonneg hCpos (hMs_nonneg y (hy12.trans hy.1).le hyJ)) pden_pos.le
  -- split the domain
  rw [tests_fst_right hr]
  have hsub : SR r₁ r ⊆ Icc r y2 ∪ SR r₁ y2 := by
    intro z hz
    by_cases h : z ≤ y2
    · exact Or.inl ⟨hz.1.le, h⟩
    · exact Or.inr ⟨lt_of_not_ge h, hz.2⟩
  have hcont1 : ContinuousOn (fun z => |∫ y in r..z, mden a b r y| * pden a b r z) (JJ r₀ r₁) :=
    (continuousOn_primitive hm hr).abs.mul hp
  calc ∫⁻ z in SR r₁ r, ENNReal.ofReal (|∫ y in r..z, mden a b r y| * pden a b r z)
      ≤ ∫⁻ z in Icc r y2 ∪ SR r₁ y2,
          ENNReal.ofReal (|∫ y in r..z, mden a b r y| * pden a b r z) := lintegral_mono_set hsub
    _ ≤ (∫⁻ z in Icc r y2, ENNReal.ofReal (|∫ y in r..z, mden a b r y| * pden a b r z)) +
        ∫⁻ z in SR r₁ y2, ENNReal.ofReal (|∫ y in r..z, mden a b r y| * pden a b r z) :=
          lintegral_union_le _ _ _
    _ ≤ (∫⁻ z in Icc r y2, ENNReal.ofReal (|∫ y in r..z, mden a b r y| * pden a b r z)) +
        ENNReal.ofReal (C * K) := by
          gcongr
          refine le_trans (setLIntegral_mono' (measurableSet_SR r₁ y2) ?_) hbound2
          intro z hz
          exact ENNReal.ofReal_le_ofReal (hpt z hz)
    _ < ∞ := ENNReal.add_lt_top.2 ⟨lintegral_Icc_lt_top hr hy2J hcont1, ENNReal.ofReal_lt_top⟩


lemma if_one_r (r₀ r₁ : EReal) : (if (1 : Fin 2) = 0 then r₀ else r₁) = r₁ := by simp
lemma if_one_s : (if (1 : Fin 2) = 0 then (1 : ℝ) else -1) = -1 := by simp

lemma pmp_right (hends : r₀ < r₁) (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (q : Fin 2 → ℝ)
    (hq1 : (diffusionBoundaryTests a b r r₁).1 < ∞ → (diffusionBoundaryTests a b r r₁).2 < ∞ →
      q 1 ∈ Icc (0 : ℝ) 1)
    (f g : C(Icc r₀ r₁, ℝ)) (hfg : (f, g) ∈ boundaryDiffusionGraph r₀ r₁ a b r q)
    (x : Icc r₀ r₁) (hx : x.1 = r₁) (hmax : ∀ y, f y ≤ f x) : g x ≤ 0 := by
  rw [mem_iff] at hfg
  obtain ⟨hc, he, hbd⟩ := hfg
  have hb1 := hbd 1
  rw [if_one_r, if_one_s] at hb1
  set F := intervalRealRestriction f with hFdef
  set Gg := intervalRealRestriction g with hGdef
  have hm := continuousOn_mden hr ha hb hpos
  by_contra hH
  push Not at hH
  have hNe : (FF r₀ r₁ r₁).NeBot := FF_neBot' hends r₁ ⟨hends.le, le_rfl⟩
  have tG : Tendsto Gg (FF r₀ r₁ r₁) (𝓝 (g x)) := by
    have := tendsto_R g x; rwa [hx] at this
  have tF : Tendsto F (FF r₀ r₁ r₁) (𝓝 (f x)) := by
    have := tendsto_R f x; rwa [hx] at this
  set c := g x / 2 with hcdef
  have hcpos : 0 < c := by rw [hcdef]; linarith
  have hev : ∀ᶠ y in FF r₀ r₁ r₁, c < Gg y := tG.eventually (lt_mem_nhds (by linarith))
  obtain ⟨x0, hx0J, hx0⟩ := eventually_FF_right hends hev
  set S := SR r₁ x0 with hSdef
  have hSJ : S ⊆ JJ r₀ r₁ := SR_subset hx0J
  set D := fun y => Real.exp (boundaryDriftPrimitive a b r y) * deriv F y with hDdef
  have hDd : ∀ y ∈ S, HasDerivAt D (mden a b r y * Gg y) y :=
    fun y hy => hasDerivAt_scaleDeriv hr ha hb hpos hc he (hSJ hy)
  have hGpos : ∀ y ∈ S, c < Gg y := fun y hy => hx0 y hy.1 hy.2
  have hDmono : StrictMonoOn D S :=
    strictMonoOn_of_hasDeriv (SR_ordConnected _ _) hDd
      (fun y hy => mul_pos (mden_pos hpos (hSJ hy)) (lt_trans hcpos (hGpos y hy)))
  have hFd : ∀ y ∈ S, HasDerivAt F (pden a b r y * D y) y := by
    intro y hy
    have := hasDerivAt_f_of_contDiff hc (hSJ hy)
    rwa [deriv_eq_pden_mul (a := a) (b := b) (r := r) (f := F) y] at this
  have claimA : (∀ y ∈ S, D y < 0) → False := by
    intro hneg
    have hanti : StrictAntiOn F S :=
      strictAntiOn_of_hasDeriv (SR_ordConnected _ _) hFd
        (fun y hy => mul_neg_of_pos_of_neg pden_pos (hneg y hy))
    obtain ⟨y1, hy1⟩ := exists_SR hx0J.2
    obtain ⟨y2, hy2⟩ := exists_SR hy1.2
    have hy2S : y2 ∈ S := SR_mono hy1 hy2
    have hle : f x ≤ F y2 := by
      apply le_of_tendsto tF
      filter_upwards [eventually_SR (r₀ := r₀) hy2.2] with z hz
      exact (hanti hy2S (SR_mono hy2S hz) hz.1).le
    have hlt : F y2 < F y1 := hanti hy1 hy2S hy2.1
    have hmx : F y1 ≤ f x := by
      rw [hFdef, R_apply_of_mem f (mem_Icc_of_JJ (hSJ hy1))]; exact hmax _
    linarith
  by_cases hu : (diffusionBoundaryTests a b r r₁).1 < ∞
  · by_cases hv : (diffusionBoundaryTests a b r r₁).2 < ∞
    · obtain ⟨L, H, t1, t2, t3⟩ := hb1.2 hu hv
      have hH' : H = g x := tendsto_nhds_unique t1 tG
      have hq := hq1 hu hv
      rw [hH'] at t3
      have hL : L ≤ 0 := by
        by_contra hL
        push Not at hL
        have h1 : 0 ≤ q 1 * g x := mul_nonneg hq.1 hH.le
        have h2 : 0 ≤ (1 - q 1) * L := mul_nonneg (by linarith [hq.2]) hL.le
        have h3 : (1 - q 1) * L = 0 := by linarith
        have h4 : 1 - q 1 = 0 := by
          rcases mul_eq_zero.1 h3 with h | h
          · exact h
          · linarith
        have h5 : q 1 = 1 := by linarith
        rw [h5] at t3
        linarith
      apply claimA
      intro y hy
      obtain ⟨y', hy'⟩ := exists_SR hy.2
      have hy'S : y' ∈ S := SR_mono hy hy'
      have h1 : D y < D y' := hDmono hy hy'S hy'.1
      have h2 : D y' ≤ L := by
        apply ge_of_tendsto t2
        filter_upwards [eventually_SR (r₀ := r₀) hy'.2] with z hz
        exact hDmono.monotoneOn hy'S (SR_mono hy'S hz) hz.1.le
      linarith
    · have hv' : (diffusionBoundaryTests a b r r₁).2 = ∞ := top_le_iff.1 (not_lt.1 hv)
      have t0 := hb1.1 hu hv'
      have := tendsto_nhds_unique t0 tG
      linarith
  · by_cases hall : ∀ y ∈ S, D y < 0
    · exact claimA hall
    push Not at hall
    obtain ⟨y1, hy1S, hD1⟩ := hall
    apply hu
    have hy1J : y1 ∈ JJ r₀ r₁ := hSJ hy1S
    set Ms : ℝ → ℝ := fun z => ∫ w in y1..z, mden a b r w with hMs
    set T : Set ℝ := {y : ℝ | y1 ≤ y ∧ (y : EReal) < r₁} with hT
    have hTord : T.OrdConnected := by
      constructor
      intro y hy z hz w hw
      exact ⟨le_trans hy.1 hw.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hw.2) hz.2⟩
    have hTS : T ⊆ S := fun y hy => ⟨lt_of_lt_of_le hy1S.1 hy.1, hy.2⟩
    have hy1T : y1 ∈ T := ⟨le_rfl, hy1S.2⟩
    have hMd : ∀ y ∈ JJ r₀ r₁, HasDerivAt Ms (mden a b r y) y :=
      fun y hy => hasDerivAt_primitive hm hy1J hy
    have hMs1 : Ms y1 = 0 := intervalIntegral.integral_same
    have hDlow : ∀ y ∈ T, c * Ms y ≤ D y := by
      have hmono : MonotoneOn (fun y => D y - c * Ms y) T := by
        apply monotoneOn_of_hasDeriv hTord
          (φ' := fun y => mden a b r y * Gg y - c * mden a b r y)
        · intro y hy
          exact (hDd y (hTS hy)).sub ((hMd y (hSJ (hTS hy))).const_mul c)
        · intro y hy
          have := hGpos y (hTS hy)
          have hmp := mden_pos (b := b) (r := r) hpos (hSJ (hTS hy))
          nlinarith
      intro y hy
      have := hmono hy1T hy hy.1
      simp only [hMs1, mul_zero, sub_zero] at this
      linarith
    have hMcont : ContinuousOn Ms (JJ r₀ r₁) := continuousOn_primitive hm hy1J
    have hPMcont : ContinuousOn (fun z => pden a b r z * Ms z) (JJ r₀ r₁) :=
      (continuousOn_pden hr ha hb hpos).mul hMcont
    have hFlow : ∀ y ∈ T, c * ∫ z in y1..y, pden a b r z * Ms z ≤ F y - F y1 := by
      have hmono : MonotoneOn (fun y => F y - c * ∫ z in y1..y, pden a b r z * Ms z) T := by
        apply monotoneOn_of_hasDeriv hTord
          (φ' := fun y => pden a b r y * D y - c * (pden a b r y * Ms y))
        · intro y hy
          exact (hFd y (hTS hy)).sub
            ((hasDerivAt_primitive hPMcont hy1J (hSJ (hTS hy))).const_mul c)
        · intro y hy
          have h1 := hDlow y hy
          have h2 : 0 < pden a b r y := pden_pos
          have : pden a b r y * D y - c * (pden a b r y * Ms y) =
              pden a b r y * (D y - c * Ms y) := by ring
          rw [this]
          exact mul_nonneg h2.le (by linarith)
      intro y hy
      have := hmono hy1T hy hy.1
      simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at this
      linarith
    have hK : ∀ y ∈ SR r₁ y1, ∫ z in y1..y, pden a b r z * Ms z ≤ (f x - F y1) / c := by
      intro y hy
      have hyT : y ∈ T := ⟨hy.1.le, hy.2⟩
      have h1 := hFlow y hyT
      have h2 : F y ≤ f x := by
        rw [hFdef, R_apply_of_mem f (mem_Icc_of_JJ (hSJ (hTS hyT)))]; exact hmax _
      rw [le_div_iff₀ hcpos]
      linarith
    exact u_lt_top_of_bound hends hr ha hb hpos hy1J hK

lemma pmp_interior (q : Fin 2 → ℝ)
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (f g : C(Icc r₀ r₁, ℝ)) (hfg : (f, g) ∈ boundaryDiffusionGraph r₀ r₁ a b r q)
    (x : Icc r₀ r₁) (t : ℝ) (ht : t ∈ JJ r₀ r₁) (hxt : x.1 = t) (hmax : ∀ y, f y ≤ f x) :
    g x ≤ 0 := by
  rw [mem_iff] at hfg
  obtain ⟨hc, he, -⟩ := hfg
  set F := intervalRealRestriction f with hFdef
  have hxeq : x = ⟨(t : EReal), mem_Icc_of_JJ ht⟩ := Subtype.ext hxt
  have hFt : F t = f x := by rw [hFdef, R_apply_of_mem f (mem_Icc_of_JJ ht), hxeq]
  have hGt : intervalRealRestriction g t = g x := by
    rw [R_apply_of_mem g (mem_Icc_of_JJ ht), hxeq]
  have hloc : ∀ᶠ y in 𝓝 t, F y ≤ F t := by
    filter_upwards [JJ_mem_nhds ht] with y hy
    rw [hFdef, R_apply_of_mem f (mem_Icc_of_JJ hy), ← hFdef, hFt]; exact hmax _
  have hd1 : deriv F t = 0 := IsLocalMax.deriv_eq_zero hloc
  have hd2 : deriv (deriv F) t ≤ 0 := by
    by_contra h
    push Not at h
    have hmin : ∀ᶠ y in 𝓝 t, F t ≤ F y :=
      isLocalMin_of_deriv_deriv_pos h hd1 (hc.continuousOn.continuousAt (JJ_mem_nhds ht))
    have hconst : ∀ᶠ y in 𝓝 t, F y = F t :=
      (hloc.and hmin).mono fun y hy => le_antisymm hy.1 hy.2
    have hderiv0 : ∀ᶠ y in 𝓝 t, deriv F y = 0 := by
      filter_upwards [hconst.eventually_nhds] with y hy
      have : F =ᶠ[𝓝 y] fun _ => F t := hy
      rw [this.deriv_eq]; simp
    have : deriv (deriv F) t = 0 := by
      have h' : deriv F =ᶠ[𝓝 t] fun _ => (0 : ℝ) := hderiv0
      rw [h'.deriv_eq]; simp
    linarith
  rw [← hGt, he t ht, hd1]
  have := hpos t ht.1 ht.2
  have : a t / 2 * deriv (deriv F) t ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hd2
  linarith

/-- reflection map -/
noncomputable def σmap (r₀ r₁ : EReal) : C(Icc (-r₁) (-r₀), Icc r₀ r₁) where
  toFun z := ⟨-z.1, by
    refine ⟨?_, ?_⟩
    · have := EReal.neg_le_neg_iff.2 z.2.2; rwa [neg_neg] at this
    · have := EReal.neg_le_neg_iff.2 z.2.1; rwa [neg_neg] at this⟩
  continuous_toFun := (continuous_neg.comp continuous_subtype_val).subtype_mk _

lemma R_comp_σ (f : C(Icc r₀ r₁, ℝ)) (x : ℝ) :
    intervalRealRestriction (f.comp (σmap r₀ r₁)) x = intervalRealRestriction f (-x) := by
  unfold intervalRealRestriction
  have hiff : (x : EReal) ∈ Icc (-r₁) (-r₀) ↔ ((-x : ℝ) : EReal) ∈ Icc r₀ r₁ := by
    rw [EReal.coe_neg]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have := EReal.neg_le_neg_iff.2 h2; rwa [neg_neg] at this
      · have := EReal.neg_le_neg_iff.2 h1; rwa [neg_neg] at this
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · have := EReal.neg_le_neg_iff.2 h2; rwa [neg_neg] at this
      · have := EReal.neg_le_neg_iff.2 h1; rwa [neg_neg] at this
  by_cases h : (x : EReal) ∈ Icc (-r₁) (-r₀)
  · rw [dif_pos h, dif_pos (hiff.1 h)]
    simp only [ContinuousMap.comp_apply]
    congr 1
  · rw [dif_neg h, dif_neg (fun h' => h (hiff.2 h'))]

end EKPmp

open EthierKurtz EKAux EKPmp in
theorem solution
    (r₀ r₁ : EReal) (hends : r₀ < r₁)
    (a b : ℝ → ℝ) (r : ℝ)
    (hr : r₀ < (r : EReal) ∧ (r : EReal) < r₁)
    (ha : ContinuousOn a {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hb : ContinuousOn b {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (q : Fin 2 → ℝ)
    (hq : ∀ i : Fin 2,
      let e := if i = 0 then r₀ else r₁
      let uv := diffusionBoundaryTests a b r e
      uv.1 < ∞ → uv.2 < ∞ → q i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ fg ∈ boundaryDiffusionGraph r₀ r₁ a b r q, ∀ x,
      (∀ y, fg.1 y ≤ fg.1 x) → 0 ≤ fg.1 x → fg.2 x ≤ 0 := by
  rintro ⟨f, g⟩ hfg x hmax -
  simp only at hmax ⊢
  have hrJ : r ∈ JJ r₀ r₁ := hr
  have hq1 : (diffusionBoundaryTests a b r r₁).1 < ∞ → (diffusionBoundaryTests a b r r₁).2 < ∞ →
      q 1 ∈ Icc (0 : ℝ) 1 := by
    have := hq 1; simpa using this
  have hq0 : (diffusionBoundaryTests a b r r₀).1 < ∞ → (diffusionBoundaryTests a b r r₀).2 < ∞ →
      q 0 ∈ Icc (0 : ℝ) 1 := by
    have := hq 0; simpa using this
  rcases eq_or_ne x.1 r₁ with h1 | h1
  · exact pmp_right hends hrJ ha hb hpos q hq1 f g hfg x h1 hmax
  rcases eq_or_ne x.1 r₀ with h0 | h0
  · -- reflect
    obtain ⟨-, htests, hgraph⟩ := boundaryDiffusionGraph_reflect r₀ r₁ a b r q
    have hmem := hgraph f g (f.comp (σmap r₀ r₁)) (g.comp (σmap r₀ r₁))
      (R_comp_σ f) (R_comp_σ g) hfg
    have hends' : -r₁ < -r₀ := EReal.neg_lt_neg_iff.2 hends
    have hr' : -r ∈ JJ (-r₁) (-r₀) := by
      refine ⟨?_, ?_⟩
      · rw [EReal.coe_neg]; exact EReal.neg_lt_neg_iff.2 hr.2
      · rw [EReal.coe_neg]; exact EReal.neg_lt_neg_iff.2 hr.1
    have hmaps : MapsTo (fun y : ℝ => -y) (JJ (-r₁) (-r₀)) (JJ r₀ r₁) := by
      intro y hy
      refine ⟨?_, ?_⟩
      · have := EReal.neg_lt_neg_iff.2 hy.2; rwa [neg_neg, ← EReal.coe_neg] at this
      · have := EReal.neg_lt_neg_iff.2 hy.1; rwa [neg_neg, ← EReal.coe_neg] at this
    have ha' : ContinuousOn (fun y => a (-y)) (JJ (-r₁) (-r₀)) :=
      ha.comp continuous_neg.continuousOn hmaps
    have hb' : ContinuousOn (fun y => -b (-y)) (JJ (-r₁) (-r₀)) :=
      (hb.comp continuous_neg.continuousOn hmaps).neg
    have hpos' : ∀ y : ℝ, -r₁ < (y : EReal) → (y : EReal) < -r₀ → 0 < a (-y) :=
      fun y h1 h2 => by
        have := hmaps ⟨h1, h2⟩
        exact hpos (-y) this.1 this.2
    have hq1' : (diffusionBoundaryTests (fun y => a (-y)) (fun y => -b (-y)) (-r) (-r₀)).1 < ∞ →
        (diffusionBoundaryTests (fun y => a (-y)) (fun y => -b (-y)) (-r) (-r₀)).2 < ∞ →
        (fun i => q (Fin.rev i)) 1 ∈ Icc (0 : ℝ) 1 := by
      rw [htests r₀]
      intro hu hv
      simpa using hq0 hu hv
    let x' : Icc (-r₁) (-r₀) := ⟨-x.1, by
      refine ⟨?_, ?_⟩
      · have := EReal.neg_le_neg_iff.2 x.2.2; exact this
      · have := EReal.neg_le_neg_iff.2 x.2.1; exact this⟩
    have hσx : σmap r₀ r₁ x' = x := by
      apply Subtype.ext; simp [σmap, x']
    have hx' : x'.1 = -r₀ := by simp [x', h0]
    have := pmp_right hends' hr' ha' hb' hpos' (fun i => q (Fin.rev i)) hq1'
      (f.comp (σmap r₀ r₁)) (g.comp (σmap r₀ r₁)) hmem x' hx'
      (fun y => by simp only [ContinuousMap.comp_apply, hσx]; exact hmax _)
    simpa [ContinuousMap.comp_apply, hσx] using this
  · have hlt0 : r₀ < x.1 := lt_of_le_of_ne x.2.1 (Ne.symm h0)
    have hlt1 : x.1 < r₁ := lt_of_le_of_ne x.2.2 h1
    have hxt : x.1 = ((x.1.toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (ne_top_of_lt hlt1) (ne_bot_of_gt hlt0)).symm
    exact pmp_interior q hpos f g hfg x x.1.toReal ⟨hxt ▸ hlt0, hxt ▸ hlt1⟩ hxt hmax
