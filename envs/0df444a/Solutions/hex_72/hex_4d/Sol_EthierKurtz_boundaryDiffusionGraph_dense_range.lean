-- Prove2me | solution 1 for EthierKurtz.boundaryDiffusionGraph_dense_range
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:17:25.010948+00:00
-- url     : https://prove2.me/submissions/9d67f004-0ad3-41ca-b305-69dcc9ea9493

import Theorems.hex_fb.hex_d4.Thm_EthierKurtz_flat_ends_dense
import Theorems.hex_86.hex_dd.Thm_EthierKurtz_boundaryDiffusion_homog_ivp
import Theorems.hex_2c.hex_bb.Thm_EthierKurtz_boundaryDiffusion_right_solution
import Theorems.hex_fa.hex_6d.Thm_EthierKurtz_boundaryDiffusion_left_solution
import Theorems.hex_8c.hex_9a.Thm_EthierKurtz_boundaryDiffusionGraph_positive_maximum
import Theorems.hex_5e.hex_75.Thm_EthierKurtz_boundaryDiffusionGraph_linear
import Definitions.hex_fe.hex_73.Def_EthierKurtz_diffusionBoundaryTests
import Definitions.hex_85.hex_86.Def_EthierKurtz_boundaryDiffusionGraph


open Filter MeasureTheory Set
open scoped Topology ENNReal Interval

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

/-! ## Integral representation of interior solutions -/

section Rep

variable {r₀ r₁ : EReal} {a b : ℝ → ℝ} {r : ℝ}

/-- scale primitive -/
noncomputable def Pfun (a b : ℝ → ℝ) (r y : ℝ) : ℝ := ∫ z in r..y, pden a b r z

/-- inner speed integral of `G` -/
noncomputable def Ifun (a b : ℝ → ℝ) (r : ℝ) (G : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ w in r..y, mden a b r w * G w

/-- double integral -/
noncomputable def Kfun (a b : ℝ → ℝ) (r : ℝ) (G : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in r..y, pden a b r z * Ifun a b r G z

lemma contOn_G (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (JJ r₀ r₁))
    (hG : ∀ x ∈ JJ r₀ r₁, G x = (a x / 2) * deriv (deriv F) x + b x * deriv F x) :
    ContinuousOn G (JJ r₀ r₁) := by
  have h1 : ContDiffOn ℝ 1 (deriv F) (JJ r₀ r₁) := hF.deriv_of_isOpen (isOpen_JJ r₀ r₁) (by norm_num)
  have h2 : ContDiffOn ℝ 0 (deriv (deriv F)) (JJ r₀ r₁) :=
    h1.deriv_of_isOpen (isOpen_JJ r₀ r₁) (by norm_num)
  have : ContinuousOn (fun x => (a x / 2) * deriv (deriv F) x + b x * deriv F x) (JJ r₀ r₁) :=
    ((ha.div_const 2).mul h2.continuousOn).add (hb.mul h1.continuousOn)
  exact this.congr hG

lemma hasDerivAt_Pfun (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    HasDerivAt (Pfun a b r) (pden a b r y) y :=
  hasDerivAt_primitive (continuousOn_pden hr ha hb hpos) hr hy

lemma continuousOn_Ifun (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {G : ℝ → ℝ}
    (hG : ContinuousOn G (JJ r₀ r₁)) : ContinuousOn (Ifun a b r G) (JJ r₀ r₁) :=
  continuousOn_primitive ((continuousOn_mden hr ha hb hpos).mul hG) hr

lemma hasDerivAt_Ifun (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {G : ℝ → ℝ}
    (hG : ContinuousOn G (JJ r₀ r₁)) {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    HasDerivAt (Ifun a b r G) (mden a b r y * G y) y :=
  hasDerivAt_primitive ((continuousOn_mden hr ha hb hpos).mul hG) hr hy

lemma hasDerivAt_Kfun (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {G : ℝ → ℝ}
    (hG : ContinuousOn G (JJ r₀ r₁)) {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    HasDerivAt (Kfun a b r G) (pden a b r y * Ifun a b r G y) y :=
  hasDerivAt_primitive ((continuousOn_pden hr ha hb hpos).mul
    (continuousOn_Ifun hr ha hb hpos hG)) hr hy

lemma hasDerivAt_pden (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x) {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    HasDerivAt (pden a b r) (pden a b r y * (-(2 * b y / a y))) y := by
  have := ((hasDerivAt_B hr ha hb hpos hy).neg).exp
  unfold pden
  exact this

lemma pden_mul_mden {y : ℝ} (_hay : a y ≠ 0) : pden a b r y * mden a b r y = 2 / a y := by
  unfold pden mden
  rw [mul_div_assoc', mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
  simp

/-- scale derivative representation -/
lemma D_eq (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (JJ r₀ r₁))
    (hG : ∀ x ∈ JJ r₀ r₁, G x = (a x / 2) * deriv (deriv F) x + b x * deriv F x)
    {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    Real.exp (boundaryDriftPrimitive a b r y) * deriv F y =
      Real.exp (boundaryDriftPrimitive a b r r) * deriv F r + Ifun a b r G y := by
  have hGc := contOn_G ha hb hF hG
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => Real.exp (boundaryDriftPrimitive a b r y) * deriv F y)
    (fun x hx => hasDerivAt_scaleDeriv hr ha hb hpos hF hG (uIcc_subset_JJ hr hy hx))
    (intervalIntegrable_JJ ((continuousOn_mden hr ha hb hpos).mul hGc) hr hy)
  unfold Ifun
  rw [this]; ring

lemma F_eq (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F (JJ r₀ r₁))
    (hG : ∀ x ∈ JJ r₀ r₁, G x = (a x / 2) * deriv (deriv F) x + b x * deriv F x)
    {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    F y = F r + (Real.exp (boundaryDriftPrimitive a b r r) * deriv F r) * Pfun a b r y +
      Kfun a b r G y := by
  have hGc := contOn_G ha hb hF hG
  set c := Real.exp (boundaryDriftPrimitive a b r r) * deriv F r
  have hp := continuousOn_pden hr ha hb hpos
  have hI := continuousOn_Ifun hr ha hb hpos hGc
  have hderiv : ∀ x ∈ uIcc r y, HasDerivAt F (pden a b r x * c + pden a b r x * Ifun a b r G x) x := by
    intro x hx
    have hxJ := uIcc_subset_JJ hr hy hx
    have h1 := hasDerivAt_f_of_contDiff hF hxJ
    have h2 := deriv_eq_pden_mul (a := a) (b := b) (r := r) (f := F) x
    rw [D_eq hr ha hb hpos hF hG hxJ] at h2
    rw [h2] at h1
    convert h1 using 1; ring
  have hint : IntervalIntegrable (fun x => pden a b r x * c + pden a b r x * Ifun a b r G x)
      volume r y :=
    intervalIntegrable_JJ ((hp.mul continuousOn_const).add (hp.mul hI)) hr hy
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hsplit : (∫ x in r..y, (pden a b r x * c + pden a b r x * Ifun a b r G x)) =
      (∫ x in r..y, pden a b r x * c) + ∫ x in r..y, pden a b r x * Ifun a b r G x :=
    intervalIntegral.integral_add (intervalIntegrable_JJ (hp.mul continuousOn_const) hr hy)
      (intervalIntegrable_JJ (hp.mul hI) hr hy)
  rw [hsplit, intervalIntegral.integral_mul_const] at this
  unfold Pfun Kfun
  linarith

/-- converse: the representation formula implies the ODE -/
lemma rev (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {F G : ℝ → ℝ} (hGc : ContinuousOn G (JJ r₀ r₁)) (α β : ℝ)
    (hF : ∀ y ∈ JJ r₀ r₁, F y = α + β * Pfun a b r y + Kfun a b r G y) :
    ContDiffOn ℝ 2 F (JJ r₀ r₁) ∧
      ∀ x ∈ JJ r₀ r₁, G x = (a x / 2) * deriv (deriv F) x + b x * deriv F x := by
  set Φ : ℝ → ℝ := fun y => α + β * Pfun a b r y + Kfun a b r G y with hΦ
  set Ψ : ℝ → ℝ := fun y => pden a b r y * (β + Ifun a b r G y) with hΨ
  set Ψ' : ℝ → ℝ := fun y => pden a b r y * (-(2 * b y / a y)) * (β + Ifun a b r G y) +
    pden a b r y * (mden a b r y * G y) with hΨ'
  have hΦd : ∀ y ∈ JJ r₀ r₁, HasDerivAt Φ (Ψ y) y := by
    intro y hy
    have := ((hasDerivAt_Pfun hr ha hb hpos hy).const_mul β).const_add α |>.add
      (hasDerivAt_Kfun hr ha hb hpos hGc hy)
    exact this.congr_deriv (by simp only [hΨ]; ring)
  have hΨd : ∀ y ∈ JJ r₀ r₁, HasDerivAt Ψ (Ψ' y) y := by
    intro y hy
    have := (hasDerivAt_pden hr ha hb hpos hy).mul
      ((hasDerivAt_Ifun hr ha hb hpos hGc hy).const_add β)
    exact this
  have hFΦ : ∀ y ∈ JJ r₀ r₁, F =ᶠ[𝓝 y] Φ := fun y hy => by
    filter_upwards [JJ_mem_nhds hy] with z hz using hF z hz
  have hdF : ∀ y ∈ JJ r₀ r₁, deriv F y = Ψ y := fun y hy => by
    rw [(hFΦ y hy).deriv_eq]; exact (hΦd y hy).deriv
  have hdF' : ∀ y ∈ JJ r₀ r₁, deriv F =ᶠ[𝓝 y] Ψ := fun y hy => by
    filter_upwards [JJ_mem_nhds hy] with z hz using hdF z hz
  have hddF : ∀ y ∈ JJ r₀ r₁, deriv (deriv F) y = Ψ' y := fun y hy => by
    rw [(hdF' y hy).deriv_eq]; exact (hΨd y hy).deriv
  have hp := continuousOn_pden hr ha hb hpos
  have hm := continuousOn_mden hr ha hb hpos
  have hI := continuousOn_Ifun hr ha hb hpos hGc
  have hΨ'c : ContinuousOn Ψ' (JJ r₀ r₁) := by
    refine ((hp.mul ((contOn_ratio ha hb hpos).neg)).mul (continuousOn_const.add hI)).add
      (hp.mul (hm.mul hGc))
  refine ⟨?_, ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen (isOpen_JJ r₀ r₁)]
    refine ⟨fun y hy => ((hFΦ y hy).differentiableAt_iff.2 (hΦd y hy).differentiableAt).differentiableWithinAt,
      by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen (isOpen_JJ r₀ r₁)]
    refine ⟨fun y hy => ((hdF' y hy).differentiableAt_iff.2 (hΨd y hy).differentiableAt).differentiableWithinAt,
      by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hΨ'c.congr hddF
  · intro x hx
    rw [hddF x hx, hdF x hx]
    have hax : a x ≠ 0 := (hpos x hx.1 hx.2).ne'
    have hpm := pden_mul_mden (b := b) (r := r) hax
    simp only [hΨ', hΨ]
    have : a x / 2 * (pden a b r x * (-(2 * b x / a x)) * (β + Ifun a b r G x) +
        pden a b r x * (mden a b r x * G x)) + b x * (pden a b r x * (β + Ifun a b r G x)) =
        a x / 2 * (pden a b r x * mden a b r x) * G x := by
      field_simp
      ring
    rw [this, hpm]
    field_simp

end Rep

/-! ## More helpers -/

section More

variable {r₀ r₁ : EReal} {a b : ℝ → ℝ} {r : ℝ}

/-- left initial interval -/
def SL (r₀ : EReal) (x0 : ℝ) : Set ℝ := {y : ℝ | r₀ < (y : EReal) ∧ y < x0}

lemma SL_subset {x0 : ℝ} (hx0 : x0 ∈ JJ r₀ r₁) : SL r₀ x0 ⊆ JJ r₀ r₁ :=
  fun _ hy => ⟨hy.1, lt_trans (EReal.coe_lt_coe_iff.2 hy.2) hx0.2⟩

lemma exists_SL {x0 : ℝ} (h : r₀ < (x0 : EReal)) : ∃ y, y ∈ SL r₀ x0 := by
  obtain ⟨y, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  exact ⟨y, h1, EReal.coe_lt_coe_iff.1 h2⟩

lemma eventually_SL {x0 : ℝ} (hx0 : r₀ < (x0 : EReal)) :
    ∀ᶠ y in FF r₀ r₁ r₀, y ∈ SL r₀ x0 :=
  FF_left_of_interval x0 (fun _ h1 h2 => ⟨h2, h1⟩) hx0

lemma continuousOn_R (h : C(Icc r₀ r₁, ℝ)) :
    ContinuousOn (intervalRealRestriction h) (JJ r₀ r₁) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (JJ r₀ r₁).domRestrict (intervalRealRestriction h) =
      h ∘ (fun z : JJ r₀ r₁ => (⟨(z.1 : EReal), mem_Icc_of_JJ z.2⟩ : Icc r₀ r₁)) := by
    funext z
    exact R_apply_of_mem h (mem_Icc_of_JJ z.2)
  rw [this]
  exact h.continuous.comp ((continuous_coe_real_ereal.comp continuous_subtype_val).subtype_mk _)

lemma abs_R_sub_le (g1 g2 : C(Icc r₀ r₁, ℝ)) (y : ℝ) :
    |intervalRealRestriction g1 y - intervalRealRestriction g2 y| ≤ ‖g1 - g2‖ := by
  unfold intervalRealRestriction
  by_cases h : (y : EReal) ∈ Icc r₀ r₁
  · rw [dif_pos h, dif_pos h]
    have := ContinuousMap.norm_coe_le_norm (g1 - g2) ⟨y, h⟩
    simpa [Real.norm_eq_abs] using this
  · rw [dif_neg h, dif_neg h]; simp

lemma tendsto_R_pt {h : ℕ → C(Icc r₀ r₁, ℝ)} {h0 : C(Icc r₀ r₁, ℝ)}
    (hh : Tendsto h atTop (𝓝 h0)) (y : ℝ) :
    Tendsto (fun n => intervalRealRestriction (h n) y) atTop
      (𝓝 (intervalRealRestriction h0 y)) := by
  unfold intervalRealRestriction
  by_cases hy : (y : EReal) ∈ Icc r₀ r₁
  · simp only [dif_pos hy]
    exact ((continuous_eval_const _).tendsto _).comp hh
  · simp only [dif_neg hy]; exact tendsto_const_nhds

lemma Ifun_sub (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {G1 G2 : ℝ → ℝ} (h1 : ContinuousOn G1 (JJ r₀ r₁)) (h2 : ContinuousOn G2 (JJ r₀ r₁))
    {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    Ifun a b r G1 y - Ifun a b r G2 y = Ifun a b r (fun w => G1 w - G2 w) y := by
  have hm := continuousOn_mden hr ha hb hpos
  unfold Ifun
  have := intervalIntegral.integral_sub (f := fun w => mden a b r w * G1 w)
    (g := fun w => mden a b r w * G2 w) (intervalIntegrable_JJ (hm.mul h1) hr hy)
    (intervalIntegrable_JJ (hm.mul h2) hr hy)
  rw [← this]
  congr 1; funext w; ring

lemma Kfun_sub (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {G1 G2 : ℝ → ℝ} (h1 : ContinuousOn G1 (JJ r₀ r₁)) (h2 : ContinuousOn G2 (JJ r₀ r₁))
    {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    Kfun a b r G1 y - Kfun a b r G2 y = Kfun a b r (fun w => G1 w - G2 w) y := by
  have hp := continuousOn_pden hr ha hb hpos
  have hI1 := continuousOn_Ifun hr ha hb hpos h1
  have hI2 := continuousOn_Ifun hr ha hb hpos h2
  unfold Kfun
  have := intervalIntegral.integral_sub (f := fun z => pden a b r z * Ifun a b r G1 z)
    (g := fun z => pden a b r z * Ifun a b r G2 z) (intervalIntegrable_JJ (hp.mul hI1) hr hy)
    (intervalIntegrable_JJ (hp.mul hI2) hr hy)
  rw [← this]
  refine intervalIntegral.integral_congr (fun z hz => ?_)
  rw [← mul_sub, Ifun_sub hr ha hb hpos h1 h2 (uIcc_subset_JJ hr hy hz)]

/-- uniform bound on the inner integral, weighted by the speed measure -/
lemma abs_Ifun_le (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {H : ℝ → ℝ} (hH : ContinuousOn H (JJ r₀ r₁)) {ε : ℝ}
    (hε : ∀ w ∈ JJ r₀ r₁, |H w| ≤ ε) {y : ℝ} (hy : y ∈ JJ r₀ r₁) :
    |Ifun a b r H y| ≤ ε * |∫ w in r..y, mden a b r w| := by
  have hm := continuousOn_mden hr ha hb hpos
  unfold Ifun
  have key : ∀ u v : ℝ, u ≤ v → u ∈ JJ r₀ r₁ → v ∈ JJ r₀ r₁ →
      |∫ w in u..v, mden a b r w * H w| ≤ ε * ∫ w in u..v, mden a b r w := by
    intro u v huv hu hv
    calc |∫ w in u..v, mden a b r w * H w| ≤ ∫ w in u..v, |mden a b r w * H w| :=
          intervalIntegral.abs_integral_le_integral_abs huv
      _ ≤ ∫ w in u..v, ε * mden a b r w := by
          apply intervalIntegral.integral_mono_on huv
            (intervalIntegrable_JJ (hm.mul hH).abs hu hv)
            (intervalIntegrable_JJ (continuousOn_const.mul hm) hu hv)
          intro w hw
          have hwJ := mem_JJ_of_between hu hv hw.1 hw.2
          simp only [Pi.mul_apply]
          rw [abs_mul, abs_of_pos (mden_pos hpos hwJ), mul_comm]
          exact mul_le_mul_of_nonneg_right (hε w hwJ) (mden_pos hpos hwJ).le
      _ = ε * ∫ w in u..v, mden a b r w := intervalIntegral.integral_const_mul _ _
  rcases le_total r y with h | h
  · have := key r y h hr hy
    have hnn : 0 ≤ ∫ w in r..y, mden a b r w :=
      intervalIntegral.integral_nonneg h (fun w hw => (mden_pos hpos (mem_JJ_of_between hr hy hw.1 hw.2)).le)
    rwa [abs_of_nonneg hnn]
  · have := key y r h hy hr
    have hnn : 0 ≤ ∫ w in y..r, mden a b r w :=
      intervalIntegral.integral_nonneg h (fun w hw => (mden_pos hpos (mem_JJ_of_between hy hr hw.1 hw.2)).le)
    rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_symm y r, abs_neg,
      abs_of_nonneg hnn]
    exact this

/-- crude bound on the double integral -/
lemma abs_Kfun_le (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {y : ℝ} (hy : y ∈ JJ r₀ r₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℝ → ℝ), ContinuousOn H (JJ r₀ r₁) →
      ∀ ε : ℝ, (∀ w ∈ JJ r₀ r₁, |H w| ≤ ε) → |Kfun a b r H y| ≤ C * ε := by
  have hp := continuousOn_pden hr ha hb hpos
  have hm := continuousOn_mden hr ha hb hpos
  obtain ⟨Mp, hMp⟩ := (isCompact_uIcc (a := r) (b := y)).exists_bound_of_continuousOn
    (hp.mono (uIcc_subset_JJ hr hy))
  obtain ⟨Mm, hMm⟩ := (isCompact_uIcc (a := r) (b := y)).exists_bound_of_continuousOn
    (hm.mono (uIcc_subset_JJ hr hy))
  have hMp0 : 0 ≤ Mp := le_trans (norm_nonneg _) (hMp r left_mem_uIcc)
  have hMm0 : 0 ≤ Mm := le_trans (norm_nonneg _) (hMm r left_mem_uIcc)
  refine ⟨Mp * Mm * |y - r| * |y - r|, by positivity, fun H hH ε hε => ?_⟩
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε r hr)
  have hI : ∀ z ∈ uIcc r y, |Ifun a b r H z| ≤ Mm * ε * |y - r| := by
    intro z hz
    unfold Ifun
    have h1 : ∀ w ∈ Ι r z, ‖mden a b r w * H w‖ ≤ Mm * ε := by
      intro w hw
      have hw' : w ∈ uIcc r y := uIcc_subset_uIcc left_mem_uIcc hz (uIoc_subset_uIcc hw)
      rw [norm_mul]
      exact mul_le_mul (hMm w hw') (by rw [Real.norm_eq_abs]; exact hε w (uIcc_subset_JJ hr hy hw'))
        (norm_nonneg _) hMm0
    have := intervalIntegral.norm_integral_le_of_norm_le_const h1
    rw [Real.norm_eq_abs] at this
    refine le_trans this (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact abs_sub_left_of_mem_uIcc hz
  unfold Kfun
  have h2 : ∀ z ∈ Ι r y, ‖pden a b r z * Ifun a b r H z‖ ≤ Mp * (Mm * ε * |y - r|) := by
    intro z hz
    have hz' := uIoc_subset_uIcc hz
    rw [norm_mul, Real.norm_eq_abs (Ifun a b r H z)]
    exact mul_le_mul (hMp z hz') (hI z hz') (abs_nonneg _) hMp0
  have := intervalIntegral.norm_integral_le_of_norm_le_const h2
  rw [Real.norm_eq_abs] at this
  calc |∫ z in r..y, pden a b r z * Ifun a b r H z| ≤ Mp * (Mm * ε * |y - r|) * |y - r| := this
    _ = Mp * Mm * |y - r| * |y - r| * ε := by ring

end More

/-! ## Clamping and flat functions -/

section Flat

lemma coe_max' (a b : ℝ) : ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) :=
  EReal.coe_strictMono.monotone.map_max

lemma coe_min' (a b : ℝ) : ((min a b : ℝ) : EReal) = min (a : EReal) (b : EReal) :=
  EReal.coe_strictMono.monotone.map_min

/-- clamp an extended real into `[c, d]` and read it as a real -/
noncomputable def κ (c d : ℝ) (z : EReal) : ℝ := (max (c : EReal) (min (d : EReal) z)).toReal

lemma clamp_ne_bot (c d : ℝ) (z : EReal) : max (c : EReal) (min (d : EReal) z) ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) (le_max_left _ _)

lemma clamp_ne_top (c d : ℝ) (z : EReal) : max (c : EReal) (min (d : EReal) z) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (EReal.coe_ne_top (max c d))
  apply max_le
  · exact EReal.coe_le_coe_iff.2 (le_max_left _ _)
  · exact le_trans (min_le_left _ _) (EReal.coe_le_coe_iff.2 (le_max_right _ _))

lemma κ_coe (c d : ℝ) (z : EReal) :
    ((κ c d z : ℝ) : EReal) = max (c : EReal) (min (d : EReal) z) :=
  EReal.coe_toReal (clamp_ne_top c d z) (clamp_ne_bot c d z)

lemma κ_of_le {c d : ℝ} {z : EReal} (hz : z ≤ c) : κ c d z = c := by
  have : max (c : EReal) (min (d : EReal) z) = c :=
    max_eq_left (le_trans (min_le_right _ _) hz)
  unfold κ; rw [this]; rfl

lemma κ_of_ge {c d : ℝ} (hcd : c ≤ d) {z : EReal} (hz : (d : EReal) ≤ z) : κ c d z = d := by
  have : max (c : EReal) (min (d : EReal) z) = d := by
    rw [min_eq_left hz]; exact max_eq_right (EReal.coe_le_coe_iff.2 hcd)
  unfold κ; rw [this]; rfl

lemma κ_real (c d y : ℝ) : κ c d y = max c (min d y) := by
  have := κ_coe c d y
  have h2 : ((max c (min d y) : ℝ) : EReal) = max (c : EReal) (min (d : EReal) (y : EReal)) := by
    rw [coe_max', coe_min']
  exact EReal.coe_injective (this.trans h2.symm)

lemma κ_mem {c d : ℝ} (hcd : c ≤ d) (z : EReal) : κ c d z ∈ Icc c d := by
  refine ⟨?_, ?_⟩
  · rw [← EReal.coe_le_coe_iff, κ_coe]; exact le_max_left _ _
  · rw [← EReal.coe_le_coe_iff, κ_coe]
    exact max_le (EReal.coe_le_coe_iff.2 hcd) (min_le_left _ _)

lemma continuous_κ (c d : ℝ) : Continuous (κ c d) := by
  have h1 : Continuous fun z : EReal => max (c : EReal) (min (d : EReal) z) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact EReal.continuousOn_toReal.comp_continuous h1
    (fun z => by simp [clamp_ne_bot, clamp_ne_top])

/-- derivatives of a `C²` function vanish where it is constant on a left ray -/
lemma flat_left_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {c : ℝ} (h : ∀ y, y ≤ c → φ y = φ c)
    {y : ℝ} (hy : y ≤ c) : deriv φ y = 0 ∧ deriv (deriv φ) y = 0 := by
  have hd1 : ContDiff ℝ 1 (deriv φ) := hφ.iterate_deriv' 1 1
  have hc1 : Continuous (deriv φ) := hd1.continuous
  have hc2 : Continuous (deriv (deriv φ)) := hd1.continuous_deriv le_rfl
  have hlt : ∀ z, z < c → deriv φ z = 0 ∧ deriv (deriv φ) z = 0 := by
    intro z hz
    have hev : φ =ᶠ[𝓝 z] fun _ => φ c := by
      filter_upwards [Iio_mem_nhds hz] with w hw using h w hw.le
    have hd : ∀ w, w < c → deriv φ w = 0 := by
      intro w hw
      have hev' : φ =ᶠ[𝓝 w] fun _ => φ c := by
        filter_upwards [Iio_mem_nhds hw] with v hv using h v hv.le
      rw [hev'.deriv_eq]; simp
    refine ⟨hd z hz, ?_⟩
    have : deriv φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hz] with w hw using hd w hw
    rw [this.deriv_eq]; simp
  rcases hy.lt_or_eq with hy | hy
  · exact hlt y hy
  · subst hy
    have e1 : ∀ᶠ z in 𝓝[<] y, deriv φ z = 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz using (hlt z hz).1
    have e2 : ∀ᶠ z in 𝓝[<] y, deriv (deriv φ) z = 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz using (hlt z hz).2
    refine ⟨tendsto_nhds_unique (hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (EventuallyEq.symm e1)),
      tendsto_nhds_unique (hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (EventuallyEq.symm e2))⟩

lemma flat_right_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {d : ℝ} (h : ∀ y, d ≤ y → φ y = φ d)
    {y : ℝ} (hy : d ≤ y) : deriv φ y = 0 ∧ deriv (deriv φ) y = 0 := by
  have hd1 : ContDiff ℝ 1 (deriv φ) := hφ.iterate_deriv' 1 1
  have hc1 : Continuous (deriv φ) := hd1.continuous
  have hc2 : Continuous (deriv (deriv φ)) := hd1.continuous_deriv le_rfl
  have hgt : ∀ z, d < z → deriv φ z = 0 ∧ deriv (deriv φ) z = 0 := by
    intro z hz
    have hd : ∀ w, d < w → deriv φ w = 0 := by
      intro w hw
      have hev' : φ =ᶠ[𝓝 w] fun _ => φ d := by
        filter_upwards [Ioi_mem_nhds hw] with v hv using h v hv.le
      rw [hev'.deriv_eq]; simp
    refine ⟨hd z hz, ?_⟩
    have : deriv φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hz] with w hw using hd w hw
    rw [this.deriv_eq]; simp
  rcases hy.lt_or_eq with hy | hy
  · exact hgt y hy
  · subst hy
    have e1 : ∀ᶠ z in 𝓝[>] d, deriv φ z = 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz using (hgt z hz).1
    have e2 : ∀ᶠ z in 𝓝[>] d, deriv (deriv φ) z = 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz using (hgt z hz).2
    refine ⟨tendsto_nhds_unique (hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (EventuallyEq.symm e1)),
      tendsto_nhds_unique (hc2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (EventuallyEq.symm e2))⟩

end Flat

section C2

/-- `C²` from explicit first and second derivatives on an open set -/
lemma contDiffOn_two_of_hasDeriv {I : Set ℝ} (hI : IsOpen I) {ψ v w : ℝ → ℝ}
    (h1 : ∀ t ∈ I, HasDerivAt ψ (v t) t) (h2 : ∀ t ∈ I, HasDerivAt v (w t) t)
    (hw : ContinuousOn w I) :
    ContDiffOn ℝ 2 ψ I ∧ (∀ t ∈ I, deriv ψ t = v t) ∧ (∀ t ∈ I, deriv (deriv ψ) t = w t) := by
  have hd1 : ∀ t ∈ I, deriv ψ t = v t := fun t ht => (h1 t ht).deriv
  have hev : ∀ t ∈ I, deriv ψ =ᶠ[𝓝 t] v := fun t ht => by
    filter_upwards [hI.mem_nhds ht] with z hz using hd1 z hz
  have hd2 : ∀ t ∈ I, deriv (deriv ψ) t = w t := fun t ht => by
    rw [(hev t ht).deriv_eq]; exact (h2 t ht).deriv
  refine ⟨?_, hd1, hd2⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
  refine ⟨fun t ht => (h1 t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
  refine ⟨fun t ht => ((hev t ht).differentiableAt_iff.2 (h2 t ht).differentiableAt).differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hw.congr hd2

end C2

section Tests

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

lemma tests_snd_right (hr : r ∈ JJ r₀ r₁) :
    (diffusionBoundaryTests a b r r₁).2 =
      ∫⁻ z in SR r₁ r, ENNReal.ofReal (|Pfun a b r z| * mden a b r z) := by
  unfold diffusionBoundaryTests
  have hmin : min r₁ (r : EReal) = r := min_eq_right hr.2.le
  have hmax : max r₁ (r : EReal) = r₁ := max_eq_left hr.2.le
  simp only [hmin, hmax]
  have hset : {x : ℝ | (r : EReal) < (x : EReal) ∧ (x : EReal) < r₁} = SR r₁ r := by
    ext x; simp [SR, EReal.coe_lt_coe_iff]
  rw [hset]
  rfl

lemma tests_snd_left (hr : r ∈ JJ r₀ r₁) :
    (diffusionBoundaryTests a b r r₀).2 =
      ∫⁻ z in SL r₀ r, ENNReal.ofReal (|Pfun a b r z| * mden a b r z) := by
  unfold diffusionBoundaryTests
  have hmin : min r₀ (r : EReal) = r₀ := min_eq_left hr.1.le
  have hmax : max r₀ (r : EReal) = r := max_eq_right hr.1.le
  simp only [hmin, hmax]
  have hset : {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r} = SL r₀ r := by
    ext x; simp [SL, EReal.coe_lt_coe_iff]
  rw [hset]
  rfl

lemma partial_le_lintegral {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁)) {S : Set ℝ}
    {x y : ℝ} (hx : x ∈ JJ r₀ r₁) (hy : y ∈ JJ r₀ r₁) (hxy : x ≤ y) (hS : Ioc x y ⊆ S)
    (hnn : ∀ z ∈ Ioc x y, 0 ≤ φ z) :
    ENNReal.ofReal (∫ z in x..y, φ z) ≤ ∫⁻ z in S, ENNReal.ofReal (φ z) := by
  have hint : IntegrableOn φ (Ioc x y) :=
    ((hφ.mono (Icc_subset_JJ hx hy)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le hxy, ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioc).mono hnn)]
  exact lintegral_mono_set hS

lemma reg_bound_right (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (hv : (diffusionBoundaryTests a b r r₁).2 < ∞) :
    ∃ M, ∀ y ∈ SR r₁ r, ∫ w in r..y, mden a b r w ≤ M := by
  have hm := continuousOn_mden hr ha hb hpos
  have hp := continuousOn_pden hr ha hb hpos
  obtain ⟨x1, hx1⟩ := exists_SR hr.2
  have hx1J : x1 ∈ JJ r₀ r₁ := SR_subset hr hx1
  set c := Pfun a b r x1 with hc
  have hcpos : 0 < c :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_JJ hp hr hx1J)
      (fun _ _ => pden_pos) hx1.1
  set A := ∫ w in r..x1, mden a b r w
  set V := (diffusionBoundaryTests a b r r₁).2.toReal
  refine ⟨A + V / c, fun y hy => ?_⟩
  have hyJ : y ∈ JJ r₀ r₁ := SR_subset hr hy
  have hVnn : 0 ≤ V / c := div_nonneg ENNReal.toReal_nonneg hcpos.le
  rcases le_or_gt y x1 with h | h
  · have : ∫ w in r..y, mden a b r w ≤ A := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_JJ hm hr hyJ) (intervalIntegrable_JJ hm hyJ hx1J)
      have : 0 ≤ ∫ w in y..x1, mden a b r w := intervalIntegral.integral_nonneg h
        (fun w hw => (mden_pos hpos (mem_JJ_of_between hyJ hx1J hw.1 hw.2)).le)
      linarith
    linarith
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_JJ hm hr hx1J) (intervalIntegrable_JJ hm hx1J hyJ)
    have hPge : ∀ z ∈ Icc x1 y, c ≤ |Pfun a b r z| := by
      intro z hz
      have hzJ := mem_JJ_of_between hx1J hyJ hz.1 hz.2
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_JJ hp hr hx1J) (intervalIntegrable_JJ hp hx1J hzJ)
      have h3 : 0 ≤ ∫ w in x1..z, pden a b r w :=
        intervalIntegral.integral_nonneg hz.1 (fun _ _ => pden_pos.le)
      have : c ≤ Pfun a b r z := by unfold Pfun at *; linarith
      exact le_trans this (le_abs_self _)
    have hcont : ContinuousOn (fun z => |Pfun a b r z| * mden a b r z) (JJ r₀ r₁) :=
      (continuousOn_primitive hp hr).abs.mul hm
    have h1 : c * ∫ w in x1..y, mden a b r w ≤ ∫ w in x1..y, |Pfun a b r w| * mden a b r w := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on h.le
        (intervalIntegrable_JJ (continuousOn_const.mul hm) hx1J hyJ)
        (intervalIntegrable_JJ hcont hx1J hyJ)
      intro w hw
      exact mul_le_mul_of_nonneg_right (hPge w hw)
        (mden_pos hpos (mem_JJ_of_between hx1J hyJ hw.1 hw.2)).le
    have h2 : ∫ w in x1..y, |Pfun a b r w| * mden a b r w ≤ V := by
      have := partial_le_lintegral hcont hx1J hyJ h.le
        (S := SR r₁ r) (fun z hz => ⟨lt_trans hx1.1 hz.1,
          lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hz.2) hy.2⟩)
        (fun z hz => mul_nonneg (abs_nonneg _)
          (mden_pos hpos (mem_JJ_of_between hx1J hyJ hz.1.le hz.2)).le)
      rw [← tests_snd_right hr] at this
      exact (ENNReal.ofReal_le_iff_le_toReal hv.ne).1 this
    have h3 : ∫ w in x1..y, mden a b r w ≤ V / c := by
      rw [le_div_iff₀ hcpos]; linarith
    linarith

lemma reg_bound_left (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (hv : (diffusionBoundaryTests a b r r₀).2 < ∞) :
    ∃ M, ∀ y ∈ SL r₀ r, ∫ w in y..r, mden a b r w ≤ M := by
  have hm := continuousOn_mden hr ha hb hpos
  have hp := continuousOn_pden hr ha hb hpos
  obtain ⟨x1, hx1⟩ := exists_SL hr.1
  have hx1J : x1 ∈ JJ r₀ r₁ := SL_subset hr hx1
  set c := ∫ w in x1..r, pden a b r w with hc
  have hcpos : 0 < c :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_JJ hp hx1J hr)
      (fun _ _ => pden_pos) hx1.2
  set A := ∫ w in x1..r, mden a b r w
  set V := (diffusionBoundaryTests a b r r₀).2.toReal
  refine ⟨A + V / c, fun y hy => ?_⟩
  have hyJ : y ∈ JJ r₀ r₁ := SL_subset hr hy
  have hVnn : 0 ≤ V / c := div_nonneg ENNReal.toReal_nonneg hcpos.le
  rcases le_or_gt x1 y with h | h
  · have : ∫ w in y..r, mden a b r w ≤ A := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_JJ hm hx1J hyJ) (intervalIntegrable_JJ hm hyJ hr)
      have : 0 ≤ ∫ w in x1..y, mden a b r w := intervalIntegral.integral_nonneg h
        (fun w hw => (mden_pos hpos (mem_JJ_of_between hx1J hyJ hw.1 hw.2)).le)
      linarith
    linarith
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_JJ hm hyJ hx1J) (intervalIntegrable_JJ hm hx1J hr)
    have hPge : ∀ z ∈ Icc y x1, c ≤ |Pfun a b r z| := by
      intro z hz
      have hzJ := mem_JJ_of_between hyJ hx1J hz.1 hz.2
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_JJ hp hzJ hx1J) (intervalIntegrable_JJ hp hx1J hr)
      have h3 : 0 ≤ ∫ w in z..x1, pden a b r w :=
        intervalIntegral.integral_nonneg hz.2 (fun _ _ => pden_pos.le)
      have : c ≤ -Pfun a b r z := by
        unfold Pfun
        rw [intervalIntegral.integral_symm, neg_neg]
        linarith
      exact le_trans this (neg_le_abs _)
    have hcont : ContinuousOn (fun z => |Pfun a b r z| * mden a b r z) (JJ r₀ r₁) :=
      (continuousOn_primitive hp hr).abs.mul hm
    have h1 : c * ∫ w in y..x1, mden a b r w ≤ ∫ w in y..x1, |Pfun a b r w| * mden a b r w := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on h.le
        (intervalIntegrable_JJ (continuousOn_const.mul hm) hyJ hx1J)
        (intervalIntegrable_JJ hcont hyJ hx1J)
      intro w hw
      exact mul_le_mul_of_nonneg_right (hPge w hw)
        (mden_pos hpos (mem_JJ_of_between hyJ hx1J hw.1 hw.2)).le
    have h2 : ∫ w in y..x1, |Pfun a b r w| * mden a b r w ≤ V := by
      have := partial_le_lintegral hcont hyJ hx1J h.le
        (S := SL r₀ r) (fun z hz => ⟨lt_of_lt_of_le hy.1 (EReal.coe_le_coe_iff.2 hz.1.le),
          lt_of_le_of_lt hz.2 hx1.2⟩)
        (fun z hz => mul_nonneg (abs_nonneg _)
          (mden_pos hpos (mem_JJ_of_between hyJ hx1J hz.1.le hz.2)).le)
      rw [← tests_snd_left hr] at this
      exact (ENNReal.ofReal_le_iff_le_toReal hv.ne).1 this
    have h3 : ∫ w in y..x1, mden a b r w ≤ V / c := by
      rw [le_div_iff₀ hcpos]; linarith
    linarith


/-- tail integrals of an integrable function vanish at the right endpoint -/
lemma tail_tendsto_zero {r₀ r₁ : EReal} {x0 : ℝ} {k : ℝ → ℝ}
    (hk : IntegrableOn k (SR r₁ x0)) (hx0 : (x0 : EReal) < r₁) :
    Tendsto (fun x => ∫ z in SR r₁ x, k z) (FF r₀ r₁ r₁) (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ z : ℝ, (0 : ℝ) := by simp
  rw [h0]
  have heq : ∀ x, ∫ z in SR r₁ x, k z = ∫ z, (SR r₁ x).indicator k z :=
    fun x => (integral_indicator (measurableSet_SR r₁ x)).symm
  simp_rw [heq]
  apply tendsto_integral_filter_of_dominated_convergence ((SR r₁ x0).indicator (fun z => |k z|))
  · filter_upwards [eventually_SR (r₀ := r₀) hx0] with x hx
    exact ((integrable_indicator_iff (measurableSet_SR r₁ x)).2
      (hk.mono_set (SR_mono hx))).aestronglyMeasurable
  · filter_upwards [eventually_SR (r₀ := r₀) hx0] with x hx
    refine ae_of_all _ (fun z => ?_)
    by_cases hz : z ∈ SR r₁ x
    · rw [indicator_of_mem hz, indicator_of_mem (SR_mono hx hz), Real.norm_eq_abs]
    · rw [indicator_of_notMem hz, norm_zero]
      exact indicator_nonneg (fun _ _ => abs_nonneg _) z
  · exact (integrable_indicator_iff (measurableSet_SR r₁ x0)).2 hk.abs
  · refine ae_of_all _ (fun z => ?_)
    apply tendsto_const_nhds.congr'
    by_cases hz : (z : EReal) < r₁
    · filter_upwards [eventually_SR (r₀ := r₀) hz] with x hx
      rw [indicator_of_notMem (fun h => lt_irrefl _ (lt_trans h.1 hx.1))]
    · filter_upwards [JJ_mem_FF r₀ r₁ r₁] with x _
      rw [indicator_of_notMem (fun h => hz h.2)]

/-- integrability from a finite lower integral -/
lemma integrableOn_of_lintegral {r₀ r₁ : EReal} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (JJ r₀ r₁))
    {S : Set ℝ} (hS : S ⊆ JJ r₀ r₁) (hmeas : MeasurableSet S) (hnn : ∀ z ∈ S, 0 ≤ φ z)
    (hfin : ∫⁻ z in S, ENNReal.ofReal (φ z) < ∞) : IntegrableOn φ S := by
  refine ⟨(hφ.mono hS).aestronglyMeasurable hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem hmeas).mono hnn)]
  exact hfin

/-- antitone bounded below on a right final interval: limit exists -/
lemma tendsto_of_antitoneOn_SR {r₀ r₁ : EReal} {x0 : ℝ} (hx0 : (x0 : EReal) < r₁) {f : ℝ → ℝ}
    (hf : AntitoneOn f (SR r₁ x0)) {m : ℝ} (hm : ∀ y ∈ SR r₁ x0, m ≤ f y) :
    Tendsto f (FF r₀ r₁ r₁) (𝓝 (sInf (f '' SR r₁ x0))) := by
  obtain ⟨y0, hy0⟩ := exists_SR hx0
  have hne : (f '' SR r₁ x0).Nonempty := ⟨f y0, y0, hy0, rfl⟩
  have hbdd : BddBelow (f '' SR r₁ x0) := ⟨m, by rintro _ ⟨y, hy, rfl⟩; exact hm y hy⟩
  rw [tendsto_order]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [eventually_SR (r₀ := r₀) hx0] with y hy
    exact lt_of_lt_of_le hc (csInf_le hbdd ⟨y, hy, rfl⟩)
  · obtain ⟨_, ⟨y1, hy1, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne hc
    filter_upwards [eventually_SR (r₀ := r₀) hy1.2] with y hy
    exact lt_of_le_of_lt (hf hy1 (SR_mono hy1 hy) hy.1.le) hlt

/-- monotone bounded above on a right final interval: limit exists -/
lemma tendsto_of_monotoneOn_SR {r₀ r₁ : EReal} {x0 : ℝ} (hx0 : (x0 : EReal) < r₁) {f : ℝ → ℝ}
    (hf : MonotoneOn f (SR r₁ x0)) {M : ℝ} (hM : ∀ y ∈ SR r₁ x0, f y ≤ M) :
    Tendsto f (FF r₀ r₁ r₁) (𝓝 (sSup (f '' SR r₁ x0))) := by
  obtain ⟨y0, hy0⟩ := exists_SR hx0
  have hne : (f '' SR r₁ x0).Nonempty := ⟨f y0, y0, hy0, rfl⟩
  have hbdd : BddAbove (f '' SR r₁ x0) := ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact hM y hy⟩
  rw [tendsto_order]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨_, ⟨y1, hy1, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne hc
    filter_upwards [eventually_SR (r₀ := r₀) hy1.2] with y hy
    exact lt_of_lt_of_le hlt (hf hy1 (SR_mono hy1 hy) hy.1.le)
  · filter_upwards [eventually_SR (r₀ := r₀) hx0] with y hy
    exact lt_of_le_of_lt (le_csSup hbdd ⟨y, hy, rfl⟩) hc

end Tests

section Extend

/-- an interior function with limits at both ends extends to the compact interval -/
lemma extend_C {r₀ r₁ : EReal} (hends : r₀ < r₁) {F : ℝ → ℝ} (hF : ContinuousOn F (JJ r₀ r₁))
    {L₀ L₁ : ℝ} (h0 : Tendsto F (FF r₀ r₁ r₀) (𝓝 L₀)) (h1 : Tendsto F (FF r₀ r₁ r₁) (𝓝 L₁)) :
    ∃ f : C(Icc r₀ r₁, ℝ), ∀ y ∈ JJ r₀ r₁, intervalRealRestriction f y = F y := by
  set fe : EReal → ℝ := fun z => if z = r₀ then L₀ else if z = r₁ then L₁ else F z.toReal
    with hfe
  have hIoo : ∀ z ∈ Ioo r₀ r₁, fe z = F z.toReal := fun z hz => by
    simp only [hfe, if_neg hz.1.ne', if_neg hz.2.ne]
  have hcoe : ∀ z ∈ Ioo r₀ r₁, ((z.toReal : ℝ) : EReal) = z := fun z hz =>
    EReal.coe_toReal (ne_top_of_lt hz.2) (ne_bot_of_gt hz.1)
  have hside : ∀ e : EReal, Tendsto F (FF r₀ r₁ e) (𝓝 (fe e)) →
      Tendsto fe (𝓝[Ioo r₀ r₁] e) (𝓝 (fe e)) := by
    intro e he
    have ht : Tendsto EReal.toReal (𝓝[Ioo r₀ r₁] e) (FF r₀ r₁ e) := by
      unfold FF
      rw [tendsto_comap_iff]
      refine tendsto_id.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      simp [Function.comp, hcoe z hz]
    refine (he.comp ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hIoo z hz).symm
  have hfe0 : fe r₀ = L₀ := by simp [hfe]
  have hfe1 : fe r₁ = L₁ := by simp [hfe, hends.ne']
  have hcont : ContinuousOn fe (Icc r₀ r₁) := by
    intro z hz
    rcases eq_or_ne z r₀ with rfl | h0'
    · have hIcc : Icc z r₁ = insert z (Ioo z r₁ ∪ {r₁}) := by
        ext w; simp only [mem_Icc, mem_insert_iff, mem_union, mem_Ioo, mem_singleton_iff]
        constructor
        · rintro ⟨h1', h2'⟩
          rcases h1'.lt_or_eq with h | h
          · rcases h2'.lt_or_eq with h' | h'
            · exact Or.inr (Or.inl ⟨h, h'⟩)
            · exact Or.inr (Or.inr h')
          · exact Or.inl h.symm
        · rintro (h | ⟨h1', h2'⟩ | h)
          · exact ⟨h.symm.le, h ▸ hends.le⟩
          · exact ⟨h1'.le, h2'.le⟩
          · exact ⟨h ▸ hends.le, h.le⟩
      rw [ContinuousWithinAt, hIcc, nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_nhds _ _, ?_⟩
      rw [nhdsWithin_union, tendsto_sup]
      refine ⟨hside z (by rw [hfe0]; exact h0), ?_⟩
      have : z ∉ closure ({r₁} : Set EReal) := by
        rw [closure_singleton]; exact hends.ne
      exact continuousWithinAt_of_notMem_closure this
    rcases eq_or_ne z r₁ with rfl | h1'
    · have hIcc : Icc r₀ z = insert z (Ioo r₀ z ∪ {r₀}) := by
        ext w; simp only [mem_Icc, mem_insert_iff, mem_union, mem_Ioo, mem_singleton_iff]
        constructor
        · rintro ⟨h1', h2'⟩
          rcases h2'.lt_or_eq with h | h
          · rcases h1'.lt_or_eq with h' | h'
            · exact Or.inr (Or.inl ⟨h', h⟩)
            · exact Or.inr (Or.inr h'.symm)
          · exact Or.inl h
        · rintro (h | ⟨h1', h2'⟩ | h)
          · exact ⟨h ▸ hends.le, h.le⟩
          · exact ⟨h1'.le, h2'.le⟩
          · exact ⟨h.symm.le, h ▸ hends.le⟩
      rw [ContinuousWithinAt, hIcc, nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_nhds _ _, ?_⟩
      rw [nhdsWithin_union, tendsto_sup]
      refine ⟨hside z (by rw [hfe1]; exact h1), ?_⟩
      have : z ∉ closure ({r₀} : Set EReal) := by
        rw [closure_singleton]; exact hends.ne'
      exact continuousWithinAt_of_notMem_closure this
    · have hzI : z ∈ Ioo r₀ r₁ := ⟨lt_of_le_of_ne hz.1 (Ne.symm h0'), lt_of_le_of_ne hz.2 h1'⟩
      have hzt : z.toReal ∈ JJ r₀ r₁ := by
        rw [JJ, mem_ofPred_eq, hcoe z hzI]; exact hzI
      have hca : ContinuousAt (fun w => F w.toReal) z :=
        (hF.continuousAt (JJ_mem_nhds hzt)).comp
          (EReal.continuousOn_toReal.continuousAt (by
            apply IsOpen.mem_nhds
            · exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
            · simp [ne_top_of_lt hzI.2, ne_bot_of_gt hzI.1]))
      have hev : fe =ᶠ[𝓝 z] fun w => F w.toReal := by
        filter_upwards [isOpen_Ioo.mem_nhds hzI] with w hw using hIoo w hw
      exact (hca.congr hev.symm).continuousWithinAt
  refine ⟨⟨fun x => fe x.1, continuousOn_iff_continuous_domRestrict.1 hcont⟩, fun y hy => ?_⟩
  rw [R_apply_of_mem _ (mem_Icc_of_JJ hy)]
  show fe y = F y
  rw [hIoo y hy]
  simp

end Extend

end EKAux


open Filter MeasureTheory Set
open scoped Topology ENNReal Interval

namespace EKRange
open EthierKurtz EKAux

variable {r₀ r₁ : EReal} {a b : ℝ → ℝ} {r : ℝ}

/-- admissibility of an interior function at endpoint `i` -/
def Good (r₀ r₁ : EReal) (a b : ℝ → ℝ) (r : ℝ) (q : Fin 2 → ℝ) (i : Fin 2) (ψ : ℝ → ℝ) : Prop :=
  ∃ ℓ : ℝ, Tendsto ψ (FF r₀ r₁ (if i = 0 then r₀ else r₁)) (𝓝 ℓ) ∧
    ((diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).1 < ∞ →
      (diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).2 = ∞ → ℓ = 0) ∧
    ((diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).1 < ∞ →
      (diffusionBoundaryTests a b r (if i = 0 then r₀ else r₁)).2 < ∞ → ∃ L : ℝ,
      Tendsto (fun x => Real.exp (boundaryDriftPrimitive a b r x) * deriv ψ x)
        (FF r₀ r₁ (if i = 0 then r₀ else r₁)) (𝓝 L) ∧
      q i * ℓ = (if i = 0 then 1 else -1) * (1 - q i) * L)

/-- membership from local descriptions near both endpoints -/
lemma mem_of_local (q : Fin 2 → ℝ) (f g : C(Icc r₀ r₁, ℝ))
    (hC : ContDiffOn ℝ 2 (intervalRealRestriction f) (JJ r₀ r₁))
    (he : ∀ x ∈ JJ r₀ r₁, intervalRealRestriction g x =
      a x / 2 * deriv (deriv (intervalRealRestriction f)) x +
        b x * deriv (intervalRealRestriction f) x)
    (hbd : ∀ i : Fin 2, ∃ (κ : ℝ) (ψ : ℝ → ℝ), Good r₀ r₁ a b r q i ψ ∧
      ∀ᶠ y in FF r₀ r₁ (if i = 0 then r₀ else r₁), intervalRealRestriction g y = κ * ψ y ∧
        Real.exp (boundaryDriftPrimitive a b r y) * deriv (intervalRealRestriction f) y =
          κ * (Real.exp (boundaryDriftPrimitive a b r y) * deriv ψ y)) :
    (f, g) ∈ boundaryDiffusionGraph r₀ r₁ a b r q := by
  rw [mem_iff]
  refine ⟨hC, he, fun i => ?_⟩
  obtain ⟨κ, ψ, ⟨ℓ, hℓ, hexit, hreg⟩, hev⟩ := hbd i
  have tg : Tendsto (intervalRealRestriction g) (FF r₀ r₁ (if i = 0 then r₀ else r₁)) (𝓝 (κ * ℓ)) :=
    (hℓ.const_mul κ).congr' (hev.mono fun y hy => hy.1.symm)
  refine ⟨fun hu hv => ?_, fun hu hv => ?_⟩
  · rw [hexit hu hv, mul_zero] at tg; exact tg
  · obtain ⟨L, hL, hrel⟩ := hreg hu hv
    refine ⟨κ * L, κ * ℓ, tg, (hL.const_mul κ).congr' (hev.mono fun y hy => hy.2.symm), ?_⟩
    calc q i * (κ * ℓ) = κ * (q i * ℓ) := by ring
      _ = _ := by rw [hrel]; ring


/-- the Wronskian of the two admissible solutions does not vanish -/
lemma wronskian_ne (hends : r₀ < r₁) (hr : r₀ < (r : EReal) ∧ (r : EReal) < r₁)
    (ha : ContinuousOn a {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hb : ContinuousOn b {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (q : Fin 2 → ℝ)
    (hq : ∀ i : Fin 2,
      let e := if i = 0 then r₀ else r₁
      let uv := diffusionBoundaryTests a b r e
      uv.1 < ∞ → uv.2 < ∞ → q i ∈ Set.Icc (0 : ℝ) 1)
    {ψ₀ ψ₁ : ℝ → ℝ}
    (hC₀ : ContDiffOn ℝ 2 ψ₀ (JJ r₀ r₁))
    (he₀ : ∀ x ∈ JJ r₀ r₁, ψ₀ x = a x / 2 * deriv (deriv ψ₀) x + b x * deriv ψ₀ x)
    (hnz₀ : ∃ x ∈ JJ r₀ r₁, ψ₀ x ≠ 0) (hg₀ : Good r₀ r₁ a b r q 0 ψ₀)
    (hC₁ : ContDiffOn ℝ 2 ψ₁ (JJ r₀ r₁))
    (he₁ : ∀ x ∈ JJ r₀ r₁, ψ₁ x = a x / 2 * deriv (deriv ψ₁) x + b x * deriv ψ₁ x)
    (hnz₁ : ∃ x ∈ JJ r₀ r₁, ψ₁ x ≠ 0) (hg₁ : Good r₀ r₁ a b r q 1 ψ₁) :
    ψ₁ r * deriv ψ₀ r - ψ₀ r * deriv ψ₁ r ≠ 0 := by
  intro hW
  have hrJ : r ∈ JJ r₀ r₁ := hr
  obtain ⟨-, huniq⟩ := boundaryDiffusion_homog_ivp r₀ r₁ a b ha hb hpos
  have huJ := huniq (JJ r₀ r₁) (isOpen_JJ r₀ r₁) ⟨fun x hx y hy => Icc_subset_JJ hx hy⟩ le_rfl r hrJ
  have hzero : ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 2 ψ (JJ r₀ r₁) →
      (∀ x ∈ JJ r₀ r₁, ψ x = a x / 2 * deriv (deriv ψ) x + b x * deriv ψ x) →
      ψ r = 0 → deriv ψ r = 0 → ∀ x ∈ JJ r₀ r₁, ψ x = 0 := by
    intro ψ hC he h0 h1 x hx
    exact huJ ψ (fun _ => 0) hC contDiffOn_const he (fun x _ => by simp) h0 (by rw [h1]; simp) x hx
  have hdata : ¬ (ψ₀ r = 0 ∧ deriv ψ₀ r = 0) := by
    rintro ⟨h0, h1⟩
    obtain ⟨x, hx, hne⟩ := hnz₀
    exact hne (hzero ψ₀ hC₀ he₀ h0 h1 x hx)
  obtain ⟨c0, hc01, hc02⟩ : ∃ c0 : ℝ, ψ₁ r = c0 * ψ₀ r ∧ deriv ψ₁ r = c0 * deriv ψ₀ r := by
    by_cases h : ψ₀ r = 0
    · have hd : deriv ψ₀ r ≠ 0 := fun hd => hdata ⟨h, hd⟩
      refine ⟨deriv ψ₁ r / deriv ψ₀ r, ?_, by field_simp⟩
      rw [h, mul_zero]
      rw [h, zero_mul, sub_zero] at hW
      rcases mul_eq_zero.1 hW with h' | h'
      · exact h'
      · exact absurd h' hd
    · refine ⟨ψ₁ r / ψ₀ r, by field_simp, ?_⟩
      field_simp
      linarith
  have hprop : ∀ x ∈ JJ r₀ r₁, ψ₁ x = c0 * ψ₀ x := by
    have hdl : deriv (fun x => c0 * ψ₀ x) = fun x => c0 * deriv ψ₀ x := deriv_const_mul_field' c0
    have hdl2 : deriv (deriv (fun x => c0 * ψ₀ x)) = fun x => c0 * deriv (deriv ψ₀) x := by
      rw [hdl]; exact deriv_const_mul_field' c0
    refine huJ ψ₁ (fun x => c0 * ψ₀ x) hC₁ (hC₀.const_smul c0 |>.congr (fun x _ => by simp))
      he₁ (fun x hx => ?_) hc01 (by rw [hdl, hc02])
    rw [hdl2, hdl]; simp only
    rw [he₀ x hx]; ring
  have hev0 : ∀ᶠ y in FF r₀ r₁ r₀, ψ₁ y = c0 * ψ₀ y := by
    filter_upwards [JJ_mem_FF r₀ r₁ r₀] with y hy using hprop y hy
  obtain ⟨ℓ₀, hℓ₀, -, -⟩ := id hg₀
  obtain ⟨ℓ₁, hℓ₁, -, -⟩ := id hg₁
  have t0 : Tendsto ψ₁ (FF r₀ r₁ r₀) (𝓝 (c0 * ℓ₀)) :=
    (hℓ₀.const_mul c0).congr' (hev0.mono fun y hy => hy.symm)
  obtain ⟨Ψ, hΨ⟩ := extend_C hends hC₁.continuousOn t0 (by simpa using hℓ₁)
  have hΨe : ∀ y ∈ JJ r₀ r₁, intervalRealRestriction Ψ =ᶠ[𝓝 y] ψ₁ := fun y hy => by
    filter_upwards [JJ_mem_nhds hy] with z hz using hΨ z hz
  have hd1 : ∀ y ∈ JJ r₀ r₁, deriv (intervalRealRestriction Ψ) y = deriv ψ₁ y :=
    fun y hy => (hΨe y hy).deriv_eq
  have hd2 : ∀ y ∈ JJ r₀ r₁, deriv (deriv (intervalRealRestriction Ψ)) y = deriv (deriv ψ₁) y := by
    intro y hy
    have : deriv (intervalRealRestriction Ψ) =ᶠ[𝓝 y] deriv ψ₁ := by
      filter_upwards [JJ_mem_nhds hy] with z hz using hd1 z hz
    exact this.deriv_eq
  have hψ₀ev : ∀ y ∈ JJ r₀ r₁, deriv ψ₁ y = c0 * deriv ψ₀ y := by
    intro y hy
    have : ψ₁ =ᶠ[𝓝 y] fun x => c0 * ψ₀ x := by
      filter_upwards [JJ_mem_nhds hy] with z hz using hprop z hz
    rw [this.deriv_eq, deriv_const_mul_field']
  have hmem : (Ψ, Ψ) ∈ boundaryDiffusionGraph r₀ r₁ a b r q := by
    apply mem_of_local q Ψ Ψ (hC₁.congr hΨ)
    · intro x hx
      rw [hd2 x hx, hd1 x hx, hΨ x hx]; exact he₁ x hx
    · intro i
      fin_cases i
      · refine ⟨c0, ψ₀, hg₀, ?_⟩
        filter_upwards [JJ_mem_FF r₀ r₁ r₀] with y hy
        refine ⟨by rw [hΨ y hy, hprop y hy], ?_⟩
        rw [hd1 y hy, hψ₀ev y hy]; ring
      · refine ⟨1, ψ₁, hg₁, ?_⟩
        filter_upwards [JJ_mem_FF r₀ r₁ r₁] with y hy
        refine ⟨by rw [hΨ y hy, one_mul], ?_⟩
        rw [hd1 y hy, one_mul]
  have hmem' : (-Ψ, -Ψ) ∈ boundaryDiffusionGraph r₀ r₁ a b r q := by
    have := (boundaryDiffusionGraph_linear r₀ r₁ a b r q).2.2.1 (-1) (Ψ, Ψ) hmem
    simpa using this
  have hne : Nonempty (Icc r₀ r₁) := ⟨⟨r₀, le_rfl, hends.le⟩⟩
  have hle : ∀ (Φ : C(Icc r₀ r₁, ℝ)), (Φ, Φ) ∈ boundaryDiffusionGraph r₀ r₁ a b r q →
      ∀ x, Φ x ≤ 0 := by
    intro Φ hΦ x
    obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty Φ.continuous.continuousOn
    by_contra hx
    push Not at hx
    have hge : 0 ≤ Φ xm := le_trans hx.le (hxm (mem_univ x))
    have := boundaryDiffusionGraph_positive_maximum r₀ r₁ hends a b r hr ha hb hpos q hq
      (Φ, Φ) hΦ xm (fun y => hxm (mem_univ y)) hge
    have : Φ x ≤ Φ xm := hxm (mem_univ x)
    simp only at *
    linarith
  obtain ⟨x₁, hx₁, hne₁⟩ := hnz₁
  have h1 := hle Ψ hmem ⟨x₁, mem_Icc_of_JJ hx₁⟩
  have h2 := hle (-Ψ) hmem' ⟨x₁, mem_Icc_of_JJ hx₁⟩
  have h3 : Ψ ⟨x₁, mem_Icc_of_JJ hx₁⟩ = ψ₁ x₁ := by
    rw [← R_apply_of_mem Ψ (mem_Icc_of_JJ hx₁)]; exact hΨ x₁ hx₁
  simp only [ContinuousMap.neg_apply] at h2
  apply hne₁
  rw [← h3]; linarith

/-- the scaled Wronskian is constant -/
lemma wronskian_const (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    {ψ₀ ψ₁ : ℝ → ℝ}
    (hC₀ : ContDiffOn ℝ 2 ψ₀ (JJ r₀ r₁))
    (he₀ : ∀ x ∈ JJ r₀ r₁, ψ₀ x = a x / 2 * deriv (deriv ψ₀) x + b x * deriv ψ₀ x)
    (hC₁ : ContDiffOn ℝ 2 ψ₁ (JJ r₀ r₁))
    (he₁ : ∀ x ∈ JJ r₀ r₁, ψ₁ x = a x / 2 * deriv (deriv ψ₁) x + b x * deriv ψ₁ x) :
    ∀ x ∈ JJ r₀ r₁,
      ψ₁ x * (Real.exp (boundaryDriftPrimitive a b r x) * deriv ψ₀ x) -
        ψ₀ x * (Real.exp (boundaryDriftPrimitive a b r x) * deriv ψ₁ x) =
      ψ₁ r * (Real.exp (boundaryDriftPrimitive a b r r) * deriv ψ₀ r) -
        ψ₀ r * (Real.exp (boundaryDriftPrimitive a b r r) * deriv ψ₁ r) := by
  set Wf : ℝ → ℝ := fun x => ψ₁ x * (Real.exp (boundaryDriftPrimitive a b r x) * deriv ψ₀ x) -
        ψ₀ x * (Real.exp (boundaryDriftPrimitive a b r x) * deriv ψ₁ x) with hWf
  have hJo : (JJ r₀ r₁).OrdConnected := ⟨fun x hx y hy => Icc_subset_JJ hx hy⟩
  have hd : ∀ x ∈ JJ r₀ r₁, HasDerivAt Wf 0 x := by
    intro x hx
    have h0 := hasDerivAt_scaleDeriv hr ha hb hpos hC₀ he₀ hx
    have h1 := hasDerivAt_scaleDeriv hr ha hb hpos hC₁ he₁ hx
    have g0 := hasDerivAt_f_of_contDiff hC₀ hx
    have g1 := hasDerivAt_f_of_contDiff hC₁ hx
    rw [deriv_eq_pden_mul (a := a) (b := b) (r := r) (f := ψ₀) x] at g0
    rw [deriv_eq_pden_mul (a := a) (b := b) (r := r) (f := ψ₁) x] at g1
    refine ((g1.mul h0).sub (g0.mul h1)).congr_deriv ?_
    ring
  have hm := monotoneOn_of_hasDeriv hJo hd (fun _ _ => le_rfl)
  have ha' := monotoneOn_of_hasDeriv hJo (φ := fun x => -Wf x) (φ' := fun _ => 0)
    (fun x hx => by have := (hd x hx).neg; rw [neg_zero] at this; exact this) (fun _ _ => le_rfl)
  intro x hx
  show Wf x = Wf r
  rcases le_total x r with h | h
  · have e1 := hm hx hr h
    have e2 := ha' hx hr h
    simp only at e2
    linarith
  · have e1 := hm hr hx h
    have e2 := ha' hr hx h
    simp only at e2
    linarith

/-- solving the resolvent equation for a right-hand side that is flat near both ends -/
lemma range_of_flat (hends : r₀ < r₁) (hr : r ∈ JJ r₀ r₁)
    (ha : ContinuousOn a (JJ r₀ r₁)) (hb : ContinuousOn b (JJ r₀ r₁))
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (q : Fin 2 → ℝ)
    {ψ₀ ψ₁ : ℝ → ℝ}
    (hC₀ : ContDiffOn ℝ 2 ψ₀ (JJ r₀ r₁))
    (he₀ : ∀ x ∈ JJ r₀ r₁, ψ₀ x = a x / 2 * deriv (deriv ψ₀) x + b x * deriv ψ₀ x)
    (hg₀ : Good r₀ r₁ a b r q 0 ψ₀)
    (hC₁ : ContDiffOn ℝ 2 ψ₁ (JJ r₀ r₁))
    (he₁ : ∀ x ∈ JJ r₀ r₁, ψ₁ x = a x / 2 * deriv (deriv ψ₁) x + b x * deriv ψ₁ x)
    (hg₁ : Good r₀ r₁ a b r q 1 ψ₁)
    (hW : ψ₁ r * (Real.exp (boundaryDriftPrimitive a b r r) * deriv ψ₀ r) -
        ψ₀ r * (Real.exp (boundaryDriftPrimitive a b r r) * deriv ψ₁ r) ≠ 0)
    (h' : C(Icc r₀ r₁, ℝ)) (φh : ℝ → ℝ) (c d : ℝ)
    (hc : r₀ < (c : EReal)) (hcd : c ≤ d) (hd : (d : EReal) < r₁) (hφh : ContDiff ℝ 2 φh)
    (h1 : ∀ y, y ≤ c → φh y = φh c) (h2 : ∀ y, d ≤ y → φh y = φh d)
    (hreal : ∀ (y : ℝ) (hy : (y : EReal) ∈ Icc r₀ r₁), h' ⟨y, hy⟩ = φh y) :
    ∃ f g : C(Icc r₀ r₁, ℝ), (f, g) ∈ boundaryDiffusionGraph r₀ r₁ a b r q ∧ f - g = h' := by
  have hJo := isOpen_JJ r₀ r₁
  have hm := continuousOn_mden hr ha hb hpos
  obtain ⟨c', hc'⟩ := exists_SL hc
  obtain ⟨d', hd'⟩ := exists_SR hd
  have hcJ : c ∈ JJ r₀ r₁ := ⟨hc, lt_of_le_of_lt (EReal.coe_le_coe_iff.2 hcd) hd⟩
  have hdJ : d ∈ JJ r₀ r₁ := ⟨lt_of_lt_of_le hc (EReal.coe_le_coe_iff.2 hcd), hd⟩
  have hc'J : c' ∈ JJ r₀ r₁ := SL_subset hcJ hc'
  have hd'J : d' ∈ JJ r₀ r₁ := SR_subset hdJ hd'
  have hcd' : c' < d' := lt_of_lt_of_le hc'.2 (le_trans hcd hd'.1.le)
  set hL := φh c with hhL
  set hR := φh d with hhR
  set θ : ℝ → ℝ := fun y => Real.smoothTransition ((y - c') / (d' - c')) with hθ
  have hθC : ContDiff ℝ 2 θ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hθ0 : ∀ y, y ≤ c' → θ y = 0 := fun y hy =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hθ1 : ∀ y, d' ≤ y → θ y = 1 := fun y hy =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  set Fc : ℝ → ℝ := fun y => hL + (hR - hL) * θ y with hFc
  have hFcC : ContDiff ℝ 2 Fc := contDiff_const.add (contDiff_const.mul hθC)
  have hFcL : ∀ y, y ≤ c' → Fc y = Fc c' := fun y hy => by simp [hFc, hθ0 y hy, hθ0 c' le_rfl]
  have hFcR : ∀ y, d' ≤ y → Fc y = Fc d' := fun y hy => by simp [hFc, hθ1 y hy, hθ1 d' le_rfl]
  have hFcc' : Fc c' = hL := by simp [hFc, hθ0 c' le_rfl]
  have hFcd' : Fc d' = hR := by simp [hFc, hθ1 d' le_rfl]
  have hFc1 : ContDiff ℝ 1 (deriv Fc) := hFcC.iterate_deriv' 1 1
  set GFc : ℝ → ℝ := fun y => a y / 2 * deriv (deriv Fc) y + b y * deriv Fc y with hGFc
  set Ht : ℝ → ℝ := fun y => φh y - Fc y + GFc y with hHt
  have hHtc : ContinuousOn Ht (JJ r₀ r₁) :=
    (hφh.continuous.continuousOn.sub hFcC.continuous.continuousOn).add
      (((ha.div_const 2).mul (hFc1.continuous_deriv le_rfl).continuousOn).add
        (hb.mul hFc1.continuous.continuousOn))
  have hHtL : ∀ y, y ≤ c' → Ht y = 0 := by
    intro y hy
    obtain ⟨e1, e2⟩ := flat_left_deriv hFcC hFcL hy
    have : φh y = hL := by rw [hhL]; exact h1 y (le_trans hy hc'.2.le)
    simp only [hHt, hGFc, e1, e2, this, hFcL y hy, hFcc']; ring
  have hHtR : ∀ y, d' ≤ y → Ht y = 0 := by
    intro y hy
    obtain ⟨e1, e2⟩ := flat_right_deriv hFcC hFcR hy
    have : φh y = hR := by rw [hhR]; exact h2 y (le_trans hd'.1.le hy)
    simp only [hHt, hGFc, e1, e2, this, hFcR y hy, hFcd']; ring
  -- Wronskian
  set W := ψ₁ r * (Real.exp (boundaryDriftPrimitive a b r r) * deriv ψ₀ r) -
        ψ₀ r * (Real.exp (boundaryDriftPrimitive a b r r) * deriv ψ₁ r) with hWdef
  have hWc := wronskian_const hr ha hb hpos hC₀ he₀ hC₁ he₁
  -- the Green potentials
  have hψ₀c : ContinuousOn ψ₀ (JJ r₀ r₁) := hC₀.continuousOn
  have hψ₁c : ContinuousOn ψ₁ (JJ r₀ r₁) := hC₁.continuousOn
  set k₀ : ℝ → ℝ := fun z => ψ₀ z * Ht z * mden a b r z with hk₀
  set k₁ : ℝ → ℝ := fun z => ψ₁ z * Ht z * mden a b r z with hk₁
  have hk₀c : ContinuousOn k₀ (JJ r₀ r₁) := (hψ₀c.mul hHtc).mul hm
  have hk₁c : ContinuousOn k₁ (JJ r₀ r₁) := (hψ₁c.mul hHtc).mul hm
  set Uf : ℝ → ℝ := fun x => ∫ z in x..d', k₁ z with hUf
  set Vf : ℝ → ℝ := fun x => ∫ z in c'..x, k₀ z with hVf
  have hUd : ∀ x ∈ JJ r₀ r₁, HasDerivAt Uf (-k₁ x) x := by
    intro x hx
    have heq : Uf = fun x => -(∫ z in d'..x, k₁ z) := by
      funext y; simp only [hUf]; rw [intervalIntegral.integral_symm]
    rw [heq]
    exact (hasDerivAt_primitive hk₁c hd'J hx).neg
  have hVd : ∀ x ∈ JJ r₀ r₁, HasDerivAt Vf (k₀ x) x :=
    fun x hx => hasDerivAt_primitive hk₀c hc'J hx
  have hψ₀d1 : ∀ x ∈ JJ r₀ r₁, HasDerivAt ψ₀ (deriv ψ₀ x) x :=
    fun x hx => hasDerivAt_f_of_contDiff hC₀ hx
  have hψ₁d1 : ∀ x ∈ JJ r₀ r₁, HasDerivAt ψ₁ (deriv ψ₁ x) x :=
    fun x hx => hasDerivAt_f_of_contDiff hC₁ hx
  have hψ₀' : ContDiffOn ℝ 1 (deriv ψ₀) (JJ r₀ r₁) := hC₀.deriv_of_isOpen hJo (by norm_num)
  have hψ₁' : ContDiffOn ℝ 1 (deriv ψ₁) (JJ r₀ r₁) := hC₁.deriv_of_isOpen hJo (by norm_num)
  have hψ₀d2 : ∀ x ∈ JJ r₀ r₁, HasDerivAt (deriv ψ₀) (deriv (deriv ψ₀) x) x := fun x hx =>
    ((hψ₀'.differentiableOn (by norm_num)).differentiableAt (JJ_mem_nhds hx)).hasDerivAt
  have hψ₁d2 : ∀ x ∈ JJ r₀ r₁, HasDerivAt (deriv ψ₁) (deriv (deriv ψ₁) x) x := fun x hx =>
    ((hψ₁'.differentiableOn (by norm_num)).differentiableAt (JJ_mem_nhds hx)).hasDerivAt
  set F : ℝ → ℝ := fun x => Fc x + (ψ₀ x * Uf x + ψ₁ x * Vf x) / W with hF
  set v : ℝ → ℝ := fun x => deriv Fc x + (deriv ψ₀ x * Uf x + deriv ψ₁ x * Vf x) / W with hv
  set w : ℝ → ℝ := fun x => deriv (deriv Fc) x +
    ((deriv (deriv ψ₀) x * Uf x + deriv (deriv ψ₁) x * Vf x) / W +
      (deriv ψ₀ x * (-k₁ x) + deriv ψ₁ x * k₀ x) / W) with hw
  have hFd : ∀ x ∈ JJ r₀ r₁, HasDerivAt F (v x) x := by
    intro x hx
    have := ((hFcC.differentiable (by norm_num)) x).hasDerivAt.add
      ((((hψ₀d1 x hx).mul (hUd x hx)).add ((hψ₁d1 x hx).mul (hVd x hx))).div_const W)
    refine this.congr_deriv ?_
    simp only [hv, hk₀, hk₁]
    field_simp
    ring
  have hvd : ∀ x ∈ JJ r₀ r₁, HasDerivAt v (w x) x := by
    intro x hx
    have := ((hFc1.differentiable (by norm_num)) x).hasDerivAt.add
      ((((hψ₀d2 x hx).mul (hUd x hx)).add ((hψ₁d2 x hx).mul (hVd x hx))).div_const W)
    refine this.congr_deriv ?_
    simp only [hw]
    field_simp
    ring
  have hUc : ContinuousOn Uf (JJ r₀ r₁) := fun x hx => (hUd x hx).continuousAt.continuousWithinAt
  have hVc : ContinuousOn Vf (JJ r₀ r₁) := fun x hx => (hVd x hx).continuousAt.continuousWithinAt
  have hwc : ContinuousOn w (JJ r₀ r₁) := by
    refine ((hFc1.continuous_deriv le_rfl).continuousOn).add (ContinuousOn.add ?_ ?_)
    · exact (((ContDiffOn.continuousOn (hψ₀'.deriv_of_isOpen (m := 0) hJo (by norm_num))).mul hUc).add
        ((ContDiffOn.continuousOn (hψ₁'.deriv_of_isOpen (m := 0) hJo (by norm_num))).mul hVc)).div_const W
    · exact ((hψ₀'.continuousOn.mul hk₁c.neg).add (hψ₁'.continuousOn.mul hk₀c)).div_const W
  obtain ⟨hFC, hFd1, hFd2⟩ := contDiffOn_two_of_hasDeriv hJo hFd hvd hwc
  -- Green identity
  have hgreen : ∀ x ∈ JJ r₀ r₁, a x / 2 * w x + b x * v x = F x - φh x := by
    intro x hx
    have hax : a x ≠ 0 := (hpos x hx.1 hx.2).ne'
    have hE : a x / 2 * mden a b r x = Real.exp (boundaryDriftPrimitive a b r x) := by
      unfold mden; field_simp
    have hkey : a x / 2 * mden a b r x * (ψ₀ x * deriv ψ₁ x - ψ₁ x * deriv ψ₀ x) = -W := by
      rw [hE]; have := hWc x hx; linear_combination -this
    have e1 : a x / 2 * w x + b x * v x =
        GFc x + ((a x / 2 * deriv (deriv ψ₀) x + b x * deriv ψ₀ x) * Uf x +
          (a x / 2 * deriv (deriv ψ₁) x + b x * deriv ψ₁ x) * Vf x +
          (a x / 2 * mden a b r x * (ψ₀ x * deriv ψ₁ x - ψ₁ x * deriv ψ₀ x)) * Ht x) / W := by
      simp only [hw, hv, hGFc, hk₀, hk₁]; ring
    rw [e1, ← he₀ x hx, ← he₁ x hx, hkey]
    simp only [hF, hHt]
    field_simp
    ring
  -- behaviour near the right endpoint
  have hk₁zero : ∀ z, d' ≤ z → k₁ z = 0 := fun z hz => by simp [hk₁, hHtR z hz]
  have hk₀zeroR : ∀ z, d' ≤ z → k₀ z = 0 := fun z hz => by simp [hk₀, hHtR z hz]
  have hk₀zero : ∀ z, z ≤ c' → k₀ z = 0 := fun z hz => by simp [hk₀, hHtL z hz]
  have hk₁zeroL : ∀ z, z ≤ c' → k₁ z = 0 := fun z hz => by simp [hk₁, hHtL z hz]
  set κ₁ := Vf d' / W with hκ₁
  set κ₀ := Uf c' / W with hκ₀
  have hFR : ∀ y ∈ SR r₁ d', F y = hR + κ₁ * ψ₁ y := by
    intro y hy
    have hyJ := SR_subset hd'J hy
    have hU0 : Uf y = 0 := by
      simp only [hUf]
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun z hz => by
        rw [uIcc_of_ge hy.1.le] at hz; exact hk₁zero z hz.1)]
      simp
    have hV0 : Vf y = Vf d' := by
      simp only [hVf]
      rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_JJ hk₀c hc'J hd'J)
        (intervalIntegrable_JJ hk₀c hd'J hyJ)]
      rw [intervalIntegral.integral_congr (a := d') (b := y) (g := fun _ => (0 : ℝ)) (fun z hz => by
        rw [uIcc_of_le hy.1.le] at hz; exact hk₀zeroR z hz.1)]
      simp
    have hFcy : Fc y = hR := by rw [hFcR y hy.1.le, hFcd']
    simp only [hF, hU0, hV0, hFcy, hκ₁]
    ring
  have hFL : ∀ y ∈ SL r₀ c', F y = hL + κ₀ * ψ₀ y := by
    intro y hy
    have hyJ := SL_subset hc'J hy
    have hV0 : Vf y = 0 := by
      simp only [hVf]
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun z hz => by
        rw [uIcc_of_ge hy.2.le] at hz; exact hk₀zero z hz.2)]
      simp
    have hU0 : Uf y = Uf c' := by
      simp only [hUf]
      rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_JJ hk₁c hyJ hc'J)
        (intervalIntegrable_JJ hk₁c hc'J hd'J)]
      rw [intervalIntegral.integral_congr (a := y) (b := c') (g := fun _ => (0 : ℝ)) (fun z hz => by
        rw [uIcc_of_le hy.2.le] at hz; exact hk₁zeroL z hz.2)]
      simp
    have hFcy : Fc y = hL := by rw [hFcL y hy.2.le, hFcc']
    simp only [hF, hU0, hV0, hFcy, hκ₀]
    ring
  have hSRo : IsOpen (SR r₁ d') :=
    isOpen_Ioi.inter ((isOpen_Iio (a := r₁)).preimage continuous_coe_real_ereal)
  have hSLo : IsOpen (SL r₀ c') :=
    ((isOpen_Ioi (a := r₀)).preimage continuous_coe_real_ereal).inter isOpen_Iio
  have hdFR : ∀ y ∈ SR r₁ d', deriv F y = κ₁ * deriv ψ₁ y := by
    intro y hy
    have : F =ᶠ[𝓝 y] fun z => hR + κ₁ * ψ₁ z := by
      filter_upwards [hSRo.mem_nhds hy] with z hz using hFR z hz
    rw [this.deriv_eq, deriv_const_add, deriv_const_mul_field']
  have hdFL : ∀ y ∈ SL r₀ c', deriv F y = κ₀ * deriv ψ₀ y := by
    intro y hy
    have : F =ᶠ[𝓝 y] fun z => hL + κ₀ * ψ₀ z := by
      filter_upwards [hSLo.mem_nhds hy] with z hz using hFL z hz
    rw [this.deriv_eq, deriv_const_add, deriv_const_mul_field']
  -- limits and extension
  obtain ⟨ℓ₀, hℓ₀, -, -⟩ := id hg₀
  obtain ⟨ℓ₁, hℓ₁, -, -⟩ := id hg₁
  rw [if_pos rfl] at hℓ₀
  rw [if_neg (by decide)] at hℓ₁
  have t1 : Tendsto F (FF r₀ r₁ r₁) (𝓝 (hR + κ₁ * ℓ₁)) := by
    refine (tendsto_const_nhds.add (hℓ₁.const_mul κ₁)).congr' ?_
    filter_upwards [eventually_SR (r₀ := r₀) hd'.2] with y hy using (hFR y hy).symm
  have t0 : Tendsto F (FF r₀ r₁ r₀) (𝓝 (hL + κ₀ * ℓ₀)) := by
    refine (tendsto_const_nhds.add (hℓ₀.const_mul κ₀)).congr' ?_
    filter_upwards [eventually_SL (r₁ := r₁) hc'.1] with y hy using (hFL y hy).symm
  obtain ⟨f, hf⟩ := extend_C hends hFC.continuousOn t0 t1
  refine ⟨f, f - h', ?_, sub_sub_cancel f h'⟩
  have hRh : ∀ y ∈ JJ r₀ r₁, intervalRealRestriction h' y = φh y := fun y hy => by
    rw [R_apply_of_mem h' (mem_Icc_of_JJ hy)]; exact hreal y _
  have hRg : ∀ y ∈ JJ r₀ r₁, intervalRealRestriction (f - h') y = F y - φh y := fun y hy => by
    rw [R_sub]; simp only [Pi.sub_apply]; rw [hf y hy, hRh y hy]
  have hRf1 : ∀ y ∈ JJ r₀ r₁, deriv (intervalRealRestriction f) y = deriv F y := fun y hy => by
    have : intervalRealRestriction f =ᶠ[𝓝 y] F := by
      filter_upwards [JJ_mem_nhds hy] with z hz using hf z hz
    exact this.deriv_eq
  have hRf2 : ∀ y ∈ JJ r₀ r₁, deriv (deriv (intervalRealRestriction f)) y = deriv (deriv F) y := by
    intro y hy
    have : deriv (intervalRealRestriction f) =ᶠ[𝓝 y] deriv F := by
      filter_upwards [JJ_mem_nhds hy] with z hz using hRf1 z hz
    exact this.deriv_eq
  apply mem_of_local q f (f - h') (hFC.congr hf)
  · intro x hx
    rw [hRg x hx, hRf2 x hx, hRf1 x hx, hFd2 x hx, hFd1 x hx]
    exact (hgreen x hx).symm
  · intro i
    fin_cases i
    · refine ⟨κ₀, ψ₀, hg₀, ?_⟩
      filter_upwards [eventually_SL (r₁ := r₁) hc'.1] with y hy
      have hyJ := SL_subset hc'J hy
      have hφy : φh y = hL := h1 y (le_trans hy.2.le hc'.2.le)
      refine ⟨by rw [hRg y hyJ, hFL y hy, hφy]; ring, ?_⟩
      rw [hRf1 y hyJ, hdFL y hy]; ring
    · refine ⟨κ₁, ψ₁, hg₁, ?_⟩
      filter_upwards [eventually_SR (r₀ := r₀) hd'.2] with y hy
      have hyJ := SR_subset hd'J hy
      have hφy : φh y = hR := h2 y (le_trans hd'.1.le hy.1.le)
      refine ⟨by rw [hRg y hyJ, hFR y hy, hφy]; ring, ?_⟩
      rw [hRf1 y hyJ, hdFR y hy]; ring

end EKRange

open EthierKurtz EKAux EKRange in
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
    Dense ((fun fg : C(Set.Icc r₀ r₁, ℝ) × C(Set.Icc r₀ r₁, ℝ) => fg.1 - fg.2) ''
      boundaryDiffusionGraph r₀ r₁ a b r q) := by
  have hrJ : r ∈ JJ r₀ r₁ := hr
  have ha' : ContinuousOn a (JJ r₀ r₁) := ha
  have hb' : ContinuousOn b (JJ r₀ r₁) := hb
  have hq1 : (diffusionBoundaryTests a b r r₁).1 < ∞ → (diffusionBoundaryTests a b r r₁).2 < ∞ →
      q 1 ∈ Icc (0 : ℝ) 1 := by
    have := hq 1; simpa using this
  have hq0 : (diffusionBoundaryTests a b r r₀).1 < ∞ → (diffusionBoundaryTests a b r r₀).2 < ∞ →
      q 0 ∈ Icc (0 : ℝ) 1 := by
    have := hq 0; simpa using this
  obtain ⟨ψ₁, hC₁, he₁', ⟨x₁, hx₁0, hx₁1, hx₁⟩, ℓ₁, hℓ₁, hex₁, hreg₁⟩ :=
    boundaryDiffusion_right_solution r₀ r₁ hends a b r hr ha hb hpos (q 1) hq1
  obtain ⟨ψ₀, hC₀, he₀', ⟨x₀, hx₀0, hx₀1, hx₀⟩, ℓ₀, hℓ₀, hex₀, hreg₀⟩ :=
    boundaryDiffusion_left_solution r₀ r₁ hends a b r hr ha hb hpos (q 0) hq0
  have he₁ : ∀ x ∈ JJ r₀ r₁, ψ₁ x = a x / 2 * deriv (deriv ψ₁) x + b x * deriv ψ₁ x :=
    fun x hx => he₁' x hx.1 hx.2
  have he₀ : ∀ x ∈ JJ r₀ r₁, ψ₀ x = a x / 2 * deriv (deriv ψ₀) x + b x * deriv ψ₀ x :=
    fun x hx => he₀' x hx.1 hx.2
  have hg₁ : Good r₀ r₁ a b r q 1 ψ₁ := by
    unfold Good
    rw [if_neg (by decide)]
    refine ⟨ℓ₁, hℓ₁, hex₁, fun hu hv => ?_⟩
    obtain ⟨L, hL, hrel⟩ := hreg₁ hu hv
    exact ⟨L, hL, by rw [if_neg (by decide)]; exact hrel⟩
  have hg₀ : Good r₀ r₁ a b r q 0 ψ₀ := by
    unfold Good
    rw [if_pos rfl]
    refine ⟨ℓ₀, hℓ₀, hex₀, fun hu hv => ?_⟩
    obtain ⟨L, hL, hrel⟩ := hreg₀ hu hv
    exact ⟨L, hL, by rw [if_pos rfl]; exact hrel⟩
  have hW0 := wronskian_ne hends hr ha hb hpos q hq hC₀ he₀ ⟨x₀, ⟨hx₀0, hx₀1⟩, hx₀⟩ hg₀
    hC₁ he₁ ⟨x₁, ⟨hx₁0, hx₁1⟩, hx₁⟩ hg₁
  have hW : ψ₁ r * (Real.exp (boundaryDriftPrimitive a b r r) * deriv ψ₀ r) -
      ψ₀ r * (Real.exp (boundaryDriftPrimitive a b r r) * deriv ψ₁ r) ≠ 0 := by
    have : ψ₁ r * (Real.exp (boundaryDriftPrimitive a b r r) * deriv ψ₀ r) -
        ψ₀ r * (Real.exp (boundaryDriftPrimitive a b r r) * deriv ψ₁ r) =
        Real.exp (boundaryDriftPrimitive a b r r) * (ψ₁ r * deriv ψ₀ r - ψ₀ r * deriv ψ₁ r) := by
      ring
    rw [this]
    exact mul_ne_zero (Real.exp_pos _).ne' hW0
  rw [Metric.dense_iff]
  intro h ε hε
  obtain ⟨h', φh, c, d, hc, hcd, hd, hφh, h1, h2, -, -, hreal, hnorm⟩ :=
    flat_ends_dense r₀ r₁ hends h ε hε
  obtain ⟨f, g, hmem, hfg⟩ := range_of_flat hends hrJ ha' hb' hpos q hC₀ he₀ hg₀ hC₁ he₁ hg₁ hW
    h' φh c d hc hcd hd hφh h1 h2 hreal
  refine ⟨h', ?_, ⟨(f, g), hmem, hfg⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact hnorm
