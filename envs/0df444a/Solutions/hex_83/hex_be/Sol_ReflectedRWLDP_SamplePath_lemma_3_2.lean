-- Prove2me | solution 1 for ReflectedRWLDP.SamplePath.lemma_3_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:03:35.328497+00:00
-- url     : https://prove2.me/submissions/9d1a07e0-3f58-4eff-94d2-bd20013bf9cf
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_8f.hex_cc.Def_MFGLimit_LDP_LDP
import Definitions.hex_21.hex_1a.Def_ReflectedRWLDP_SamplePath_PathSpace
import Definitions.hex_d1.hex_c6.Def_ReflectedRWLDP_SamplePath_LDP
import Definitions.hex_90.hex_0c.Def_ReflectedRWLDP_SamplePath_Model
import Definitions.hex_fd.hex_1c.Def_ReflectedRWLDP_SamplePath_RateFunction
import Theorems.hex_bc.hex_57.Thm_ReflectedRWLDP_SamplePath_cycle_blocks_indep
import Theorems.hex_21.hex_e5.Thm_ReflectedRWLDP_SamplePath_cycle_means
import Theorems.hex_80.hex_96.Thm_ReflectedRWLDP_SamplePath_renewal_count_concentration
import Theorems.hex_b6.hex_bb.Thm_ReflectedRWLDP_SamplePath_cycle_sum_upper
import Theorems.hex_f4.hex_f7.Thm_ReflectedRWLDP_SamplePath_cycle_sum_lower
import Theorems.hex_00.hex_ad.Thm_ReflectedRWLDP_SamplePath_Bstar_finite

open MeasureTheory Filter Topology Set
open scoped ENNReal


section Sec_Lemma31

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### `speedLog` asymptotics -/

lemma speedLog_eq_real {s : ℝ} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ⊤) :
    speedLog s q = ((Real.log q.toReal / s : ℝ) : EReal) := by
  unfold speedLog
  rw [ENNReal.log_pos_real hq0 hqt, ← EReal.coe_mul]
  congr 1
  ring

lemma speedLog_zero {s : ℝ} (hs : 0 < s) : speedLog s 0 = ⊥ := by
  unfold speedLog
  rw [ENNReal.log_zero]
  exact EReal.coe_mul_bot_of_pos (inv_pos.mpr hs)

lemma speedLog_mono {s : ℝ} (hs : 0 < s) {q q' : ℝ≥0∞} (h : q ≤ q') :
    speedLog s q ≤ speedLog s q' := by
  unfold speedLog
  exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log h)
    (by exact_mod_cast (inv_pos.mpr hs).le)

lemma real_of_tendsto_speedLog {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, 0 < s n) {a : ℕ → ℝ≥0∞}
    (hat : ∀ n, a n ≠ ⊤) {A : ℝ}
    (ha : Tendsto (fun n => speedLog (s n) (a n)) atTop (𝓝 (A : EReal))) :
    (∀ᶠ n in atTop, a n ≠ 0) ∧
      Tendsto (fun n => Real.log (a n).toReal / s n) atTop (𝓝 A) := by
  have hne : ∀ᶠ n in atTop, speedLog (s n) (a n) ≠ ⊥ :=
    ha.eventually (eventually_ne_nhds (EReal.coe_ne_bot A))
  have h0 : ∀ᶠ n in atTop, a n ≠ 0 := by
    filter_upwards [hne, hs] with n h1 h2 h3
    rw [h3, speedLog_zero h2] at h1
    exact h1 rfl
  refine ⟨h0, ?_⟩
  apply EReal.tendsto_coe.mp
  refine ha.congr' ?_
  filter_upwards [h0] with n hn
  exact speedLog_eq_real hn (hat n)

/-- If `s_n⁻¹ log a_n → A` and `s_n⁻¹ log b_n → B` with `B < A`, then any `d_n` with
`a_n ≤ d_n + b_n` satisfies `liminf s_n⁻¹ log d_n ≥ A`. -/
theorem le_liminf_speedLog_of_diff {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {a b d : ℕ → ℝ≥0∞} (hat : ∀ n, a n ≠ ⊤) (hbt : ∀ n, b n ≠ ⊤) {A B : ℝ} (hBA : B < A)
    (ha : Tendsto (fun n => speedLog (s n) (a n)) atTop (𝓝 (A : EReal)))
    (hb : Tendsto (fun n => speedLog (s n) (b n)) atTop (𝓝 (B : EReal)))
    (hd : ∀ᶠ n in atTop, a n ≤ d n + b n) :
    (A : EReal) ≤ liminf (fun n => speedLog (s n) (d n)) atTop := by
  have hs0 : ∀ᶠ n in atTop, 0 < s n := hs.eventually_gt_atTop 0
  obtain ⟨ha0, har⟩ := real_of_tendsto_speedLog hs0 hat ha
  obtain ⟨hb0, hbr⟩ := real_of_tendsto_speedLog hs0 hbt hb
  have h1 : ∀ᶠ n in atTop,
      Real.log (b n).toReal / s n - Real.log (a n).toReal / s n < (B - A) / 2 :=
    (hbr.sub har).eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ n in atTop, s n * ((B - A) / 2) < -Real.log 2 :=
    (hs.atTop_mul_const_of_neg (by linarith : (B - A) / 2 < 0)).eventually
      (eventually_lt_atBot _)
  -- eventually `2 b_n ≤ a_n`, hence `a_n / 2 ≤ d_n`
  have key : ∀ᶠ n in atTop, ENNReal.ofReal ((a n).toReal / 2) ≤ d n := by
    filter_upwards [h1, h2, hs0, ha0, hb0, hd] with n e1 e2 e3 e4 e5 e6
    have hapos : 0 < (a n).toReal := ENNReal.toReal_pos e4 (hat n)
    have hbpos : 0 < (b n).toReal := ENNReal.toReal_pos e5 (hbt n)
    have hlog : Real.log (b n).toReal - Real.log (a n).toReal < -Real.log 2 := by
      have : (Real.log (b n).toReal - Real.log (a n).toReal) =
          s n * (Real.log (b n).toReal / s n - Real.log (a n).toReal / s n) := by
        field_simp
      rw [this]
      calc s n * (Real.log (b n).toReal / s n - Real.log (a n).toReal / s n)
          ≤ s n * ((B - A) / 2) := mul_le_mul_of_nonneg_left e1.le e3.le
        _ < -Real.log 2 := e2
    have h2b : 2 * (b n).toReal < (a n).toReal := by
      have : Real.log (2 * (b n).toReal) < Real.log (a n).toReal := by
        rw [Real.log_mul (by norm_num) hbpos.ne']; linarith
      exact (Real.log_lt_log_iff (by positivity) hapos).mp this
    rcases eq_or_ne (d n) ⊤ with hdt | hdt
    · rw [hdt]; exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal hdt]
    have : (a n).toReal ≤ (d n).toReal + (b n).toReal := by
      rw [← ENNReal.toReal_add hdt (hbt n)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdt, hbt n⟩) e6
    linarith
  have hlim : Tendsto (fun n => ((Real.log (a n).toReal / s n - Real.log 2 / s n : ℝ) : EReal))
      atTop (𝓝 (A : EReal)) := by
    apply EReal.tendsto_coe.mpr
    simpa using har.sub (tendsto_const_nhds.div_atTop hs)
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [key, hs0, ha0] with n e1 e2 e3
  have hapos : 0 < (a n).toReal := ENNReal.toReal_pos e3 (hat n)
  calc ((Real.log (a n).toReal / s n - Real.log 2 / s n : ℝ) : EReal)
      = speedLog (s n) (ENNReal.ofReal ((a n).toReal / 2)) := by
        rw [speedLog_eq_real (by simp; positivity) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity), Real.log_div hapos.ne' (by norm_num)]
        congr 1; ring
    _ ≤ speedLog (s n) (d n) := speedLog_mono e2 e1


/-! ### The map `Υ(x) = x 𝟙_{{1}}` -/

/-- `Υ(x) = x 𝟙_{{1}}` as an element of `𝔻[0,1]`. -/
noncomputable def Ups (x : ℝ) : DPath 1 := stepPath 1 (fun k => if k = 1 then x else 0)

lemma clamp01_eq_one_iff {t : ℝ} : clamp01 t = 1 ↔ 1 ≤ t := by
  unfold clamp01
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : max 0 (min t 1) < 1 := max_lt (by norm_num) (min_lt_iff.mpr (Or.inl hc))
    linarith
  · intro h; rw [min_eq_right h]; norm_num

lemma clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma floor_mul_clamp_eq_iff {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ⌊(n : ℝ) * clamp01 t⌋₊ = n ↔ 1 ≤ t := by
  rw [← clamp01_eq_one_iff]
  have hc := clamp01_mem t
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h
    by_contra hc1
    have hlt : clamp01 t < 1 := lt_of_le_of_ne hc.2 hc1
    have : (n : ℝ) * clamp01 t < n := by nlinarith
    have := (Nat.floor_lt (mul_nonneg hnpos.le hc.1)).mpr this
    omega
  · intro h; rw [h, mul_one, Nat.floor_natCast]

lemma Ups_apply (x t : ℝ) : (Ups x : ℝ → ℝ) t = if 1 ≤ t then x else 0 := by
  show (fun k => if k = 1 then x else 0) ⌊((1:ℕ) : ℝ) * clamp01 t⌋₊ = _
  simp only
  by_cases h : 1 ≤ t
  · rw [if_pos ((floor_mul_clamp_eq_iff le_rfl t).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((floor_mul_clamp_eq_iff le_rfl t).mp h')), if_neg h]

lemma Sbar_eq_Ups {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    Sbar U p n ω = Ups ((n : ℝ)⁻¹ * V (chain U ω) p n) := by
  apply Subtype.ext
  funext t
  show (fun k => if k = n then (n : ℝ)⁻¹ * V (chain U ω) p n else 0) ⌊(n : ℝ) * clamp01 t⌋₊ =
    (Ups ((n : ℝ)⁻¹ * V (chain U ω) p n) : ℝ → ℝ) t
  rw [Ups_apply]
  simp only
  by_cases h : 1 ≤ t
  · rw [if_pos ((floor_mul_clamp_eq_iff hn t).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((floor_mul_clamp_eq_iff hn t).mp h')), if_neg h]

lemma leftLim0_Ups (x : ℝ) {t : ℝ} (ht : t ≤ 1) : leftLim0 (Ups x) t = 0 := by
  unfold leftLim0
  split_ifs with h0
  · rfl
  · apply leftLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Ups_apply, if_neg (by intro h; exact absurd (lt_of_lt_of_le (mem_Iio.mp hs) ht) (not_lt.mpr h))]

/-- The parametrization of `Γ′(x 𝟙_{{1}})`. -/
lemma isParam_Ups (x : ℝ) :
    IsParam (Ups x) (fun s => x * max 0 (2 * s - 1)) (fun s => min (2 * s) 1) := by
  refine ⟨by fun_prop, by fun_prop, ?_, ?_⟩
  · ext ⟨u, t⟩
    simp only [mem_image, extGraph, mem_setOf_eq, Prod.mk.injEq, mem_Icc]
    constructor
    · rintro ⟨s, hs, rfl, rfl⟩
      have ht0 : 0 ≤ min (2 * s) 1 := le_min (by linarith [hs.1]) (by norm_num)
      refine ⟨⟨ht0, min_le_right _ _⟩, ?_⟩
      rw [leftLim0_Ups x (min_le_right _ _), Ups_apply]
      by_cases h : 2 * s ≤ 1
      · have : max 0 (2 * s - 1) = 0 := max_eq_left (by linarith)
        rw [this, mul_zero]
        split_ifs <;> simp [le_max_left, min_le_left]
      · push Not at h
        rw [min_eq_right h.le, if_pos le_rfl, max_eq_right (by linarith)]
        have h1 : 0 ≤ 2 * s - 1 := by linarith
        have h2 : 2 * s - 1 ≤ 1 := by linarith [hs.2]
        rcases le_total 0 x with hx | hx
        · rw [min_eq_left hx, max_eq_right hx]
          exact ⟨mul_nonneg hx h1, by nlinarith⟩
        · rw [min_eq_right hx, max_eq_left hx]
          exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨⟨ht0, ht1⟩, hu⟩
      rw [leftLim0_Ups x ht1, Ups_apply] at hu
      rcases lt_or_eq_of_le ht1 with ht1 | rfl
      · rw [if_neg (not_le.mpr ht1), min_self, max_self] at hu
        have hu0 : u = 0 := le_antisymm hu.2 hu.1
        refine ⟨t / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · rw [hu0, max_eq_left (by linarith), mul_zero]
        · rw [min_eq_left (by linarith)]; ring
      · rw [if_pos le_rfl] at hu
        rcases eq_or_ne x 0 with hx | hx
        · subst hx
          simp only [min_self, max_self] at hu
          refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
          · rw [zero_mul]; exact le_antisymm hu.1 hu.2
          · norm_num
        · have hr : u / x ∈ Icc (0:ℝ) 1 := by
            rcases lt_or_gt_of_ne hx with hx | hx
            · rw [min_eq_right hx.le, max_eq_left hx.le] at hu
              exact ⟨div_nonneg_of_nonpos hu.2 hx.le, (div_le_one_of_neg hx).mpr hu.1⟩
            · rw [min_eq_left hx.le, max_eq_right hx.le] at hu
              exact ⟨div_nonneg hu.1 hx.le, (div_le_one hx).mpr hu.2⟩
          refine ⟨(u / x + 1) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_, ?_⟩
          · rw [max_eq_right (by linarith [hr.1])]
            field_simp
            ring
          · rw [min_eq_right (by linarith [hr.1])]
  · intro s₁ hs₁ s₂ hs₂ h12
    rcases eq_or_lt_of_le h12 with h | h
    · left; rw [h]
    by_cases hc : 2 * s₁ < 1
    · right; left
      simp only
      rw [min_eq_left hc.le]
      exact lt_min (by linarith) hc
    · push Not at hc
      have e1 : min (2 * s₁) 1 = 1 := min_eq_right hc
      have e2 : min (2 * s₂) 1 = 1 := min_eq_right (by linarith)
      rcases eq_or_ne x 0 with hx | hx
      · left; simp [hx, e1, e2]
      · right; right
        simp only [e1, e2, leftLim0_Ups x le_rfl, zero_sub, abs_neg, true_and]
        rw [max_eq_right (by linarith), max_eq_right (by linarith), abs_mul, abs_mul,
          abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * s₁ - 1),
          abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * s₂ - 1)]
        exact mul_lt_mul_of_pos_left (by linarith) (abs_pos.mpr hx)

lemma dM1_le_of_param' {T : ℝ} {ξ ζ : DPath T} {u t v r : ℝ → ℝ} (hp : IsParam ξ u t)
    (hq : IsParam ζ v r) : dM1 ξ ζ ≤ supDist T u v + supDist T t r := by
  unfold dM1
  exact iInf_le_of_le u <| iInf_le_of_le t <| iInf_le_of_le v <| iInf_le_of_le r <|
    iInf_le_of_le hp <| iInf_le_of_le hq le_rfl

/-- `Υ` is `1`-Lipschitz into `(𝔻[0,1], d_{M₁′})`. -/
theorem dM1_Ups_le (x y : ℝ) : dM1 (Ups x) (Ups y) ≤ ENNReal.ofReal |x - y| := by
  refine le_trans (dM1_le_of_param' (isParam_Ups x) (isParam_Ups y)) ?_
  have h0 : supDist 1 (fun s => min (2 * s) 1) (fun s => min (2 * s) 1) = 0 := by
    unfold supDist; simp
  rw [h0, add_zero]
  unfold supDist
  refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (le_max_left 0 (2 * s - 1))]
  have : max 0 (2 * s - 1) ≤ 1 := max_le (by norm_num) (by linarith [hs.2])
  nlinarith [abs_nonneg (x - y)]


/-! ### Lemma 3.1 from Theorem 2.3 -/

lemma alpha_pos' {p : ℝ} (hp : 0 < p) : 0 < alpha p := by
  unfold alpha; positivity

lemma chain_nonneg' {Ω : Type*} (U : ℕ → Ω → ℝ) (ω : Ω) (k : ℕ) : 0 ≤ chain U ω k := by
  cases k with
  | zero => simp [chain, lindley]
  | succ k => simp only [chain, lindley]; exact le_max_right _ _

lemma V_chain_nonneg {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) (ω : Ω) (n : ℕ) :
    0 ≤ V (chain U ω) p n :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (chain_nonneg' U ω i) p

lemma Ups_mem_DOne {x : ℝ} (hx : 0 ≤ x) : Ups x ∈ DOne := by
  refine ⟨x, hx, fun t ht => ?_⟩
  rw [Ups_apply]
  by_cases h : 1 ≤ t
  · have : t = 1 := le_antisymm ht.2 h
    rw [if_pos h, this, indicator_of_mem (mem_singleton 1), mul_one]
  · rw [if_neg h, indicator_of_notMem (fun h' => h (le_of_eq (mem_singleton_iff.mp h').symm)),
      mul_zero]

lemma eq_Ups_of_mem_DOne {ζ : DPath 1} (hζ : ζ ∈ DOne) : ∃ x : ℝ, 0 ≤ x ∧ ζ = Ups x := by
  obtain ⟨x, hx, hval⟩ := hζ
  refine ⟨x, hx, Subtype.ext (funext fun t => ?_)⟩
  show ζ t = (Ups x : ℝ → ℝ) t
  rw [Ups_apply]
  rcases lt_or_ge t 0 with h0 | h0
  · rw [ζ.2.2.2.1 t h0, hval 0 ⟨le_rfl, by norm_num⟩, if_neg (by linarith),
      indicator_of_notMem (by simp), mul_zero]
  rcases le_or_gt t 1 with h1 | h1
  · rw [hval t ⟨h0, h1⟩]
    by_cases h : 1 ≤ t
    · have : t = 1 := le_antisymm h1 h
      rw [if_pos h, this, indicator_of_mem (mem_singleton 1), mul_one]
    · rw [if_neg h, indicator_of_notMem (fun h' => h (le_of_eq (mem_singleton_iff.mp h').symm)),
        mul_zero]
  · rw [ζ.2.2.2.2 t h1, hval 1 ⟨by norm_num, le_rfl⟩, if_pos h1.le,
      indicator_of_mem (mem_singleton 1), mul_one]

lemma rateS_Ups {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    rateS P U p (Ups x) = Bstar P U p 0 * ENNReal.ofReal (x ^ alpha p) := by
  unfold rateS
  rw [if_pos (Ups_mem_DOne hx)]
  have h1 : (Ups x : ℝ → ℝ) 1 = x := by rw [Ups_apply, if_pos le_rfl]
  have h2 : Function.leftLim (Ups x : ℝ → ℝ) 1 = 0 := by
    have := leftLim0_Ups x (le_refl (1:ℝ))
    unfold leftLim0 at this
    rwa [if_neg one_ne_zero] at this
  rw [h1, h2, sub_zero]

lemma neg_coe_iInf_le {ι : Type*} {s : Set ι} {f : ι → ℝ≥0∞} {L : EReal}
    (h : ∀ i ∈ s, -((f i : ℝ≥0∞) : EReal) ≤ L) :
    -(((⨅ i ∈ s, f i : ℝ≥0∞)) : EReal) ≤ L := by
  rw [EReal.neg_le]
  have h' : ∀ i ∈ s, -L ≤ ((f i : ℝ≥0∞) : EReal) := fun i hi => EReal.neg_le.mp (h i hi)
  generalize -L = m at h' ⊢
  induction m using EReal.rec with
  | bot => exact bot_le
  | top =>
    have : ∀ i ∈ s, f i = ⊤ := fun i hi => by
      have := h' i hi
      rw [top_le_iff] at this
      exact EReal.coe_ennreal_eq_top_iff.mp this
    have : (⨅ i ∈ s, f i) = ⊤ := by simp only [iInf_eq_top]; exact this
    rw [this]; simp
  | coe r =>
    rcases le_or_gt r 0 with hr | hr
    · exact le_trans (by exact_mod_cast hr) (EReal.coe_ennreal_nonneg _)
    · have hr' : ((r : ℝ) : EReal) = ((ENNReal.ofReal r : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hr.le]
      rw [hr'] at h' ⊢
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (le_iInf₂ fun i hi => EReal.coe_ennreal_le_coe_ennreal_iff.mp (h' i hi))

/-- **Lemma 3.1** from **Theorem 2.3** and `B*₀ ∈ (0,∞)` (proof on pp. 9–10). -/
theorem lemma_3_1_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ}
    (h : Standing P U p)
    (h23 : ∀ b : ℝ, 0 ≤ b → Tendsto (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | (n : ℝ) * b ≤ V (chain U ω) p n}))
      atTop (𝓝 (-((Bstar P U p 0 * ENNReal.ofReal (b ^ alpha p) : ℝ≥0∞) : EReal))))
    (hB0 : 0 < Bstar P U p 0) (hBt : Bstar P U p 0 < ⊤) :
    SatisfiesLDP P (Sbar U p) dM1 (fun n => (n : ℝ) ^ alpha p) (rateS P U p) := by
  haveI := h.isProbability
  have hα := alpha_pos' h.p_pos
  have hs : Tendsto (fun n : ℕ => (n : ℝ) ^ alpha p) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hs0 : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ alpha p := hs.eventually_gt_atTop 0
  set X : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * V (chain U ω) p n with hXdef
  have hX0 : ∀ n ω, 0 ≤ X n ω := fun n ω =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (V_chain_nonneg U p ω n)
  have hSX : ∀ n : ℕ, 1 ≤ n → ∀ ω, Sbar U p n ω = Ups (X n ω) := fun n hn ω =>
    Sbar_eq_Ups U p hn ω
  have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  -- a small real radius inside a positive `ε`
  have hrad : ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < ε := by
    intro ε hε
    obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    exact ⟨r, ENNReal.ofReal_pos.mp hr0, hr⟩
  constructor
  · -- lower bound
    intro G hG
    apply neg_coe_iInf_le
    intro ζ hζ
    by_cases hD : ζ ∈ DOne
    swap
    · have : rateS P U p ζ = ⊤ := by unfold rateS; rw [if_neg hD]
      rw [this]; simp
    obtain ⟨x, hx0, rfl⟩ := eq_Ups_of_mem_DOne hD
    rw [rateS_Ups P U p hx0]
    obtain ⟨ε, hε, hball⟩ := hG _ hζ
    obtain ⟨r, hr, hrε⟩ := hrad ε hε
    have hfin : ∀ y : ℝ, Bstar P U p 0 * ENNReal.ofReal (y ^ alpha p) ≠ ⊤ := fun y =>
      ENNReal.mul_ne_top hBt.ne ENNReal.ofReal_ne_top
    set A := (Bstar P U p 0 * ENNReal.ofReal (x ^ alpha p)).toReal
    set B := (Bstar P U p 0 * ENNReal.ofReal ((x + r) ^ alpha p)).toReal
    have hconv : ∀ y : ℝ, (-((Bstar P U p 0 * ENNReal.ofReal (y ^ alpha p) : ℝ≥0∞) : EReal)) =
        ((-(Bstar P U p 0 * ENNReal.ofReal (y ^ alpha p)).toReal : ℝ) : EReal) := by
      intro y
      rw [EReal.coe_neg, EReal.coe_ennreal_toReal (hfin y)]
    have hAB : -B < -A := by
      simp only [A, B, neg_lt_neg_iff, ENNReal.toReal_mul]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hx0 _),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx0 (by linarith) hα)
        (ENNReal.toReal_pos hB0.ne' hBt.ne)
    rw [hconv x]
    have ha := h23 x hx0
    rw [hconv x] at ha
    have hb := h23 (x + r) (by linarith)
    rw [hconv (x + r)] at hb
    refine le_liminf_speedLog_of_diff hs (fun n => measure_ne_top P _)
      (fun n => measure_ne_top P _) hAB ha hb ?_
    filter_upwards [hge1] with n hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω hω
    simp only [mem_setOf_eq] at hω
    simp only [mem_union, mem_setOf_eq]
    by_cases hc : (n : ℝ) * (x + r) ≤ V (chain U ω) p n
    · exact Or.inr hc
    · left
      push Not at hc
      rw [hSX n hn ω]
      apply hball
      simp only [mem_setOf_eq]
      have e1 : x ≤ X n ω := (le_inv_mul_iff₀ hnpos).mpr hω
      have e2 : X n ω < x + r := (inv_mul_lt_iff₀ hnpos).mpr hc
      calc dM1 (Ups x) (Ups (X n ω)) ≤ ENNReal.ofReal |x - X n ω| := dM1_Ups_le _ _
        _ ≤ ENNReal.ofReal r := by
          apply ENNReal.ofReal_le_ofReal
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        _ < ε := hrε
  · -- upper bound
    intro F hF
    set Aset : Set ℝ := {x | 0 ≤ x ∧ Ups x ∈ F}
    by_cases hA : Aset.Nonempty
    swap
    · refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hge1, hs0] with n hn hsn
      have : {ω | Sbar U p n ω ∈ F} = ∅ := by
        ext ω
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro hω
        rw [hSX n hn ω] at hω
        exact hA ⟨X n ω, hX0 n ω, hω⟩
      rw [this, measure_empty, speedLog_zero hsn]
      exact bot_le
    set a := sInf Aset
    have hbdd : BddBelow Aset := ⟨0, fun y hy => hy.1⟩
    have ha0 : 0 ≤ a := le_csInf hA (fun y hy => hy.1)
    have haA : Ups a ∈ F := by
      by_contra hc
      obtain ⟨ε, hε, hball⟩ := hF (Ups a) hc
      obtain ⟨r, hr, hrε⟩ := hrad ε hε
      obtain ⟨x, hxA, hxlt⟩ := Real.lt_sInf_add_pos hA hr
      have hax : a ≤ x := csInf_le hbdd hxA
      have : Ups x ∈ Fᶜ := by
        apply hball
        simp only [mem_setOf_eq]
        calc dM1 (Ups a) (Ups x) ≤ ENNReal.ofReal |a - x| := dM1_Ups_le _ _
          _ ≤ ENNReal.ofReal r := by
            apply ENNReal.ofReal_le_ofReal
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          _ < ε := hrε
      exact this hxA.2
    calc limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P {ω | Sbar U p n ω ∈ F})) atTop
        ≤ limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
            (P {ω | (n : ℝ) * a ≤ V (chain U ω) p n})) atTop := by
          refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
          filter_upwards [hge1, hs0] with n hn hsn
          apply speedLog_mono hsn
          apply measure_mono
          intro ω hω
          simp only [mem_setOf_eq] at hω ⊢
          rw [hSX n hn ω] at hω
          have hle : a ≤ X n ω := csInf_le hbdd ⟨hX0 n ω, hω⟩
          exact (le_inv_mul_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mp hle
      _ = -((Bstar P U p 0 * ENNReal.ofReal (a ^ alpha p) : ℝ≥0∞) : EReal) :=
          (h23 a ha0).limsup_eq
      _ ≤ -(((⨅ ζ ∈ F, rateS P U p ζ : ℝ≥0∞)) : EReal) := by
          rw [EReal.neg_le_neg_iff]
          apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          rw [← rateS_Ups P U p ha0]
          exact iInf₂_le _ haA

end ReflectedRWLDP.SamplePath

end Sec_Lemma31

section Sec_ParamCore

open Set Filter Topology

namespace ReflectedRWLDP.SamplePath

/-- Hypotheses on a "clock" `G` (with left limits `Gm`) for building a parametrization. -/
structure GoodClock {T : ℝ} (ξ : DPath T) (G Gm : ℝ → ℝ) : Prop where
  Gm0 : Gm 0 = 0
  G0 : 0 ≤ G 0
  grow : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T, s ≤ t → G s + (t - s) ≤ G t
  rc : ∀ t ∈ Ico (0:ℝ) T, ContinuousWithinAt G (Ici t) t
  Gm_ge : ∀ t ∈ Ioc (0:ℝ) T, ∀ s ∈ Ico (0:ℝ) t, G s ≤ Gm t
  Gm_approx : ∀ t ∈ Ioc (0:ℝ) T, ∀ ε > 0, ∃ s ∈ Ico (0:ℝ) t, Gm t - ε < G s
  jump_iff : ∀ t ∈ Icc (0:ℝ) T, Gm t < G t ↔ jump ξ t ≠ 0

namespace GoodClock

variable {T : ℝ} {ξ : DPath T} {G Gm : ℝ → ℝ}

/-- The time coordinate of the clock parametrization. -/
noncomputable def tau (T : ℝ) (G : ℝ → ℝ) (σ : ℝ) : ℝ := sInf {t ∈ Icc (0:ℝ) T | σ ≤ G t}

/-- The fraction of the jump at time `tau σ` reached at clock value `σ`. -/
noncomputable def frac (T : ℝ) (G Gm : ℝ → ℝ) (σ : ℝ) : ℝ :=
  (σ - Gm (tau T G σ)) / (G (tau T G σ) - Gm (tau T G σ))

/-- The space coordinate of the clock parametrization. -/
noncomputable def uP {T : ℝ} (ξ : DPath T) (G Gm : ℝ → ℝ) (σ : ℝ) : ℝ :=
  leftLim0 ξ (tau T G σ) + frac T G Gm σ * jump ξ (tau T G σ)

lemma Gm_le_G (h : GoodClock ξ G Gm) (hT : 0 ≤ T) : ∀ t ∈ Icc (0:ℝ) T, Gm t ≤ G t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0; rw [h.Gm0]; exact h.G0
  · by_contra hlt
    push Not at hlt
    obtain ⟨s, hs, hs2⟩ := h.Gm_approx t ⟨hpos, ht.2⟩ (Gm t - G t) (by linarith)
    have := h.grow s ⟨hs.1, by linarith [hs.2, ht.2]⟩ t ht hs.2.le
    linarith [hs.2]

lemma G_mono (h : GoodClock ξ G Gm) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T)
    (hst : s ≤ t) : G s ≤ G t := by
  have := h.grow s hs t ht hst; linarith

lemma G_strictMono (h : GoodClock ξ G Gm) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T)
    (ht : t ∈ Icc (0:ℝ) T) (hst : s < t) : G s < G t := by
  have := h.grow s hs t ht hst.le; linarith

section tau

variable (h : GoodClock ξ G Gm) (hT : 0 ≤ T)
include h hT

lemma tau_set_nonempty {σ : ℝ} (hσ : σ ≤ G T) : {t ∈ Icc (0:ℝ) T | σ ≤ G t}.Nonempty :=
  ⟨T, ⟨⟨hT, le_rfl⟩, hσ⟩⟩

lemma tau_mem {σ : ℝ} (hσ : σ ≤ G T) : tau T G σ ∈ Icc (0:ℝ) T := by
  have hne := tau_set_nonempty h hT hσ
  have hbdd : BddBelow {t ∈ Icc (0:ℝ) T | σ ≤ G t} := ⟨0, fun x hx => hx.1.1⟩
  constructor
  · exact le_csInf hne (fun x hx => hx.1.1)
  · exact csInf_le hbdd ⟨⟨hT, le_rfl⟩, hσ⟩

lemma tau_le {σ t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hσt : σ ≤ G t) : tau T G σ ≤ t :=
  csInf_le ⟨0, fun x hx => hx.1.1⟩ ⟨ht, hσt⟩

lemma G_lt_of_lt_tau {σ s : ℝ} (hσ : σ ≤ G T) (hs : s ∈ Icc (0:ℝ) T) (hlt : s < tau T G σ) :
    G s < σ := by
  by_contra hc
  push Not at hc
  have := tau_le h hT hs hc
  linarith

lemma le_G_tau {σ : ℝ} (hσ : σ ≤ G T) : σ ≤ G (tau T G σ) := by
  have hmem := tau_mem h hT hσ
  rcases eq_or_lt_of_le hmem.2 with heq | hlt
  · rw [heq]; exact hσ
  · -- right-continuity of `G` at `tau σ`
    by_contra hc
    push Not at hc
    have hrc := h.rc _ ⟨hmem.1, hlt⟩
    have hev : ∀ᶠ t in 𝓝[Ici (tau T G σ)] (tau T G σ), G t < σ :=
      hrc.eventually (gt_mem_nhds hc)
    rw [Filter.Eventually, mem_nhdsWithin] at hev
    obtain ⟨U, hU, hxU, hUs⟩ := hev
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hxU
    set t0 := tau T G σ
    set t1 := min (t0 + ε / 2) T
    have ht1 : t0 < t1 := lt_min (by linarith) hlt
    have ht1mem : t1 ∈ Icc (0:ℝ) T := ⟨by linarith [hmem.1], min_le_right _ _⟩
    -- every `t ∈ (t0, t1]` has `G t < σ`
    have hGt1 : G t1 < σ := by
      apply hUs
      refine ⟨hball ?_, ht1.le⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> [linarith; linarith [min_le_left (t0 + ε / 2) T]]
    -- but the infimum is approximated from above
    obtain ⟨t, ⟨htmem, hσt⟩, htlt⟩ := (csInf_lt_iff ⟨0, fun x hx => hx.1.1⟩
      (tau_set_nonempty h hT hσ)).mp (show t0 < t1 from ht1)
    have := G_mono h htmem ht1mem htlt.le
    linarith

lemma Gm_tau_le {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ G T) : Gm (tau T G σ) ≤ σ := by
  have hmem := tau_mem h hT hσ
  rcases eq_or_lt_of_le hmem.1 with h0 | hpos
  · rw [← h0, h.Gm0]; exact hσ0
  · by_contra hc
    push Not at hc
    obtain ⟨s, hs, hs2⟩ := h.Gm_approx _ ⟨hpos, hmem.2⟩ (Gm (tau T G σ) - σ) (by linarith)
    have := G_lt_of_lt_tau h hT hσ ⟨hs.1, by linarith [hs.2, hmem.2]⟩ hs.2
    linarith

lemma tau_mono {σ σ' : ℝ} (hσ' : σ' ≤ G T) (hle : σ ≤ σ') : tau T G σ ≤ tau T G σ' :=
  by
  have hmem := tau_mem h hT hσ'
  exact tau_le h hT hmem (le_trans hle (le_G_tau h hT hσ'))

lemma tau_lip {σ σ' : ℝ} (hσ' : σ' ≤ G T) (hle : σ ≤ σ') :
    tau T G σ' ≤ tau T G σ + (σ' - σ) := by
  have hσ : σ ≤ G T := le_trans hle hσ'
  have hmem := tau_mem h hT hσ
  set t' := tau T G σ + (σ' - σ)
  by_cases ht' : T ≤ t'
  · exact le_trans (tau_mem h hT hσ').2 ht'
  · push Not at ht'
    have ht'mem : t' ∈ Icc (0:ℝ) T := ⟨by linarith [hmem.1], ht'.le⟩
    apply tau_le h hT ht'mem
    have := h.grow _ hmem t' ht'mem (by linarith)
    have := le_G_tau h hT hσ
    linarith

lemma frac_mem {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ G T) : frac T G Gm σ ∈ Icc (0:ℝ) 1 := by
  unfold frac
  have h1 := Gm_tau_le h hT hσ0 hσ
  have h2 := le_G_tau h hT hσ
  rcases eq_or_lt_of_le (Gm_le_G h hT _ (tau_mem h hT hσ)) with heq | hlt
  · rw [heq, sub_self, div_zero]; exact ⟨le_rfl, zero_le_one⟩
  · constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_one (by linarith)]; linarith


end tau

/-- `uP σ` in terms of the clock value: `uP σ = L + (σ - Gm) * c` where `c = jump/(G - Gm)`. -/
lemma uP_eq (σ : ℝ) :
    uP ξ G Gm σ = leftLim0 ξ (tau T G σ) +
      (σ - Gm (tau T G σ)) * (jump ξ (tau T G σ) / (G (tau T G σ) - Gm (tau T G σ))) := by
  unfold uP frac; ring

/-- At the top of the flat piece the space coordinate is `ξ(tau σ)`. -/
lemma xi_eq (hT : 0 ≤ T) (h : GoodClock ξ G Gm) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    ξ t = leftLim0 ξ t + (G t - Gm t) * (jump ξ t / (G t - Gm t)) := by
  rcases eq_or_lt_of_le (Gm_le_G h hT t ht) with heq | hlt
  · have hj : jump ξ t = 0 := by
      by_contra hj; exact absurd heq (ne_of_lt ((h.jump_iff t ht).mpr hj))
    rw [heq, sub_self, zero_mul, add_zero]
    have : ξ t = leftLim0 ξ t + jump ξ t := by unfold jump; ring
    rw [this, hj, add_zero]
  · rw [mul_div_cancel₀ _ (by linarith : G t - Gm t ≠ 0)]
    unfold jump; ring

lemma abs_convex_le {a b c e θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (ha : |a - c| ≤ e) (hb : |b - c| ≤ e) :
    |a + θ * (b - a) - c| ≤ e := by
  have : a + θ * (b - a) - c = (1 - θ) * (a - c) + θ * (b - c) := by ring
  rw [this]
  calc |(1 - θ) * (a - c) + θ * (b - c)| ≤ |(1 - θ) * (a - c)| + |θ * (b - c)| := abs_add_le _ _
    _ = (1 - θ) * |a - c| + θ * |b - c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hθ.2]), abs_of_nonneg hθ.1]
    _ ≤ (1 - θ) * e + θ * e := by
        gcongr
        · linarith [hθ.2]
        · exact hθ.1
    _ = e := by ring

/-- Right side control of a càdlàg path. -/
lemma right_ctrl (ξ : DPath T) {t0 : ℝ} (ht0 : t0 ∈ Icc (0:ℝ) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Ioc t0 T, s < t0 + δ →
      |leftLim0 ξ s - ξ t0| ≤ ε ∧ |ξ s - ξ t0| ≤ ε := by
  rcases eq_or_lt_of_le ht0.2 with heq | hlt
  · refine ⟨1, one_pos, fun s hs _ => ?_⟩
    exfalso; rw [heq] at hs; exact absurd hs.2 (not_le.mpr hs.1)
  · have hrc := ξ.2.1 t0 ⟨ht0.1, hlt⟩
    rw [Metric.continuousWithinAt_iff] at hrc
    obtain ⟨δ, hδ, hδ'⟩ := hrc ε hε
    have key : ∀ r, t0 ≤ r → r < t0 + δ → |ξ r - ξ t0| < ε := by
      intro r hr1 hr2
      have := hδ' (x := r) hr1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rwa [Real.dist_eq] at this
    refine ⟨δ, hδ, fun s hs hsδ => ⟨?_, (key s hs.1.le hsδ).le⟩⟩
    have hs0 : s ≠ 0 := by linarith [hs.1, ht0.1]
    have hspos : 0 < s := by linarith [hs.1, ht0.1]
    unfold leftLim0; rw [if_neg hs0]
    obtain ⟨l, hl⟩ := ξ.2.2.1 s ⟨hspos, hs.2⟩
    rw [leftLim_eq_of_tendsto hl]
    have hev : ∀ᶠ r in 𝓝[<] s, ξ r ∈ Icc (ξ t0 - ε) (ξ t0 + ε) := by
      have : Ioo t0 s ∈ 𝓝[<] s := Ioo_mem_nhdsLT hs.1
      filter_upwards [this] with r hr
      have := key r hr.1.le (by linarith [hr.2])
      rw [abs_lt] at this
      exact ⟨by linarith, by linarith⟩
    have hmem := isClosed_Icc.mem_of_tendsto hl hev
    rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]

/-- Left side control of a càdlàg path. -/
lemma left_ctrl (ξ : DPath T) {t0 : ℝ} (ht0 : t0 ∈ Icc (0:ℝ) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Ico 0 t0, t0 - δ < s →
      |leftLim0 ξ s - leftLim0 ξ t0| ≤ ε ∧ |ξ s - leftLim0 ξ t0| ≤ ε := by
  rcases eq_or_lt_of_le ht0.1 with heq | hpos
  · refine ⟨1, one_pos, fun s hs _ => ?_⟩
    exfalso; rw [← heq] at hs; exact absurd hs.2 (not_lt.mpr hs.1)
  · obtain ⟨l, hl⟩ := ξ.2.2.1 t0 ⟨hpos, ht0.2⟩
    have hL : leftLim0 ξ t0 = l := by
      unfold leftLim0; rw [if_neg (ne_of_gt hpos)]; exact leftLim_eq_of_tendsto hl
    rw [hL]
    rw [Metric.tendsto_nhdsWithin_nhds] at hl
    obtain ⟨δ, hδ, hδ'⟩ := hl ε hε
    have key : ∀ r, t0 - δ < r → r < t0 → |ξ r - l| < ε := by
      intro r hr1 hr2
      have := hδ' (x := r) hr2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rwa [Real.dist_eq] at this
    refine ⟨min δ t0, lt_min hδ hpos, fun s hs hsδ => ⟨?_, (key s (by linarith [min_le_left δ t0]) hs.2).le⟩⟩
    have hspos : 0 < s := by linarith [min_le_right δ t0]
    unfold leftLim0; rw [if_neg (ne_of_gt hspos)]
    obtain ⟨m, hm⟩ := ξ.2.2.1 s ⟨hspos, by linarith [hs.2, ht0.2]⟩
    rw [leftLim_eq_of_tendsto hm]
    have hev : ∀ᶠ r in 𝓝[<] s, ξ r ∈ Icc (l - ε) (l + ε) := by
      have : Ioo (t0 - min δ t0) s ∈ 𝓝[<] s := Ioo_mem_nhdsLT hsδ
      filter_upwards [this] with r hr
      have := key r (by linarith [hr.1, min_le_left δ t0]) (by linarith [hr.2, hs.2])
      rw [abs_lt] at this
      exact ⟨by linarith, by linarith⟩
    have hmem := isClosed_Icc.mem_of_tendsto hm hev
    rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]

section cont

variable (h : GoodClock ξ G Gm) (hT : 0 ≤ T)
include h hT

lemma uP_mem_seg {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ G T) {c e : ℝ}
    (ha : |leftLim0 ξ (tau T G σ) - c| ≤ e) (hb : |ξ (tau T G σ) - c| ≤ e) :
    |uP ξ G Gm σ - c| ≤ e := by
  unfold uP jump
  exact abs_convex_le (frac_mem h hT hσ0 hσ) ha hb

lemma continuousOn_uP : ContinuousOn (uP ξ G Gm) (Icc 0 (G T)) := by
  intro σ0 hσ0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set t0 := tau T G σ0 with ht0def
  have ht0 : t0 ∈ Icc 0 T := tau_mem h hT hσ0.2
  set c := jump ξ t0 / (G t0 - Gm t0)
  obtain ⟨δr, hδr, hR⟩ := right_ctrl ξ ht0 (by positivity : (0:ℝ) < ε / 4)
  obtain ⟨δl, hδl, hL⟩ := left_ctrl ξ ht0 (by positivity : (0:ℝ) < ε / 4)
  refine ⟨min (min δr δl) (ε / 2 / (|c| + 1)), lt_min (lt_min hδr hδl)
    (div_pos (half_pos hε) (by positivity)), ?_⟩
  intro σ hσ hdist
  rw [Real.dist_eq] at hdist ⊢
  have hd1 : |σ - σ0| < δr := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
  have hd2 : |σ - σ0| < δl := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
  have hd3 : |σ - σ0| * |c| ≤ ε / 2 := by
    have h3 : |σ - σ0| < ε / 2 / (|c| + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h3
    nlinarith [abs_nonneg (σ - σ0), abs_nonneg c]
  have hu0 : uP ξ G Gm σ0 = leftLim0 ξ t0 + (σ0 - Gm t0) * c := uP_eq σ0
  have hξ0 : ξ t0 = leftLim0 ξ t0 + (G t0 - Gm t0) * c := xi_eq hT h ht0
  set t := tau T G σ with htdef
  have ht : t ∈ Icc 0 T := tau_mem h hT hσ.2
  rcases lt_trichotomy t t0 with hlt | heq | hgt
  · -- left case
    have hσσ0 : σ ≤ σ0 := by
      by_contra hc; push Not at hc
      have : t0 ≤ t := tau_mono h hT hσ.2 hc.le
      linarith
    have ht0pos : 0 < t0 := lt_of_le_of_lt ht.1 hlt
    have hσGm : σ ≤ Gm t0 := le_trans (le_G_tau h hT hσ.2) (h.Gm_ge t0 ⟨ht0pos, ht0.2⟩ t ⟨ht.1, hlt⟩)
    have hGmσ0 : Gm t0 ≤ σ0 := Gm_tau_le h hT hσ0.1 hσ0.2
    have hlip : t0 ≤ t + (σ0 - σ) := tau_lip h hT hσ0.2 hσσ0
    have habs : |σ - σ0| = σ0 - σ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    obtain ⟨hA, hB⟩ := hL t ⟨ht.1, hlt⟩ (by linarith)
    have hmain := uP_mem_seg h hT hσ.1 hσ.2 hA hB
    have hx : |uP ξ G Gm σ0 - leftLim0 ξ t0| ≤ ε / 2 := by
      rw [hu0, add_sub_cancel_left, abs_mul, abs_of_nonneg (by linarith)]
      calc (σ0 - Gm t0) * |c| ≤ |σ - σ0| * |c| := by
            rw [habs]; gcongr <;> linarith
        _ ≤ ε / 2 := hd3
    calc |uP ξ G Gm σ - uP ξ G Gm σ0|
        ≤ |uP ξ G Gm σ - leftLim0 ξ t0| + |uP ξ G Gm σ0 - leftLim0 ξ t0| := by
          rw [abs_sub_comm (uP ξ G Gm σ0)]; exact abs_sub_le _ _ _
      _ < ε := by linarith
  · -- same time
    have hu : uP ξ G Gm σ = leftLim0 ξ t0 + (σ - Gm t0) * c := by rw [uP_eq σ, ← htdef, heq]
    rw [hu, hu0]
    have : leftLim0 ξ t0 + (σ - Gm t0) * c - (leftLim0 ξ t0 + (σ0 - Gm t0) * c)
        = (σ - σ0) * c := by ring
    rw [this, abs_mul]; linarith
  · -- right case
    have hσσ0 : σ0 ≤ σ := by
      by_contra hc; push Not at hc
      have : t ≤ t0 := tau_mono h hT hσ0.2 hc.le
      linarith
    have hGσ : G t0 < σ := by
      by_contra hc; push Not at hc
      have : t ≤ t0 := tau_le h hT ht0 hc
      linarith
    have hσ0G : σ0 ≤ G t0 := le_G_tau h hT hσ0.2
    have hlip : t ≤ t0 + (σ - σ0) := tau_lip h hT hσ.2 hσσ0
    have habs : |σ - σ0| = σ - σ0 := abs_of_nonneg (by linarith)
    obtain ⟨hA, hB⟩ := hR t ⟨hgt, ht.2⟩ (by linarith)
    have hmain := uP_mem_seg h hT hσ.1 hσ.2 hA hB
    have hx : |uP ξ G Gm σ0 - ξ t0| ≤ ε / 2 := by
      rw [hu0, hξ0]
      have : leftLim0 ξ t0 + (σ0 - Gm t0) * c - (leftLim0 ξ t0 + (G t0 - Gm t0) * c)
          = -((G t0 - σ0) * c) := by ring
      rw [this, abs_neg, abs_mul, abs_of_nonneg (by linarith)]
      calc (G t0 - σ0) * |c| ≤ |σ - σ0| * |c| := by
            rw [habs]; gcongr <;> linarith
        _ ≤ ε / 2 := hd3
    calc |uP ξ G Gm σ - uP ξ G Gm σ0|
        ≤ |uP ξ G Gm σ - ξ t0| + |uP ξ G Gm σ0 - ξ t0| := by
          rw [abs_sub_comm (uP ξ G Gm σ0)]; exact abs_sub_le _ _ _
      _ < ε := by linarith

lemma continuousOn_tau : ContinuousOn (tau T G) (Icc 0 (G T)) := by
  intro σ0 hσ0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun σ hσ hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  rcases le_total σ σ0 with hle | hle
  · have h1 := tau_mono h hT hσ0.2 hle
    have h2 := tau_lip h hT hσ0.2 hle
    rw [abs_lt] ; rw [abs_lt] at hd; constructor <;> linarith
  · have h1 := tau_mono h hT hσ.2 hle
    have h2 := tau_lip h hT hσ.2 hle
    rw [abs_lt] ; rw [abs_lt] at hd; constructor <;> linarith


lemma Gm_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : 0 ≤ Gm t := by
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · rw [← h0, h.Gm0]
  · exact le_trans h.G0 (h.Gm_ge t ⟨hpos, ht.2⟩ 0 ⟨le_rfl, hpos⟩)

lemma G_lt_Gm {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) (hst : s < t) :
    G s < Gm t := by
  have htpos : 0 < t := lt_of_le_of_lt hs.1 hst
  have h1 := G_strictMono h hs ⟨by linarith [hs.1], by linarith [ht.2]⟩
    (show s < (s + t) / 2 by linarith)
  have h2 := h.Gm_ge t ⟨htpos, ht.2⟩ ((s + t) / 2) ⟨by linarith [hs.1], by linarith⟩
  linarith

lemma mem_extGraph {σ : ℝ} (hσ : σ ∈ Icc 0 (G T)) :
    (uP ξ G Gm σ, tau T G σ) ∈ extGraph ξ := by
  refine ⟨tau_mem h hT hσ.2, ?_⟩
  show uP ξ G Gm σ ∈ _
  have hθ := frac_mem h hT hσ.1 hσ.2
  unfold uP jump
  set a := leftLim0 ξ (tau T G σ)
  set b := ξ (tau T G σ)
  set θ := frac T G Gm σ
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
    constructor <;> nlinarith [hθ.1, hθ.2]
  · rw [min_eq_right hab, max_eq_left hab]
    constructor <;> nlinarith [hθ.1, hθ.2]

lemma surj_extGraph {q : ℝ × ℝ} (hq : q ∈ extGraph ξ) :
    ∃ σ ∈ Icc 0 (G T), (uP ξ G Gm σ, tau T G σ) = q := by
  obtain ⟨u, t⟩ := q
  obtain ⟨ht, hu⟩ := hq
  simp only at ht hu
  set L := leftLim0 ξ t
  set θ := (u - L) / jump ξ t
  have hGmG := Gm_le_G h hT t ht
  have hjb : jump ξ t = ξ t - L := rfl
  have hθ : θ ∈ Icc (0:ℝ) 1 := by
    rcases eq_or_ne (jump ξ t) 0 with hj | hj
    · simp only [θ, hj, div_zero]; exact ⟨le_rfl, zero_le_one⟩
    · rcases lt_or_gt_of_ne hj with hneg | hpos
      · have hlt : ξ t < L := by linarith
        rw [min_eq_right hlt.le, max_eq_left hlt.le] at hu
        constructor
        · exact div_nonneg_of_nonpos (by linarith [hu.2]) hneg.le
        · rw [div_le_one_of_neg hneg]; linarith [hu.1]
      · have hlt : L < ξ t := by linarith
        rw [min_eq_left hlt.le, max_eq_right hlt.le] at hu
        constructor
        · exact div_nonneg (by linarith [hu.1]) hpos.le
        · rw [div_le_one hpos]; linarith [hu.2]
  set σ := Gm t + (G t - Gm t) * θ with hσdef
  have hσ1 : Gm t ≤ σ := by nlinarith [hθ.1]
  have hσ2 : σ ≤ G t := by nlinarith [hθ.2]
  have hσmem : σ ∈ Icc 0 (G T) :=
    ⟨le_trans (Gm_nonneg h hT ht) hσ1, le_trans hσ2 (G_mono h ht ⟨hT, le_rfl⟩ ht.2)⟩
  have htau : tau T G σ = t := by
    apply le_antisymm (tau_le h hT ht hσ2)
    by_contra hc
    push Not at hc
    have hm := tau_mem h hT hσmem.2
    have h1 := G_lt_Gm h hT hm ht hc
    have h2 := le_G_tau h hT hσmem.2
    linarith
  refine ⟨σ, hσmem, ?_⟩
  have hu' : uP ξ G Gm σ = u := by
    unfold uP frac
    rw [htau]
    rcases eq_or_lt_of_le hGmG with heq | hlt
    · have hj : jump ξ t = 0 := by
        by_contra hj; exact absurd heq (ne_of_lt ((h.jump_iff t ht).mpr hj))
      have hξL : ξ t = L := by linarith
      rw [hξL, min_self, max_self] at hu
      rw [hj, mul_zero, add_zero]; exact le_antisymm hu.1 hu.2
    · have hj : jump ξ t ≠ 0 := (h.jump_iff t ht).mp hlt
      have : (σ - Gm t) / (G t - Gm t) = θ := by
        rw [hσdef]; field_simp; ring
      rw [this]
      simp only [θ]
      field_simp
      ring
  rw [hu', htau]

lemma strict {σ σ' : ℝ} (hσ : σ ∈ Icc 0 (G T)) (hσ' : σ' ∈ Icc 0 (G T)) (hlt : σ < σ') :
    graphLT ξ (uP ξ G Gm σ, tau T G σ) (uP ξ G Gm σ', tau T G σ') := by
  have hmono := tau_mono h hT hσ'.2 hlt.le
  rcases eq_or_lt_of_le hmono with heq | hlt'
  · right
    refine ⟨heq, ?_⟩
    simp only
    set t := tau T G σ
    have ht : t ∈ Icc 0 T := tau_mem h hT hσ.2
    have hGmσ : Gm t ≤ σ := Gm_tau_le h hT hσ.1 hσ.2
    have hσ'G : σ' ≤ G t := by rw [heq]; exact le_G_tau h hT hσ'.2
    have hGG : Gm t < G t := by linarith
    have hj : jump ξ t ≠ 0 := (h.jump_iff t ht).mp hGG
    have e1 : leftLim0 ξ t - uP ξ G Gm σ = -(frac T G Gm σ * jump ξ t) := by unfold uP; ring
    have e2 : leftLim0 ξ t - uP ξ G Gm σ' = -(frac T G Gm σ' * jump ξ t) := by
      unfold uP; rw [← heq]; ring
    rw [← heq, e1, e2, abs_neg, abs_neg, abs_mul, abs_mul]
    have hf1 := frac_mem h hT hσ.1 hσ.2
    have hf2 := frac_mem h hT hσ'.1 hσ'.2
    rw [abs_of_nonneg hf1.1, abs_of_nonneg hf2.1]
    apply mul_lt_mul_of_pos_right _ (abs_pos.mpr hj)
    unfold frac
    rw [← heq]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  · left; exact hlt'

end cont

/-- The rescaled clock parametrization on `[0,T]`. -/
noncomputable def Pu {T : ℝ} (ξ : DPath T) (G Gm : ℝ → ℝ) (s : ℝ) : ℝ :=
  uP ξ G Gm (s * (G T / T))

/-- The rescaled clock parametrization on `[0,T]` (time coordinate). -/
noncomputable def Pt (T : ℝ) (G : ℝ → ℝ) (s : ℝ) : ℝ := tau T G (s * (G T / T))

lemma clock_param (h : GoodClock ξ G Gm) (hT : 0 < T) :
    IsParam ξ (Pu ξ G Gm) (Pt T G) ∧
      ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
        graphLT ξ (Pu ξ G Gm s₁, Pt T G s₁) (Pu ξ G Gm s₂, Pt T G s₂) := by
  have hGT : T ≤ G T := by
    have := h.grow 0 ⟨le_rfl, hT.le⟩ T ⟨hT.le, le_rfl⟩ hT.le
    linarith [h.G0]
  have hc : 0 < G T / T := div_pos (by linarith) hT
  have hmaps : MapsTo (fun s => s * (G T / T)) (Icc 0 T) (Icc 0 (G T)) := by
    intro s hs
    refine ⟨mul_nonneg hs.1 hc.le, ?_⟩
    calc s * (G T / T) ≤ T * (G T / T) := mul_le_mul_of_nonneg_right hs.2 hc.le
      _ = G T := by field_simp
  have hcont : Continuous (fun s : ℝ => s * (G T / T)) := continuous_id.mul continuous_const
  have hstrict : ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
      graphLT ξ (Pu ξ G Gm s₁, Pt T G s₁) (Pu ξ G Gm s₂, Pt T G s₂) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    exact strict h hT.le (hmaps hs₁) (hmaps hs₂) (mul_lt_mul_of_pos_right hlt hc)
  refine ⟨⟨(continuousOn_uP h hT.le).comp hcont.continuousOn hmaps,
    (continuousOn_tau h hT.le).comp hcont.continuousOn hmaps, ?_, ?_⟩, hstrict⟩
  · apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      exact mem_extGraph h hT.le (hmaps hs)
    · intro q hq
      obtain ⟨σ, hσ, hσq⟩ := surj_extGraph h hT.le hq
      refine ⟨σ / (G T / T), ⟨div_nonneg hσ.1 hc.le, ?_⟩, ?_⟩
      · rw [div_le_iff₀ hc]
        calc σ ≤ G T := hσ.2
          _ = T * (G T / T) := by field_simp
      · simp only [Pu, Pt]
        rw [div_mul_cancel₀ _ hc.ne']
        exact hσq
  · intro s₁ hs₁ s₂ hs₂ hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · left; rw [heq]
    · right; exact hstrict s₁ hs₁ s₂ hs₂ hlt

end GoodClock

end ReflectedRWLDP.SamplePath

end Sec_ParamCore

section Sec_ParamTri

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

lemma graphLT_irrefl (ξ : DPath T) (q : ℝ × ℝ) : ¬ graphLT ξ q q := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

lemma graphLT_trans (ξ : DPath T) {a b c : ℝ × ℝ} (hab : graphLT ξ a b) (hbc : graphLT ξ b c) :
    graphLT ξ a c := by
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h1.trans h2, by rw [h1] at h1' ⊢; rw [h2] at h1' ⊢; exact h1'.trans (h2 ▸ h2')⟩

lemma graphLE_not_LT (ξ : DPath T) {a b : ℝ × ℝ} (hab : graphLE ξ a b) (hba : graphLT ξ b a) :
    False := by
  rcases hab with rfl | hab
  · exact graphLT_irrefl ξ a hba
  · exact graphLT_irrefl ξ a (graphLT_trans ξ hab hba)

/-- A continuous nondecreasing self-map of `[0,T]` fixing the endpoints. -/
structure IsReparam (T : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 T)
  mono : MonotoneOn f (Icc 0 T)
  zero : f 0 = 0
  top : f T = T

lemma IsReparam.mapsTo {f : ℝ → ℝ} (hf : IsReparam T f) (hT : 0 ≤ T) :
    MapsTo f (Icc 0 T) (Icc 0 T) := by
  intro s hs
  constructor
  · rw [← hf.zero]; exact hf.mono ⟨le_rfl, hT⟩ hs hs.1
  · rw [← hf.top]; exact hf.mono hs ⟨hT, le_rfl⟩ hs.2

lemma IsReparam.image_eq {f : ℝ → ℝ} (hf : IsReparam T f) (hT : 0 ≤ T) :
    f '' Icc 0 T = Icc 0 T := by
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩; exact hf.mapsTo hT hs
  · have := intermediate_value_Icc hT hf.cont
    rwa [hf.zero, hf.top] at this

/-- Precomposing a parametrization with a reparametrization gives a parametrization. -/
lemma IsParam.comp {ξ : DPath T} {u t f : ℝ → ℝ} (hp : IsParam ξ u t) (hf : IsReparam T f)
    (hT : 0 ≤ T) : IsParam ξ (u ∘ f) (t ∘ f) := by
  obtain ⟨hu, ht, him, hmono⟩ := hp
  refine ⟨hu.comp hf.cont (hf.mapsTo hT), ht.comp hf.cont (hf.mapsTo hT), ?_, ?_⟩
  · rw [← him]; conv_rhs => rw [← hf.image_eq hT]
    rw [image_image]; rfl
  · intro s₁ hs₁ s₂ hs₂ hle
    exact hmono _ (hf.mapsTo hT hs₁) _ (hf.mapsTo hT hs₂) (hf.mono hs₁ hs₂ hle)

lemma supDist_comp_le {f u v : ℝ → ℝ} (hf : MapsTo f (Icc 0 T) (Icc 0 T)) :
    supDist T (u ∘ f) (v ∘ f) ≤ supDist T u v := by
  unfold supDist
  refine iSup₂_le fun s hs => ?_
  exact le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |u s - v s|) (f s) (hf hs)

lemma supDist_triangle (f g k : ℝ → ℝ) :
    supDist T f k ≤ supDist T f g + supDist T g k := by
  unfold supDist
  refine iSup₂_le fun s hs => ?_
  calc ENNReal.ofReal |f s - k s| ≤ ENNReal.ofReal |f s - g s| + ENNReal.ofReal |g s - k s| := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ ≤ _ := add_le_add
        (le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |f s - g s|) s hs)
        (le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |g s - k s|) s hs)

lemma supDist_congr {f f' g g' : ℝ → ℝ} (hf : ∀ s ∈ Icc (0:ℝ) T, f s = f' s)
    (hg : ∀ s ∈ Icc (0:ℝ) T, g s = g' s) : supDist T f g = supDist T f' g' := by
  unfold supDist
  refine iSup_congr fun s => iSup_congr fun hs => ?_
  rw [hf s hs, hg s hs]

lemma supDist_self (f : ℝ → ℝ) : supDist T f f = 0 := by
  unfold supDist; simp

/-- Factorization of any parametrization through a strictly increasing one. -/
lemma factor_through {ζ : DPath T} (hT : 0 < T) {Pu Pt : ℝ → ℝ} (hP : IsParam ζ Pu Pt)
    (hstrict : ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
      graphLT ζ (Pu s₁, Pt s₁) (Pu s₂, Pt s₂))
    {v r : ℝ → ℝ} (hp : IsParam ζ v r) :
    ∃ f : ℝ → ℝ, IsReparam T f ∧ ∀ s ∈ Icc (0:ℝ) T, v s = Pu (f s) ∧ r s = Pt (f s) := by
  have hinj : ∀ σ₁ ∈ Icc (0:ℝ) T, ∀ σ₂ ∈ Icc (0:ℝ) T,
      (Pu σ₁, Pt σ₁) = (Pu σ₂, Pt σ₂) → σ₁ = σ₂ := by
    intro σ₁ h₁ σ₂ h₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hstrict σ₁ h₁ σ₂ h₂ hlt; rw [heq] at this; exact graphLT_irrefl ζ _ this
    · have := hstrict σ₂ h₂ σ₁ h₁ hlt; rw [heq] at this; exact graphLT_irrefl ζ _ this
  -- every point of `p` is hit by `P`
  have hex : ∀ s ∈ Icc (0:ℝ) T, ∃ σ ∈ Icc (0:ℝ) T, (Pu σ, Pt σ) = (v s, r s) := by
    intro s hs
    have : (v s, r s) ∈ extGraph ζ := by rw [← hp.2.2.1]; exact ⟨s, hs, rfl⟩
    rw [← hP.2.2.1] at this
    obtain ⟨σ, hσ, he⟩ := this
    exact ⟨σ, hσ, he⟩
  classical
  let f : ℝ → ℝ := fun s => if hs : s ∈ Icc (0:ℝ) T then (hex s hs).choose else 0
  have hfmem : ∀ s ∈ Icc (0:ℝ) T, f s ∈ Icc (0:ℝ) T := by
    intro s hs; simp only [f, dif_pos hs]; exact (hex s hs).choose_spec.1
  have hfeq : ∀ s ∈ Icc (0:ℝ) T, (Pu (f s), Pt (f s)) = (v s, r s) := by
    intro s hs; simp only [f, dif_pos hs]; exact (hex s hs).choose_spec.2
  have hsurj : ∀ σ ∈ Icc (0:ℝ) T, ∃ s ∈ Icc (0:ℝ) T, f s = σ := by
    intro σ hσ
    have : (Pu σ, Pt σ) ∈ extGraph ζ := by rw [← hP.2.2.1]; exact ⟨σ, hσ, rfl⟩
    rw [← hp.2.2.1] at this
    obtain ⟨s, hs, he⟩ := this
    exact ⟨s, hs, hinj _ (hfmem s hs) _ hσ (by rw [hfeq s hs]; exact he)⟩
  have hmono : MonotoneOn f (Icc 0 T) := by
    intro s₁ hs₁ s₂ hs₂ hle
    by_contra hc
    push Not at hc
    have h1 := hstrict _ (hfmem s₂ hs₂) _ (hfmem s₁ hs₁) hc
    rw [hfeq s₁ hs₁, hfeq s₂ hs₂] at h1
    exact graphLE_not_LT ζ (hp.2.2.2 s₁ hs₁ s₂ hs₂ hle) h1
  have hT0 : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Icc (0:ℝ) T := ⟨hT.le, le_rfl⟩
  have hzero : f 0 = 0 := by
    obtain ⟨s, hs, hfs⟩ := hsurj 0 hT0
    have := hmono hT0 hs hs.1
    exact le_antisymm (hfs ▸ this) (hfmem 0 hT0).1
  have htop : f T = T := by
    obtain ⟨s, hs, hfs⟩ := hsurj T hTT
    have := hmono hs hTT hs.2
    exact le_antisymm (hfmem T hTT).2 (hfs ▸ this)
  -- continuity via the closed embedding `P|[0,T]`
  have hcont : ContinuousOn f (Icc 0 T) := by
    let K := Icc (0:ℝ) T
    let e : K → ℝ × ℝ := fun σ => (Pu σ, Pt σ)
    have he : Continuous e :=
      (hP.1.prodMk hP.2.1).restrict
    have heinj : Function.Injective e := fun a b hab => Subtype.ext (hinj a a.2 b b.2 hab)
    have hemb := he.isClosedEmbedding heinj
    let g : K → K := fun s => ⟨f s, hfmem s s.2⟩
    have hg : Continuous g := by
      rw [hemb.isInducing.continuous_iff]
      have : e ∘ g = fun s : K => (v s, r s) := by
        funext s; exact hfeq s s.2
      rw [this]
      exact (hp.1.prodMk hp.2.1).restrict
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_subtype_val.comp hg
  refine ⟨f, ⟨hcont, hmono, hzero, htop⟩, fun s hs => ?_⟩
  have := hfeq s hs
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.symm⟩

section matching

variable {f f' : ℝ → ℝ}

/-- The matching set at level `y`. -/
def matchSet (T : ℝ) (f f' : ℝ → ℝ) (y : ℝ) : Set ℝ :=
  {s ∈ Icc (max 0 (y - T)) (min T y) | f s ≤ f' (y - s)}

/-- The matching function `μ(y) = sup A_y`. -/
noncomputable def mu (T : ℝ) (f f' : ℝ → ℝ) (y : ℝ) : ℝ := sSup (matchSet T f f' y)

variable (hT : 0 < T) (hf : IsReparam T f) (hf' : IsReparam T f')
include hT hf hf'

lemma lo_mem {y : ℝ} (hy : y ∈ Icc 0 (2 * T)) : max 0 (y - T) ∈ matchSet T f f' y := by
  have hy1 := hy.1; have hy2 := hy.2
  have hmf := hf.mapsTo hT.le
  have hmf' := hf'.mapsTo hT.le
  refine ⟨⟨le_rfl, max_le (le_min hT.le hy.1) (le_min (by linarith) (by linarith))⟩, ?_⟩
  rcases le_total y T with hyT | hyT
  · rw [max_eq_left (by linarith), sub_zero, hf.zero]
    exact (hmf' ⟨hy.1, hyT⟩).1
  · rw [max_eq_right (by linarith), show y - (y - T) = T by ring, hf'.top]
    exact (hmf ⟨by linarith, by linarith [hy.2]⟩).2

lemma mu_mem_Icc {y : ℝ} (hy : y ∈ Icc 0 (2 * T)) :
    mu T f f' y ∈ Icc (max 0 (y - T)) (min T y) := by
  have hne : (matchSet T f f' y).Nonempty := ⟨_, lo_mem hT hf hf' hy⟩
  constructor
  · exact le_csSup ⟨min T y, fun x hx => hx.1.2⟩ (lo_mem hT hf hf' hy)
  · exact csSup_le hne (fun x hx => hx.1.2)

lemma mu_ge {y s : ℝ} (hy : y ∈ Icc 0 (2 * T)) (hs : s ∈ matchSet T f f' y) :
    s ≤ mu T f f' y :=
  le_csSup ⟨min T y, fun x hx => hx.1.2⟩ hs

lemma mu_eq {y : ℝ} (hy : y ∈ Icc 0 (2 * T)) : f (mu T f f' y) = f' (y - mu T f f' y) := by
  have hy1 := hy.1; have hy2 := hy.2
  have hmf := hf.mapsTo hT.le
  have hmf' := hf'.mapsTo hT.le
  set a := max 0 (y - T)
  set b := min T y
  have hab : a ≤ b := max_le (le_min hT.le hy.1) (le_min (by linarith) (by linarith))
  have hsub : ∀ s ∈ Icc a b, s ∈ Icc 0 T ∧ y - s ∈ Icc 0 T := by
    intro s hs
    refine ⟨⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (min_le_left _ _)⟩,
      ⟨by linarith [hs.2, min_le_right T y], by linarith [hs.1, le_max_right 0 (y - T)]⟩⟩
  -- `g s = f' (y - s) - f s` is continuous and antitone on `[a,b]`
  set g : ℝ → ℝ := fun s => f' (y - s) - f s
  have hgc : ContinuousOn g (Icc a b) := by
    apply ContinuousOn.sub
    · exact hf'.cont.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs => (hsub s hs).2)
    · exact hf.cont.mono (fun s hs => (hsub s hs).1)
  have hganti : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s ≤ s' → g s' ≤ g s := by
    intro s hs s' hs' hle
    have h1 := hf.mono (hsub s hs).1 (hsub s' hs').1 hle
    have h2 := hf'.mono (hsub s' hs').2 (hsub s hs).2 (by linarith)
    simp only [g]; linarith
  have hga : 0 ≤ g a := by
    have := (lo_mem hT hf hf' hy).2; simp only [g]; linarith
  have hgb : g b ≤ 0 := by
    simp only [g]
    rcases le_total T y with hTy | hTy
    · rw [show b = T from min_eq_left hTy, hf.top]
      have hyT : y - T ∈ Icc (0:ℝ) T := ⟨by linarith, by linarith⟩
      have := (hmf' hyT).2; linarith
    · rw [show b = y from min_eq_right hTy, sub_self, hf'.zero]
      have := (hmf ⟨hy.1, hTy⟩).1; linarith
  obtain ⟨c, hc, hgc0⟩ := intermediate_value_Icc' hab hgc ⟨hgb, hga⟩
  have hμ := mu_mem_Icc hT hf hf' hy
  have hcmem : c ∈ matchSet T f f' y := ⟨hc, by simp only [g] at hgc0; linarith⟩
  have hcμ := mu_ge hT hf hf' hy hcmem
  -- `μ` belongs to the (closed) matching set
  have hclosed : IsClosed (matchSet T f f' y) := by
    have : matchSet T f f' y = Icc a b ∩ g ⁻¹' (Ici 0) := by
      ext s; simp only [matchSet, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici, g]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    rw [this]; exact hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hμmem : mu T f f' y ∈ matchSet T f f' y :=
    hclosed.csSup_mem ⟨_, lo_mem hT hf hf' hy⟩ ⟨min T y, fun x hx => hx.1.2⟩
  have h1 := hganti c hc _ hμ hcμ
  have h2 := hμmem.2
  simp only [g] at h1 hgc0
  linarith

lemma mu_mono {y y' : ℝ} (hy : y ∈ Icc 0 (2 * T)) (hy' : y' ∈ Icc 0 (2 * T)) (hle : y ≤ y') :
    mu T f f' y ≤ mu T f f' y' := by
  have hμ := mu_mem_Icc hT hf hf' hy
  have hμ' := mu_mem_Icc hT hf hf' hy'
  by_cases hc : y' - T ≤ mu T f f' y
  · apply mu_ge hT hf hf' hy'
    refine ⟨⟨max_le (le_trans (le_max_left _ _) hμ.1) hc,
      le_min (le_trans hμ.2 (min_le_left _ _)) (le_trans hμ.2 (le_trans (min_le_right _ _) hle))⟩, ?_⟩
    have hs : mu T f f' y ∈ Icc 0 T :=
      ⟨le_trans (le_max_left _ _) hμ.1, le_trans hμ.2 (min_le_left _ _)⟩
    rw [mu_eq hT hf hf' hy]
    apply hf'.mono ⟨by linarith [hμ.2, min_le_right T y], by linarith [hμ.1, le_max_right 0 (y - T)]⟩
      ⟨by linarith [hμ.2, min_le_right T y], by linarith⟩ (by linarith)
  · push Not at hc
    linarith [hμ'.1, le_max_right 0 (y' - T)]

lemma mu_lip {y y' : ℝ} (hy : y ∈ Icc 0 (2 * T)) (hy' : y' ∈ Icc 0 (2 * T)) (hle : y ≤ y') :
    mu T f f' y' ≤ mu T f f' y + (y' - y) := by
  have hμ := mu_mem_Icc hT hf hf' hy
  have hμ' := mu_mem_Icc hT hf hf' hy'
  set s := mu T f f' y' - (y' - y)
  by_cases hs0 : s < 0
  · linarith [hμ.1, le_max_left 0 (y - T)]
  push Not at hs0
  have hsT : y - T ≤ s := by linarith [hμ'.1, le_max_right 0 (y' - T)]
  have hsb : s ≤ min T y := le_min (by linarith [hμ'.2, min_le_left T y'])
    (by linarith [hμ'.2, min_le_right T y'])
  have hsmem : s ∈ matchSet T f f' y := by
    refine ⟨⟨max_le hs0 hsT, hsb⟩, ?_⟩
    have hμ'01 : mu T f f' y' ∈ Icc 0 T :=
      ⟨le_trans (le_max_left _ _) hμ'.1, le_trans hμ'.2 (min_le_left _ _)⟩
    have h1 := hf.mono ⟨hs0, le_trans hsb (min_le_left _ _)⟩ hμ'01 (by linarith)
    have h2 := mu_eq hT hf hf' hy'
    have : y - s = y' - mu T f f' y' := by ring
    rw [this]; linarith
  have := mu_ge hT hf hf' hy hsmem
  linarith

/-- Two reparametrizations can be matched by two further reparametrizations. -/
lemma match_reparam :
    ∃ l₁ l₂ : ℝ → ℝ, IsReparam T l₁ ∧ IsReparam T l₂ ∧
      ∀ x ∈ Icc (0:ℝ) T, f (l₁ x) = f' (l₂ x) := by
  have h2 : ∀ x ∈ Icc (0:ℝ) T, 2 * x ∈ Icc 0 (2 * T) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlipabs : ∀ x ∈ Icc (0:ℝ) T, ∀ x' ∈ Icc (0:ℝ) T,
      |mu T f f' (2 * x') - mu T f f' (2 * x)| ≤ 2 * |x' - x| := by
    intro x hx x' hx'
    rcases le_total x x' with hle | hle
    · have a1 := mu_mono hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
      have a2 := mu_lip hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have a1 := mu_mono hT hf hf' (h2 x' hx') (h2 x hx) (by linarith)
      have a2 := mu_lip hT hf hf' (h2 x' hx') (h2 x hx) (by linarith)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hcont : ContinuousOn (fun x => mu T f f' (2 * x)) (Icc 0 T) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun x' hx' hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have := hlipabs x hx x' hx'
    linarith
  have hT0 : (0:ℝ) ∈ Icc 0 (2 * T) := ⟨le_rfl, by linarith⟩
  have h2T : 2 * T ∈ Icc 0 (2 * T) := ⟨by linarith, le_rfl⟩
  have hμ0 : mu T f f' (2 * 0) = 0 := by
    have := mu_mem_Icc hT hf hf' (show 2 * (0:ℝ) ∈ Icc 0 (2 * T) by simpa using hT0)
    have h1 : max 0 (2 * (0:ℝ) - T) = 0 := by rw [max_eq_left]; linarith
    have h2 : min T (2 * (0:ℝ)) = 0 := by rw [min_eq_right] <;> linarith
    rw [h1, h2] at this; exact le_antisymm this.2 this.1
  have hμT : mu T f f' (2 * T) = T := by
    have := mu_mem_Icc hT hf hf' h2T
    have h1 : max 0 (2 * T - T) = T := by rw [max_eq_right] <;> linarith
    have h2 : min T (2 * T) = T := by rw [min_eq_left]; linarith
    rw [h1, h2] at this; exact le_antisymm this.2 this.1
  refine ⟨fun x => mu T f f' (2 * x), fun x => 2 * x - mu T f f' (2 * x), ⟨hcont, ?_, hμ0, hμT⟩,
    ⟨(continuousOn_const.mul continuousOn_id).sub hcont, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx x' hx' hle
    exact mu_mono hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
  · intro x hx x' hx' hle
    have := mu_lip hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
    linarith
  · show 2 * 0 - mu T f f' (2 * 0) = 0
    rw [hμ0]; ring
  · show 2 * T - mu T f f' (2 * T) = T
    rw [hμT]; ring
  · intro x hx
    exact mu_eq hT hf hf' (h2 x hx)

end matching

lemma dM1_le_of_param {ξ ζ : DPath T} {u t v r : ℝ → ℝ} (hp : IsParam ξ u t) (hq : IsParam ζ v r) :
    dM1 ξ ζ ≤ supDist T u v + supDist T t r := by
  unfold dM1
  exact iInf_le_of_le u <| iInf_le_of_le t <| iInf_le_of_le v <| iInf_le_of_le r <|
    iInf_le_of_le hp <| iInf_le_of_le hq le_rfl

/-- `d(ξ,ξ) = 0` as soon as `ξ` has a parametrization. -/
lemma dM1_self_of_param {ξ : DPath T} {u t : ℝ → ℝ} (hp : IsParam ξ u t) : dM1 ξ ξ = 0 :=
  le_antisymm (by simpa [supDist_self] using dM1_le_of_param hp hp) (zero_le)

/-- The triangle inequality, as soon as the middle path has a strictly increasing
parametrization. -/
lemma dM1_triangle_of_strict (hT : 0 < T) {ξ ζ η : DPath T} {Pu Pt : ℝ → ℝ}
    (hP : IsParam ζ Pu Pt)
    (hstrict : ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
      graphLT ζ (Pu s₁, Pt s₁) (Pu s₂, Pt s₂)) :
    dM1 ξ η ≤ dM1 ξ ζ + dM1 ζ η := by
  have core : ∀ u1 t1 v1 r1 v2 r2 w2 q2 : ℝ → ℝ, IsParam ξ u1 t1 → IsParam ζ v1 r1 →
      IsParam ζ v2 r2 → IsParam η w2 q2 →
      dM1 ξ η ≤ (supDist T u1 v1 + supDist T t1 r1) + (supDist T v2 w2 + supDist T r2 q2) := by
    intro u1 t1 v1 r1 v2 r2 w2 q2 hp1 hq1 hq2 hp2
    obtain ⟨f1, hf1, hf1e⟩ := factor_through hT hP hstrict hq1
    obtain ⟨f2, hf2, hf2e⟩ := factor_through hT hP hstrict hq2
    obtain ⟨l1, l2, hl1, hl2, hl⟩ := match_reparam hT hf1 hf2
    have hm1 := hl1.mapsTo hT.le
    have hm2 := hl2.mapsTo hT.le
    have hv : ∀ x ∈ Icc (0:ℝ) T, (v1 ∘ l1) x = (v2 ∘ l2) x := by
      intro x hx
      simp only [Function.comp]
      rw [(hf1e _ (hm1 hx)).1, (hf2e _ (hm2 hx)).1, hl x hx]
    have hr : ∀ x ∈ Icc (0:ℝ) T, (r1 ∘ l1) x = (r2 ∘ l2) x := by
      intro x hx
      simp only [Function.comp]
      rw [(hf1e _ (hm1 hx)).2, (hf2e _ (hm2 hx)).2, hl x hx]
    have hcomp := dM1_le_of_param (hp1.comp hl1 hT.le) (hp2.comp hl2 hT.le)
    have e1 : supDist T (u1 ∘ l1) (w2 ∘ l2) ≤ supDist T u1 v1 + supDist T v2 w2 := by
      calc supDist T (u1 ∘ l1) (w2 ∘ l2)
          ≤ supDist T (u1 ∘ l1) (v1 ∘ l1) + supDist T (v1 ∘ l1) (w2 ∘ l2) := supDist_triangle _ _ _
        _ = supDist T (u1 ∘ l1) (v1 ∘ l1) + supDist T (v2 ∘ l2) (w2 ∘ l2) := by
            rw [supDist_congr hv (fun _ _ => rfl)]
        _ ≤ _ := add_le_add (supDist_comp_le hm1) (supDist_comp_le hm2)
    have e2 : supDist T (t1 ∘ l1) (q2 ∘ l2) ≤ supDist T t1 r1 + supDist T r2 q2 := by
      calc supDist T (t1 ∘ l1) (q2 ∘ l2)
          ≤ supDist T (t1 ∘ l1) (r1 ∘ l1) + supDist T (r1 ∘ l1) (q2 ∘ l2) := supDist_triangle _ _ _
        _ = supDist T (t1 ∘ l1) (r1 ∘ l1) + supDist T (r2 ∘ l2) (q2 ∘ l2) := by
            rw [supDist_congr hr (fun _ _ => rfl)]
        _ ≤ _ := add_le_add (supDist_comp_le hm1) (supDist_comp_le hm2)
    calc dM1 ξ η ≤ _ := hcomp
      _ ≤ (supDist T u1 v1 + supDist T v2 w2) + (supDist T t1 r1 + supDist T r2 q2) :=
          add_le_add e1 e2
      _ = _ := by ring
  unfold dM1
  simp only [ENNReal.iInf_add, ENNReal.add_iInf, le_iInf_iff]
  intro v2 r2 w2 q2 hq2 hp2 u1 t1 v1 r1 hp1 hq1
  have := core u1 t1 v1 r1 v2 r2 w2 q2 hp1 hq1 hq2 hp2
  unfold dM1 at this
  exact this

end ReflectedRWLDP.SamplePath

end Sec_ParamTri

section Sec_ParamExist

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

/-- Small jumps near any time. -/
lemma jump_small_near (ξ : DPath T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc (0:ℝ) T, s ≠ t → |s - t| < δ → |jump ξ s| < ε := by
  obtain ⟨δr, hδr, hR⟩ := GoodClock.right_ctrl ξ ht (by positivity : (0:ℝ) < ε / 3)
  obtain ⟨δl, hδl, hL⟩ := GoodClock.left_ctrl ξ ht (by positivity : (0:ℝ) < ε / 3)
  refine ⟨min δr δl, lt_min hδr hδl, fun s hs hne hd => ?_⟩
  have hd1 : |s - t| < δr := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : |s - t| < δl := lt_of_lt_of_le hd (min_le_right _ _)
  rw [abs_lt] at hd1 hd2
  unfold jump
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨h1, h2⟩ := hL s ⟨hs.1, hlt⟩ (by linarith)
    calc |ξ s - leftLim0 ξ s| ≤ |ξ s - leftLim0 ξ t| + |leftLim0 ξ s - leftLim0 ξ t| := by
          rw [abs_sub_comm (leftLim0 ξ s)]; exact abs_sub_le _ _ _
      _ < ε := by linarith
  · obtain ⟨h1, h2⟩ := hR s ⟨hgt, hs.2⟩ (by linarith)
    calc |ξ s - leftLim0 ξ s| ≤ |ξ s - ξ t| + |leftLim0 ξ s - ξ t| := by
          rw [abs_sub_comm (leftLim0 ξ s)]; exact abs_sub_le _ _ _
      _ < ε := by linarith

lemma countable_bigJumps (ξ : DPath T) {ε : ℝ} (hε : 0 < ε) :
    {t ∈ Icc (0:ℝ) T | ε ≤ |jump ξ t|}.Countable := by
  set S := {t ∈ Icc (0:ℝ) T | ε ≤ |jump ξ t|}
  have hδ : ∀ t ∈ S, ∃ δ > 0, ∀ s ∈ Icc (0:ℝ) T, s ≠ t → |s - t| < δ → |jump ξ s| < ε :=
    fun t ht => jump_small_near ξ ht.1 hε
  choose! δ hδpos hδprop using hδ
  have hq : ∀ t ∈ S, ∃ q : ℚ, t - δ t < q ∧ (q : ℝ) < t := by
    intro t ht
    exact exists_rat_btwn (by linarith [hδpos t ht])
  choose! q hq1 using hq
  refine MapsTo.countable_of_injOn (mapsTo_univ q S) ?_ countable_univ
  intro t ht t' ht' heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hq1 t ht
    have h2 := hq1 t' ht'
    rw [heq] at h1
    have := hδprop t' ht' t ht.1 hne (by rw [abs_lt]; constructor <;> linarith [h1.2, h2.1])
    linarith [ht.2]
  · have h1 := hq1 t ht
    have h2 := hq1 t' ht'
    rw [heq] at h1
    have := hδprop t ht t' ht'.1 (Ne.symm hne) (by rw [abs_lt]; constructor <;> linarith [h1.1, h2.2])
    linarith [ht'.2]

lemma countable_jumps (ξ : DPath T) : {t ∈ Icc (0:ℝ) T | jump ξ t ≠ 0}.Countable := by
  have : {t ∈ Icc (0:ℝ) T | jump ξ t ≠ 0} =
      ⋃ n : ℕ, {t ∈ Icc (0:ℝ) T | 1 / ((n:ℝ) + 1) ≤ |jump ξ t|} := by
    ext t
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨ht, hj⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hj)
      exact ⟨n, ht, hn.le⟩
    · rintro ⟨n, ht, hn⟩
      refine ⟨ht, fun hj => ?_⟩
      rw [hj, abs_zero] at hn
      have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      linarith
  rw [this]
  exact countable_iUnion fun n => countable_bigJumps ξ (by positivity)

/-- Summable positive weights on the jump set. -/
lemma exists_weight (ξ : DPath T) :
    ∃ w : ℝ → ℝ, Summable w ∧ (∀ t, 0 ≤ w t) ∧
      ∀ t, (0 < w t ↔ t ∈ Icc (0:ℝ) T ∧ jump ξ t ≠ 0) := by
  set J := {t ∈ Icc (0:ℝ) T | jump ξ t ≠ 0}
  have hJ := countable_jumps ξ
  letI : Encodable J := hJ.toEncodable
  classical
  let w0 : ℝ → ℝ := fun t => if h : t ∈ J then (1 / 2 : ℝ) ^ (Encodable.encode (⟨t, h⟩ : J)) else 0
  refine ⟨J.indicator w0, ?_, ?_, ?_⟩
  · rw [← summable_subtype_iff_indicator]
    have : (w0 ∘ Subtype.val : J → ℝ) = fun j : J => (1 / 2 : ℝ) ^ (Encodable.encode j) := by
      funext j; simp only [Function.comp, w0, dif_pos j.2]
    rw [this]
    exact summable_geometric_two.comp_injective Encodable.encode_injective
  · intro t
    by_cases h : t ∈ J
    · rw [indicator_of_mem h]; simp only [w0, dif_pos h]; positivity
    · rw [indicator_of_notMem h]
  · intro t
    by_cases h : t ∈ J
    · rw [indicator_of_mem h]; simp only [w0, dif_pos h]
      exact ⟨fun _ => h, fun _ => by positivity⟩
    · rw [indicator_of_notMem h]
      exact ⟨fun h' => absurd h' (lt_irrefl 0), fun h' => absurd h' h⟩

/-- The weighted clock `G(t) = t + ∑_{j ≤ t} w(j)`. -/
noncomputable def wClock (w : ℝ → ℝ) (t : ℝ) : ℝ := t + ∑' j, (Iic t).indicator w j

/-- Its left limit `G(t-) = t + ∑_{j < t} w(j)`. -/
noncomputable def wClockLeft (w : ℝ → ℝ) (t : ℝ) : ℝ := t + ∑' j, (Iio t).indicator w j

lemma goodClock_of_weight (ξ : DPath T) (hT : 0 < T) {w : ℝ → ℝ} (hw : Summable w)
    (hw0 : ∀ t, 0 ≤ w t) (hwpos : ∀ t, (0 < w t ↔ t ∈ Icc (0:ℝ) T ∧ jump ξ t ≠ 0)) :
    GoodClock ξ (wClock w) (wClockLeft w) := by
  have hsum : ∀ A : Set ℝ, Summable (A.indicator w) := fun A => hw.indicator A
  have hind0 : ∀ A : Set ℝ, ∀ j, 0 ≤ A.indicator w j := fun A j => indicator_nonneg (fun j _ => hw0 j) j
  have hmonoind : ∀ A B : Set ℝ, A ⊆ B → ∑' j, A.indicator w j ≤ ∑' j, B.indicator w j :=
    fun A B hAB => (hsum A).tsum_le_tsum (fun j => indicator_le_indicator_of_subset hAB
      (fun j => hw0 j) j) (hsum B)
  have hbound : ∀ A : Set ℝ, ∀ j, ‖A.indicator w j‖ ≤ w j := by
    intro A j
    rw [Real.norm_eq_abs, abs_of_nonneg (hind0 A j)]
    exact indicator_le_self' (fun j _ => hw0 j) j
  -- right-continuity of the sum
  have hrc : ∀ t, Tendsto (fun s => ∑' j, (Iic s).indicator w j) (𝓝[Ici t] t)
      (𝓝 (∑' j, (Iic t).indicator w j)) := by
    intro t
    refine tendsto_tsum_of_dominated_convergence hw (fun k => ?_)
      (Eventually.of_forall fun s k => hbound _ k)
    rcases le_or_gt k t with hkt | hkt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_mem (show k ∈ Iic t from hkt),
        indicator_of_mem (show k ∈ Iic s from le_trans hkt hs)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hkt)] with s hs
      rw [indicator_of_notMem (fun h => (not_le.mpr hkt) (mem_Iic.mp h)),
        indicator_of_notMem (fun h => (not_le.mpr hs) (mem_Iic.mp h))]
  have hlc : ∀ t, Tendsto (fun s => ∑' j, (Iic s).indicator w j) (𝓝[<] t)
      (𝓝 (∑' j, (Iio t).indicator w j)) := by
    intro t
    refine tendsto_tsum_of_dominated_convergence hw (fun k => ?_)
      (Eventually.of_forall fun s k => hbound _ k)
    rcases lt_or_ge k t with hkt | hkt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hkt] with s hs
      rw [indicator_of_mem (show k ∈ Iio t from hkt),
        indicator_of_mem (show k ∈ Iic s from hs.1.le)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_notMem (fun h => (not_lt.mpr hkt) (mem_Iio.mp h)),
        indicator_of_notMem (fun h => (not_le.mpr (lt_of_lt_of_le hs hkt)) (mem_Iic.mp h))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Gm0
    unfold wClockLeft
    rw [zero_add]
    have : ∀ j, (Iio (0:ℝ)).indicator w j = 0 := by
      intro j
      by_cases hj : j < 0
      · rw [indicator_of_mem (mem_Iio.mpr hj)]
        by_contra hne
        have := (hwpos j).mp (lt_of_le_of_ne (hw0 j) (Ne.symm hne))
        linarith [this.1.1]
      · rw [indicator_of_notMem (fun h => hj (mem_Iio.mp h))]
    simp [this]
  · -- G0
    unfold wClock; rw [zero_add]; exact tsum_nonneg (hind0 _)
  · -- grow
    intro s hs t ht hst
    unfold wClock
    have := hmonoind (Iic s) (Iic t) (Iic_subset_Iic.mpr hst)
    linarith
  · -- rc
    intro t ht
    unfold wClock
    exact (continuousWithinAt_id).add (hrc t)
  · -- Gm_ge
    intro t ht s hs
    unfold wClock wClockLeft
    have := hmonoind (Iic s) (Iio t) (Iic_subset_Iio.mpr hs.2)
    linarith [hs.2]
  · -- Gm_approx
    intro t ht ε hε
    have hlim : Tendsto (wClock w) (𝓝[<] t) (𝓝 (wClockLeft w t)) := by
      unfold wClock wClockLeft
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).add (hlc t)
    have hev : ∀ᶠ s in 𝓝[<] t, wClockLeft w t - ε < wClock w s ∧ s ∈ Ico 0 t := by
      refine (hlim.eventually (lt_mem_nhds (by linarith))).and ?_
      filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
      exact ⟨hs.1.le, hs.2⟩
    obtain ⟨s, hs1, hs2⟩ := hev.exists
    exact ⟨s, hs2, hs1⟩
  · -- jump_iff
    intro t ht
    have hsplit : ∀ j, (Iic t).indicator w j = (Iio t).indicator w j + (if j = t then w t else 0) := by
      intro j
      rcases lt_trichotomy j t with hjt | hjt | hjt
      · rw [indicator_of_mem (show j ∈ Iic t from hjt.le), indicator_of_mem (show j ∈ Iio t from hjt),
          if_neg hjt.ne, add_zero]
      · subst hjt
        rw [indicator_of_mem (mem_Iic.mpr le_rfl),
          indicator_of_notMem (fun h => lt_irrefl j (mem_Iio.mp h)), if_pos rfl, zero_add]
      · rw [indicator_of_notMem (fun h => (not_le.mpr hjt) (mem_Iic.mp h)),
          indicator_of_notMem (fun h => (not_lt.mpr hjt.le) (mem_Iio.mp h)), if_neg hjt.ne', add_zero]
    have hsumeq : ∑' j, (Iic t).indicator w j = ∑' j, (Iio t).indicator w j + w t := by
      rw [tsum_congr hsplit, (hsum _).tsum_add (summable_of_ne_finset_zero (s := {t})
        (fun j hj => by rw [Finset.mem_singleton] at hj; rw [if_neg hj])), tsum_ite_eq]
    unfold wClock wClockLeft
    rw [hsumeq]
    constructor
    · intro h; have := (hwpos t).mp (by linarith); exact this.2
    · intro h; have := (hwpos t).mpr ⟨ht, h⟩; linarith

/-- Every path of `𝔻[0,T]` has a strictly increasing parametrization. -/
lemma exists_strict_param (ξ : DPath T) (hT : 0 < T) :
    ∃ Pu Pt : ℝ → ℝ, IsParam ξ Pu Pt ∧
      ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
        graphLT ξ (Pu s₁, Pt s₁) (Pu s₂, Pt s₂) := by
  obtain ⟨w, hw, hw0, hwpos⟩ := exists_weight ξ
  exact ⟨_, _, GoodClock.clock_param (goodClock_of_weight ξ hT hw hw0 hwpos) hT⟩

theorem dM1_pseudoMetric' (T : ℝ) (hT : 0 < T) :
    (∀ ξ : DPath T, dM1 ξ ξ = 0) ∧
      ∀ ξ ζ η : DPath T, dM1 ξ η ≤ dM1 ξ ζ + dM1 ζ η := by
  refine ⟨fun ξ => ?_, fun ξ ζ η => ?_⟩
  · obtain ⟨Pu, Pt, hP, -⟩ := exists_strict_param ξ hT
    exact dM1_self_of_param hP
  · obtain ⟨Pu, Pt, hP, hs⟩ := exists_strict_param ζ hT
    exact dM1_triangle_of_strict hT hP hs

end ReflectedRWLDP.SamplePath

end Sec_ParamExist

section Sec_MonoGrid

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

lemma leftLim0_mono_bounds (ξ : DPath T) (hmono : MonotoneOn ξ (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) T) :
    (∀ s ∈ Ico (0:ℝ) t, ξ s ≤ leftLim0 ξ t) ∧ leftLim0 ξ t ≤ ξ t ∧
      Tendsto ξ (𝓝[<] t) (𝓝 (leftLim0 ξ t)) := by
  obtain ⟨l, hl⟩ := ξ.2.2.1 t ht
  have hL : leftLim0 ξ t = l := by
    unfold leftLim0; rw [if_neg (ne_of_gt ht.1)]; exact leftLim_eq_of_tendsto hl
  rw [hL]
  refine ⟨fun s hs => ?_, ?_, hl⟩
  · apply ge_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsLT hs.2] with r hr
    exact hmono ⟨hs.1, by linarith [hs.2, ht.2]⟩ ⟨by linarith [hs.1, hr.1], by linarith [hr.2, ht.2]⟩
      hr.1.le
  · apply le_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsLT ht.1] with r hr
    exact hmono ⟨hr.1.le, by linarith [hr.2, ht.2]⟩ ⟨ht.1.le, ht.2⟩ hr.2.le

/-- The clock `G(t) = t + ξ(t)` of a nondecreasing path with `ξ(0) ≥ 0`. -/
lemma goodClock_mono (ξ : DPath T) (hmono : MonotoneOn ξ (Icc 0 T)) (h0 : 0 ≤ ξ 0) :
    GoodClock ξ (fun t => t + ξ t) (fun t => t + leftLim0 ξ t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [leftLim0]
  · simpa using h0
  · intro s hs t ht hst
    have := hmono hs ht hst
    linarith
  · intro t ht
    exact (continuousWithinAt_id).add (ξ.2.1 t ht)
  · intro t ht s hs
    have := (leftLim0_mono_bounds ξ hmono ht).1 s hs
    linarith [hs.2]
  · intro t ht ε hε
    have hlim := (leftLim0_mono_bounds ξ hmono ht).2.2
    have hev : ∀ᶠ s in 𝓝[<] t, leftLim0 ξ t - ε / 2 < ξ s ∧ s ∈ Ioo (max 0 (t - ε / 2)) t := by
      refine (hlim.eventually (lt_mem_nhds (by linarith))).and ?_
      exact Ioo_mem_nhdsLT (max_lt ht.1 (by linarith))
    obtain ⟨s, hs1, hs2⟩ := hev.exists
    refine ⟨s, ⟨le_trans (le_max_left _ _) hs2.1.le, hs2.2⟩, ?_⟩
    linarith [le_max_right 0 (t - ε / 2), hs2.1]
  · intro t ht
    have hle : leftLim0 ξ t ≤ ξ t := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; simpa [leftLim0] using h0
      · exact (leftLim0_mono_bounds ξ hmono ⟨h, ht.2⟩).2.1
    simp only [jump]
    constructor
    · intro h; intro h'; linarith
    · intro h
      rcases eq_or_lt_of_le hle with h' | h'
      · exact absurd (by linarith) h
      · linarith

/-- For the monotone clock, the space and time coordinates add up to the clock value. -/
lemma mono_uP_add_tau (ξ : DPath T) (hT : 0 ≤ T) (hmono : MonotoneOn ξ (Icc 0 T))
    (h0 : 0 ≤ ξ 0) {σ : ℝ} (hσ : σ ∈ Icc 0 (T + ξ T)) :
    GoodClock.uP ξ (fun t => t + ξ t) (fun t => t + leftLim0 ξ t) σ +
      GoodClock.tau T (fun t => t + ξ t) σ = σ := by
  have h := goodClock_mono ξ hmono h0
  set τ := GoodClock.tau T (fun t => t + ξ t) σ
  have h1 : τ + leftLim0 ξ τ ≤ σ := GoodClock.Gm_tau_le h hT hσ.1 hσ.2
  have h2 : σ ≤ τ + ξ τ := GoodClock.le_G_tau h hT hσ.2
  unfold GoodClock.uP GoodClock.frac jump
  rw [← show τ = GoodClock.tau T (fun t => t + ξ t) σ from rfl]
  simp only
  rcases eq_or_ne (ξ τ - leftLim0 ξ τ) 0 with h3 | h3
  · have : (τ + ξ τ - (τ + leftLim0 ξ τ)) = 0 := by linarith
    rw [this, div_zero, zero_mul]
    linarith
  · have : (τ + ξ τ - (τ + leftLim0 ξ τ)) = ξ τ - leftLim0 ξ τ := by ring
    rw [this, div_mul_cancel₀ _ h3]
    ring

/-- Two nondecreasing paths that agree at `0` and, to the right of every time `t`, at some time
within distance `h`, are within `M₁′` distance `2h`. -/
theorem dM1_le_of_grid (ξ ζ : DPath T) (hT : 0 < T) (hξm : MonotoneOn ξ (Icc 0 T))
    (hζm : MonotoneOn ζ (Icc 0 T)) (hξ0 : 0 ≤ ξ 0) (hζ0 : 0 ≤ ζ 0) {h : ℝ} (hh : 0 ≤ h)
    (h00 : ξ 0 = ζ 0)
    (hbr : ∀ t ∈ Ioc (0:ℝ) T, ∃ b ∈ Icc t T, b ≤ t + h ∧ ξ b = ζ b) :
    dM1 ξ ζ ≤ ENNReal.ofReal (2 * h) := by
  set Gξ : ℝ → ℝ := fun t => t + ξ t
  set Gζ : ℝ → ℝ := fun t => t + ζ t
  have cξ := goodClock_mono ξ hξm hξ0
  have cζ := goodClock_mono ζ hζm hζ0
  have hTT : ξ T = ζ T := by
    obtain ⟨b, hb, -, hbe⟩ := hbr T ⟨hT, le_rfl⟩
    rwa [le_antisymm hb.2 hb.1] at hbe
  have hGT : Gξ T = Gζ T := by simp only [Gξ, Gζ, hTT]
  -- comparison of the two time changes
  have key : ∀ (α β : DPath T), MonotoneOn α (Icc 0 T) → MonotoneOn β (Icc 0 T) → 0 ≤ α 0 →
      0 ≤ β 0 → α 0 = β 0 → (∀ t ∈ Ioc (0:ℝ) T, ∃ b ∈ Icc t T, b ≤ t + h ∧ α b = β b) →
      ∀ σ ∈ Icc 0 (T + α T),
        GoodClock.tau T (fun t => t + β t) σ ≤ GoodClock.tau T (fun t => t + α t) σ + h := by
    intro α β hαm hβm hα0 hβ0 hab0 hbrab σ hσ
    have cα := goodClock_mono α hαm hα0
    have cβ := goodClock_mono β hβm hβ0
    set t := GoodClock.tau T (fun t => t + α t) σ
    have htmem : t ∈ Icc 0 T := GoodClock.tau_mem cα hT.le hσ.2
    have hσt : σ ≤ t + α t := GoodClock.le_G_tau cα hT.le hσ.2
    rcases eq_or_lt_of_le htmem.1 with h0 | hpos
    · have : σ ≤ 0 + β 0 := by rw [← hab0]; rw [← h0] at hσt; exact hσt
      have := GoodClock.tau_le cβ hT.le ⟨le_rfl, hT.le⟩ this
      rw [← h0]; linarith
    · obtain ⟨b, hb, hbt, hbe⟩ := hbrab t ⟨hpos, htmem.2⟩
      have h1 : σ ≤ b + β b := by
        have := GoodClock.G_mono cα htmem ⟨by linarith [hb.1], hb.2⟩ hb.1
        rw [← hbe]; linarith
      have := GoodClock.tau_le cβ hT.le ⟨by linarith [hb.1], hb.2⟩ h1
      linarith
  have hbr' : ∀ t ∈ Ioc (0:ℝ) T, ∃ b ∈ Icc t T, b ≤ t + h ∧ ζ b = ξ b := by
    intro t ht; obtain ⟨b, hb, h1, h2⟩ := hbr t ht; exact ⟨b, hb, h1, h2.symm⟩
  have hτ : ∀ σ ∈ Icc 0 (T + ξ T),
      |GoodClock.tau T Gξ σ - GoodClock.tau T Gζ σ| ≤ h := by
    intro σ hσ
    have e1 := key ξ ζ hξm hζm hξ0 hζ0 h00 hbr σ hσ
    have e2 := key ζ ξ hζm hξm hζ0 hξ0 h00.symm hbr' σ (by rw [← hTT]; exact hσ)
    rw [abs_le]; constructor <;> linarith
  -- the two clock parametrizations
  obtain ⟨pξ, -⟩ := GoodClock.clock_param cξ hT
  obtain ⟨pζ, -⟩ := GoodClock.clock_param cζ hT
  have hc : 0 < (T + ξ T) / T :=
    div_pos (by linarith [hξm ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le]) hT
  have hσmem : ∀ s ∈ Icc (0:ℝ) T, s * ((T + ξ T) / T) ∈ Icc 0 (T + ξ T) := by
    intro s hs
    refine ⟨mul_nonneg hs.1 hc.le, ?_⟩
    calc s * ((T + ξ T) / T) ≤ T * ((T + ξ T) / T) := mul_le_mul_of_nonneg_right hs.2 hc.le
      _ = T + ξ T := by field_simp
  have hle := dM1_le_of_param pξ pζ
  refine le_trans hle ?_
  rw [two_mul, ENNReal.ofReal_add hh hh]
  apply add_le_add
  · unfold supDist
    refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
    simp only [GoodClock.Pu]
    rw [← hTT]
    have a1 := mono_uP_add_tau ξ hT.le hξm hξ0 (hσmem s hs)
    have a2 := mono_uP_add_tau ζ hT.le hζm hζ0 (show s * ((T + ξ T) / T) ∈ Icc 0 (T + ζ T) by
      rw [← hTT]; exact hσmem s hs)
    have a3 := hτ _ (hσmem s hs)
    rw [abs_le] at a3 ⊢
    constructor <;> linarith [a3.1, a3.2]
  · unfold supDist
    refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
    simp only [GoodClock.Pt]
    rw [← hTT]
    exact hτ _ (hσmem s hs)

end ReflectedRWLDP.SamplePath

end Sec_MonoGrid

section Sec_ChainProb

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

lemma integrable_exp_of_expMoment {P : Measure Ω} {V : Ω → ℝ} (hV : Measurable V) {θ : ℝ}
    (h : expMoment P V θ < ⊤) : Integrable (fun ω => Real.exp (θ * V ω)) P := by
  refine ⟨(measurable_exp.comp (hV.const_mul θ)).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have : ∀ ω, ‖Real.exp (θ * V ω)‖ₑ = ENNReal.ofReal (Real.exp (θ * V ω)) := fun ω =>
    Real.enorm_of_nonneg (Real.exp_pos _).le
  simp_rw [this]
  exact h

/-- Under the standing assumptions there is `θ > 0` with `E e^{θ U} < 1`. -/
lemma exists_mgf_lt_one {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ∃ θ > 0, Integrable (fun ω => Real.exp (θ * U 0 ω)) P ∧ mgf (U 0) P θ < 1 := by
  haveI := h.isProbability
  obtain ⟨hm, hp⟩ := h.assumption_2_1
  -- a positive exponent with finite moment
  obtain ⟨θ0, hθ0⟩ : ∃ θ0 : ℝ, 0 < θ0 ∧ expMoment P (U 0) θ0 < ⊤ := by
    unfold thetaPlus at hp
    obtain ⟨θ, hθ⟩ := lt_iSup_iff.mp hp
    obtain ⟨hfin, hθ'⟩ := lt_iSup_iff.mp hθ
    exact ⟨θ, by exact_mod_cast hθ', hfin⟩
  obtain ⟨θ1, hθ1⟩ : ∃ θ1 : ℝ, θ1 < 0 ∧ expMoment P (U 0) θ1 < ⊤ := by
    unfold thetaMinus at hm
    obtain ⟨θ, hθ⟩ := iInf_lt_iff.mp hm
    obtain ⟨hfin, hθ'⟩ := iInf_lt_iff.mp hθ
    exact ⟨θ, by exact_mod_cast hθ', hfin⟩
  have hU := h.measurable 0
  have hi0 := integrable_exp_of_expMoment hU hθ0.2
  have hi1 := integrable_exp_of_expMoment hU hθ1.2
  have hsub : Icc θ1 θ0 ⊆ integrableExpSet (U 0) P := by
    intro t ht
    exact (convex_integrableExpSet (X := U 0) (μ := P)).segment_subset hi1 hi0
      (by rw [segment_eq_Icc (by linarith [hθ0.1, hθ1.1])]; exact ht)
  have hint : (0:ℝ) ∈ interior (integrableExpSet (U 0) P) :=
    mem_interior.mpr ⟨Ioo θ1 θ0, fun t ht => hsub (Ioo_subset_Icc_self ht), isOpen_Ioo,
      ⟨hθ1.1, hθ0.1⟩⟩
  have hd : HasDerivAt (mgf (U 0) P) (∫ ω, U 0 ω ∂P) 0 := by
    have := hasDerivAt_mgf hint
    simpa using this
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hev : ∀ᶠ θ in 𝓝[>] (0:ℝ), slope (mgf (U 0) P) 0 θ < 0 ∧ θ ∈ Ioo 0 θ0 := by
    refine ((hd.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))).eventually
      (gt_mem_nhds h.mean_neg)).and (Ioo_mem_nhdsGT hθ0.1)
  obtain ⟨θ, hs, hθ⟩ := hev.exists
  refine ⟨θ, hθ.1, hsub ⟨by linarith [hθ1.1, hθ.1], hθ.2.le⟩, ?_⟩
  rw [slope_def_field, sub_zero, mgf_zero] at hs
  have := (div_neg_iff.mp hs)
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith [hθ.1]
  · linarith

/-- Chernoff bound for a block of `m` consecutive increments. -/
lemma exists_rho {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ a m : ℕ,
      P {ω | 0 < ∑ i ∈ Finset.range m, U (a + i) ω} ≤ ENNReal.ofReal (ρ ^ m) := by
  haveI := h.isProbability
  obtain ⟨θ, hθ, hint, hlt⟩ := exists_mgf_lt_one h
  refine ⟨mgf (U 0) P θ, mgf_pos hint, hlt, fun a m => ?_⟩
  set s : Finset ℕ := (Finset.range m).map ⟨(a + ·), add_right_injective a⟩
  have hsum : ∀ ω, ∑ i ∈ Finset.range m, U (a + i) ω = (∑ j ∈ s, U j) ω := by
    intro ω
    simp [s, Finset.sum_apply, Finset.sum_map]
  have hintU : ∀ i, Integrable (fun ω => Real.exp (θ * U i ω)) P := by
    intro i
    have hid := h.identDistrib i
    have hcomp := hid.comp (measurable_exp.comp (measurable_const_mul θ))
    exact (hcomp.integrable_iff).mpr hint
  have hmgf : ∀ i, mgf (U i) P θ = mgf (U 0) P θ := fun i =>
    by rw [mgf_congr_identDistrib (h.identDistrib i)]
  calc P {ω | 0 < ∑ i ∈ Finset.range m, U (a + i) ω}
      ≤ P {ω | 0 ≤ (∑ j ∈ s, U j) ω} := by
        apply measure_mono
        intro ω hω
        simp only [mem_setOf_eq] at hω ⊢
        rw [← hsum]; exact hω.le
    _ = ENNReal.ofReal (P.real {ω | 0 ≤ (∑ j ∈ s, U j) ω}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (Real.exp (-θ * 0) * mgf (∑ j ∈ s, U j) P θ) := by
        apply ENNReal.ofReal_le_ofReal
        exact measure_ge_le_exp_mul_mgf 0 hθ.le
          (h.indep.integrable_exp_mul_sum h.measurable (fun i _ => hintU i))
    _ = ENNReal.ofReal (mgf (U 0) P θ ^ m) := by
        rw [mul_zero, Real.exp_zero, one_mul, h.indep.mgf_sum h.measurable s]
        simp only [s, Finset.prod_map, hmgf, Finset.prod_const, Finset.card_map, Finset.card_range]

/-- The chain started at `0` is nonnegative. -/
lemma chain_nonneg (U : ℕ → Ω → ℝ) (ω : Ω) (k : ℕ) : 0 ≤ chain U ω k := by
  cases k with
  | zero => simp [chain, lindley]
  | succ k => simp only [chain, lindley]; exact le_max_right _ _

lemma chain_succ (U : ℕ → Ω → ℝ) (ω : Ω) (k : ℕ) :
    chain U ω (k + 1) = max (chain U ω k + U k ω) 0 := rfl

/-- After a zero, as long as the chain stays positive it equals the partial sums. -/
lemma chain_run (U : ℕ → Ω → ℝ) (ω : Ω) {a : ℕ} (ha : chain U ω a = 0) :
    ∀ m : ℕ, (∀ j, 1 ≤ j → j ≤ m → 0 < chain U ω (a + j)) →
      chain U ω (a + m) = ∑ i ∈ Finset.range m, U (a + i) ω := by
  intro m
  induction m with
  | zero => intro _; simp [ha]
  | succ m ih =>
    intro hpos
    have ih' := ih (fun j h1 h2 => hpos j h1 (by omega))
    have hp := hpos (m + 1) (by omega) le_rfl
    rw [show a + (m + 1) = (a + m) + 1 by ring, chain_succ] at hp ⊢
    rw [Finset.sum_range_succ, ← ih']
    rcases le_total (chain U ω (a + m) + U (a + m) ω) 0 with hle | hle
    · rw [max_eq_right hle] at hp; exact absurd hp (lt_irrefl 0)
    · rw [max_eq_left hle]

end ReflectedRWLDP.SamplePath

end Sec_ChainProb

section Sec_Renewal

open Set Filter
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable (x : ℕ → ℝ)

lemma retTime_succ_le_iff (j k : ℕ) :
    retTime x (j + 1) ≤ (k : ℕ∞) ↔ ∃ m : ℕ, m ≤ k ∧ retTime x j < (m : ℕ∞) ∧ x m = 0 := by
  have hk : (k : ℕ∞) ≠ ⊤ := ENat.coe_ne_top k
  rw [← ENat.lt_add_one_iff hk]
  show (⨅ (m : ℕ) (_ : retTime x j < (m : ℕ∞)) (_ : x m = 0), (m : ℕ∞)) < (k : ℕ∞) + 1 ↔ _
  simp only [iInf_lt_iff]
  constructor
  · rintro ⟨m, h1, h2, h3⟩
    refine ⟨m, ?_, h1, h2⟩
    have : (m : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast h3
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  · rintro ⟨m, h1, h2, h3⟩
    refine ⟨m, h2, h3, ?_⟩
    have : (m : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_of_le h1
    exact_mod_cast this

lemma retTime_succ_le_of_zero {j m : ℕ} (hjm : retTime x j < (m : ℕ∞)) (hm : x m = 0) :
    retTime x (j + 1) ≤ (m : ℕ∞) :=
  (retTime_succ_le_iff x j m).mpr ⟨m, le_rfl, hjm, hm⟩

lemma le_of_retTime_le : ∀ (j k : ℕ), retTime x j ≤ (k : ℕ∞) → j ≤ k
  | 0, _, _ => Nat.zero_le _
  | j + 1, k, h => by
    obtain ⟨m, hmk, hjm, -⟩ := (retTime_succ_le_iff x j k).mp h
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at hjm
      · exact h0
    have hj : retTime x j ≤ ((m - 1 : ℕ) : ℕ∞) := by
      have : retTime x j < ((m - 1 + 1 : ℕ) : ℕ∞) := by rwa [Nat.sub_add_cancel hm1]
      exact (ENat.lt_add_one_iff (ENat.coe_ne_top _)).mp (by exact_mod_cast this)
    have := le_of_retTime_le j (m - 1) hj
    omega

lemma retTime_lt_of_succ_le {j k : ℕ} (h : retTime x (j + 1) ≤ (k : ℕ∞)) :
    retTime x j < (k : ℕ∞) := by
  obtain ⟨m, hmk, hjm, -⟩ := (retTime_succ_le_iff x j k).mp h
  exact lt_of_lt_of_le hjm (by exact_mod_cast hmk)

lemma Nset_bdd (k : ℕ) : BddAbove {j : ℕ | retTime x j ≤ (k : ℕ∞)} :=
  ⟨k, fun j hj => le_of_retTime_le x j k hj⟩

lemma Ncount_mem (k : ℕ) : retTime x (NcountNat x k) ≤ (k : ℕ∞) :=
  Nat.sSup_mem ⟨0, by simp [retTime]⟩ (Nset_bdd x k)

lemma Ncount_succ_not (k : ℕ) : ¬ retTime x (NcountNat x k + 1) ≤ (k : ℕ∞) := by
  intro h
  have := le_csSup (Nset_bdd x k) h
  unfold NcountNat at this
  omega

/-- The last return time up to `k`, as a natural number. -/
noncomputable def lastZero (k : ℕ) : ℕ := (retTime x (NcountNat x k)).toNat

lemma retTime_N_eq (k : ℕ) : retTime x (NcountNat x k) = (lastZero x k : ℕ∞) := by
  unfold lastZero
  rw [ENat.coe_toNat]
  exact ne_top_of_le_ne_top (ENat.coe_ne_top k) (Ncount_mem x k)

lemma lastZero_le (k : ℕ) : lastZero x k ≤ k := by
  have := Ncount_mem x k
  rw [retTime_N_eq] at this
  exact_mod_cast this

/-- A finite return time is a zero of the path (or `0`). -/
lemma zero_of_retTime (hx0 : x 0 = 0) : ∀ (j r : ℕ), retTime x j = (r : ℕ∞) → x r = 0
  | 0, r, h => by
    have : r = 0 := by simp [retTime] at h; exact_mod_cast h.symm
    rw [this, hx0]
  | j + 1, r, h => by
    obtain ⟨m, hmr, hjm, hm⟩ := (retTime_succ_le_iff x j r).mp (le_of_eq h)
    have h2 := retTime_succ_le_of_zero x hjm hm
    rw [h] at h2
    have : r = m := le_antisymm (by exact_mod_cast h2) hmr
    rw [this]; exact hm

lemma lastZero_zero (hx0 : x 0 = 0) (k : ℕ) : x (lastZero x k) = 0 :=
  zero_of_retTime x hx0 _ _ (retTime_N_eq x k)

lemma no_zero_after_lastZero (k : ℕ) {m : ℕ} (h1 : lastZero x k < m) (h2 : m ≤ k) : x m ≠ 0 := by
  intro hm
  apply Ncount_succ_not x k
  have := retTime_succ_le_of_zero x (j := NcountNat x k) (m := m)
    (by rw [retTime_N_eq]; exact_mod_cast h1) hm
  exact le_trans this (by exact_mod_cast h2)

lemma lastZero_eq_of_zero (hx0 : x 0 = 0) {k : ℕ} (hk : x k = 0) : lastZero x k = k := by
  rcases lt_or_eq_of_le (lastZero_le x k) with h | h
  · exact absurd hk (no_zero_after_lastZero x k h le_rfl)
  · exact h

lemma lastZero_mono (hx0 : x 0 = 0) {k k' : ℕ} (hkk : k ≤ k') : lastZero x k ≤ lastZero x k' := by
  by_contra hc
  push Not at hc
  exact no_zero_after_lastZero x k' hc (le_trans (lastZero_le x k) hkk) (lastZero_zero x hx0 k)

/-- Sum of the busy-period areas up to the `J`-th return. -/
lemma sum_W_eq (p : ℝ) : ∀ (J r : ℕ), retTime x J = (r : ℕ∞) →
    ∑ j ∈ Finset.Icc 1 J, W x p j = ∑ i ∈ Finset.Icc 1 r, ENNReal.ofReal (x i ^ p)
  | 0, r, h => by
    have : r = 0 := by simp [retTime] at h; exact_mod_cast h.symm
    subst this; simp
  | J + 1, r, h => by
    have hlt := retTime_lt_of_succ_le x (le_of_eq h)
    obtain ⟨r0, hr0⟩ : ∃ r0 : ℕ, retTime x J = (r0 : ℕ∞) :=
      ⟨(retTime x J).toNat, (ENat.coe_toNat (ne_top_of_lt hlt)).symm⟩
    have hr0r : r0 < r := by rw [hr0] at hlt; exact_mod_cast hlt
    rw [Finset.sum_Icc_succ_top (by omega), sum_W_eq p J r0 hr0]
    have hW : W x p (J + 1) = ∑ i ∈ Finset.Ioc r0 r, ENNReal.ofReal (x i ^ p) := by
      unfold W
      rw [show J + 1 - 1 = J by omega, hr0, h]
      rw [tsum_eq_sum (s := Finset.Ioc r0 r)]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Ioc] at hi
        rw [indicator_of_mem]
        simp only [mem_setOf_eq]
        exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
      · intro i hi
        rw [Finset.mem_Ioc] at hi
        rw [indicator_of_notMem]
        simp only [mem_setOf_eq, not_and]
        intro h1 h2
        exact hi ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    rw [hW]
    have : Finset.Icc 1 r = Finset.Icc 1 r0 ∪ Finset.Ioc r0 r := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [this, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega

lemma sum_W_N (p : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 (NcountNat x k), W x p j =
      ∑ i ∈ Finset.Icc 1 (lastZero x k), ENNReal.ofReal (x i ^ p) :=
  sum_W_eq x p _ _ (retTime_N_eq x k)

lemma sum_W_N_toReal (p : ℝ) (hx : ∀ i, 0 ≤ x i) (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 (NcountNat x k), W x p j).toReal =
      ∑ i ∈ Finset.Icc 1 (lastZero x k), x i ^ p := by
  rw [sum_W_N, ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal (Real.rpow_nonneg (hx i) p)

lemma V_eq (p : ℝ) (n : ℕ) :
    V x p n = ∑ i ∈ Finset.Ioc (lastZero x n) n, x i ^ p := by
  classical
  unfold V
  apply Finset.sum_congr
  · ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, retTime_N_eq x n, Nat.cast_lt]
    omega
  · intro _ _; rfl

end ReflectedRWLDP.SamplePath

end Sec_Renewal

section Sec_Lemma38

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### Step paths -/

lemma stepPath_apply (n : ℕ) (h : ℕ → ℝ) (t : ℝ) :
    (stepPath n h : ℝ → ℝ) t = h ⌊(n : ℝ) * clamp01 t⌋₊ := rfl

lemma clamp01_of_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : clamp01 t = t := by
  unfold clamp01; rw [min_eq_left ht.2, max_eq_right ht.1]

lemma floor_grid {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ⌊(n : ℝ) * clamp01 ((k : ℝ) / n)⌋₊ = k := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hmem : (k : ℝ) / n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hnpos]; exact_mod_cast hk⟩
  rw [clamp01_of_mem hmem, mul_div_cancel₀ _ hnpos.ne', Nat.floor_natCast]

lemma floor_le_n {n : ℕ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ⌊(n : ℝ) * clamp01 t⌋₊ ≤ n := by
  rw [clamp01_of_mem ht]
  apply Nat.floor_le_of_le
  calc (n:ℝ) * t ≤ n * 1 := mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg n)
    _ = n := mul_one _

lemma stepPath_monotoneOn {n : ℕ} {h : ℕ → ℝ} (hmono : ∀ a b, a ≤ b → b ≤ n → h a ≤ h b) :
    MonotoneOn (stepPath n h : ℝ → ℝ) (Icc 0 1) := by
  intro s hs t ht hst
  rw [stepPath_apply, stepPath_apply]
  apply hmono _ _ _ (floor_le_n ht)
  apply Nat.floor_le_floor
  rw [clamp01_of_mem hs, clamp01_of_mem ht]
  exact mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)

/-! ### The deterministic estimate -/

variable {Ω : Type*} [MeasurableSpace Ω]

lemma sum_rpow_mono {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (p : ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc 1 a, x i ^ p ≤ ∑ i ∈ Finset.Icc 1 b, x i ^ p :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hab)
    (fun i _ _ => Real.rpow_nonneg (hx i) p)

/-- On the event that no excursion of the chain started at a zero in `[0,n]` stays positive for
`M` steps, the `M₁′` distance between `Ȳ_n` and `Z̄_n + S̄_n` is at most `2M/n`. -/
theorem dM1_Ybar_ZS_le (U : ℕ → Ω → ℝ) (p : ℝ) (ω : Ω) {n M : ℕ} (hn : 1 ≤ n)
    (hgood : ∀ a ≤ n, chain U ω a = 0 → ¬ ∀ j, 1 ≤ j → j ≤ M → 0 < chain U ω (a + j)) :
    dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω) ≤ ENNReal.ofReal (2 * ((M : ℝ) / n)) := by
  set x := chain U ω with hxdef
  have hx0 : x 0 = 0 := rfl
  have hxnn : ∀ i, 0 ≤ x i := chain_nonneg U ω
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  set Yf : ℕ → ℝ := fun k => (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, x i ^ p with hYf
  set Zf : ℕ → ℝ := fun k =>
    (n : ℝ)⁻¹ * (∑ j ∈ Finset.Icc 1 (NcountNat x k), W x p j).toReal with hZf
  set Sf : ℕ → ℝ := fun k => if k = n then (n : ℝ)⁻¹ * V x p n else 0 with hSf
  have hZf' : ∀ k, Zf k = (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (lastZero x k), x i ^ p := by
    intro k; simp only [hZf]; rw [sum_W_N_toReal x p hxnn k]
  have hYn : Yf n = Zf n + Sf n := by
    simp only [hYf, hSf, if_pos rfl]
    rw [hZf', V_eq, ← mul_add]
    congr 1
    have : Finset.Icc 1 n = Finset.Icc 1 (lastZero x n) ∪ Finset.Ioc (lastZero x n) n := by
      ext i; have := lastZero_le x n
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [this, Finset.sum_union]
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hagree : ∀ k ≤ n, (x k = 0 ∨ k = n) → Yf k = Zf k + Sf k := by
    intro k hk hk'
    rcases hk' with hz | rfl
    · by_cases hkn : k = n
      · subst hkn; exact hYn
      · simp only [hSf, if_neg hkn, add_zero]
        rw [hZf', lastZero_eq_of_zero x hx0 hz]
    · exact hYn
  -- the two paths
  set ξ := Ybar U p n ω
  set ζ := Zbar U p n ω + Sbar U p n ω
  have hξ : ∀ t, (ξ : ℝ → ℝ) t = Yf ⌊(n : ℝ) * clamp01 t⌋₊ := fun t => rfl
  have hζ : ∀ t, (ζ : ℝ → ℝ) t = Zf ⌊(n : ℝ) * clamp01 t⌋₊ + Sf ⌊(n : ℝ) * clamp01 t⌋₊ :=
    fun t => rfl
  have hYmono : ∀ a b, a ≤ b → b ≤ n → Yf a ≤ Yf b := by
    intro a b hab _
    simp only [hYf]
    exact mul_le_mul_of_nonneg_left (sum_rpow_mono hxnn p hab) (by positivity)
  have hWmono : ∀ a b, a ≤ b → b ≤ n → Zf a + Sf a ≤ Zf b + Sf b := by
    intro a b hab hbn
    rcases eq_or_lt_of_le hbn with hb | hb
    · rw [hb, ← hYn]
      rcases eq_or_lt_of_le (hb ▸ hab : a ≤ n) with ha | ha
      · rw [ha, ← hYn]
      · simp only [hSf, if_neg ha.ne, add_zero]
        rw [hZf']
        simp only [hYf]
        exact mul_le_mul_of_nonneg_left
          (sum_rpow_mono hxnn p (le_trans (lastZero_le x a) ha.le)) (by positivity)
    · simp only [hSf, if_neg (show a ≠ n by omega), if_neg hb.ne, add_zero]
      rw [hZf', hZf']
      exact mul_le_mul_of_nonneg_left (sum_rpow_mono hxnn p (lastZero_mono x hx0 hab))
        (by positivity)
  have hξm : MonotoneOn (ξ : ℝ → ℝ) (Icc 0 1) := stepPath_monotoneOn hYmono
  have hζm : MonotoneOn (ζ : ℝ → ℝ) (Icc 0 1) := by
    intro s hs t ht hst
    rw [hζ, hζ]
    apply hWmono _ _ _ (floor_le_n ht)
    apply Nat.floor_le_floor
    rw [clamp01_of_mem hs, clamp01_of_mem ht]
    exact mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)
  have hfl0 : ⌊(n : ℝ) * clamp01 0⌋₊ = 0 := by
    simp [clamp01]
  have hY0 : Yf 0 = 0 := by simp [hYf]
  have hW0 : Zf 0 + Sf 0 = 0 := by
    rw [hZf']
    have : lastZero x 0 = 0 := Nat.le_zero.mp (lastZero_le x 0)
    simp only [hSf, this, if_neg (show (0:ℕ) ≠ n by omega)]
    simp
  have h00 : (ξ : ℝ → ℝ) 0 = (ζ : ℝ → ℝ) 0 := by rw [hξ, hζ, hfl0, hY0, hW0]
  have hξ0 : 0 ≤ (ξ : ℝ → ℝ) 0 := by rw [hξ, hfl0, hY0]
  have hζ0 : 0 ≤ (ζ : ℝ → ℝ) 0 := by rw [hζ, hfl0, hW0]
  -- brackets
  have hbr : ∀ t ∈ Ioc (0:ℝ) 1, ∃ b ∈ Icc t 1, b ≤ t + (M : ℝ) / n ∧
      (ξ : ℝ → ℝ) b = (ζ : ℝ → ℝ) b := by
    intro t ht
    set c := ⌈(n : ℝ) * t⌉₊ with hc
    have hc1 : 1 ≤ c := by
      rw [hc, Nat.one_le_ceil_iff]; exact mul_pos hnpos ht.1
    have hcn : c ≤ n := by
      rw [hc, Nat.ceil_le]
      calc (n:ℝ) * t ≤ n * 1 := mul_le_mul_of_nonneg_left ht.2 hnpos.le
        _ = n := mul_one _
    have hcge : (n : ℝ) * t ≤ c := Nat.le_ceil _
    have hclt : (c : ℝ) < n * t + 1 := Nat.ceil_lt_add_one (mul_pos hnpos ht.1).le
    classical
    have hex : ∃ k, c ≤ k ∧ (x k = 0 ∨ k = n) := ⟨n, hcn, Or.inr rfl⟩
    set bi := Nat.find hex with hbi
    obtain ⟨hbic, hbiz⟩ := Nat.find_spec hex
    have hbin : bi ≤ n := Nat.find_min' hex ⟨hcn, Or.inr rfl⟩
    set a := lastZero x (c - 1)
    have ha : a ≤ c - 1 := lastZero_le x (c - 1)
    have hbiM : bi ≤ a + M := by
      by_contra hcon
      push Not at hcon
      apply hgood a (by omega) (lastZero_zero x hx0 _)
      intro j hj1 hjM
      rcases lt_or_eq_of_le (hxnn (a + j)) with hpos | hzero
      · exact hpos
      · exfalso
        by_cases hajc : a + j ≤ c - 1
        · exact no_zero_after_lastZero x (c - 1) (by omega) hajc hzero.symm
        · have hlt : a + j < bi := by omega
          exact Nat.find_min hex hlt ⟨by omega, Or.inl hzero.symm⟩
    refine ⟨(bi : ℝ) / n, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [le_div_iff₀ hnpos]
      have : (c : ℝ) ≤ bi := by exact_mod_cast hbic
      linarith
    · rw [div_le_one hnpos]; exact_mod_cast hbin
    · rw [div_le_iff₀ hnpos, add_mul, div_mul_cancel₀ _ hnpos.ne']
      have h1 : (bi : ℝ) ≤ a + M := by exact_mod_cast hbiM
      have h2 : (a : ℝ) ≤ c - 1 := by
        have : a + 1 ≤ c := by omega
        have : (a : ℝ) + 1 ≤ c := by exact_mod_cast this
        linarith
      linarith
    · rw [hξ, hζ, floor_grid hn hbin]
      exact hagree bi hbin hbiz
  have hM : 0 ≤ (M : ℝ) / n := by positivity
  exact dM1_le_of_grid ξ ζ one_pos hξm hζm hξ0 hζ0 hM h00 hbr

/-! ### Asymptotics -/

lemma log_bound_eventually {ρ δ α C : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hα1 : α < 1) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (((n : ℝ) + 1) * ρ ^ ⌊(n : ℝ) * δ / 2⌋₊) ≤ C * (n : ℝ) ^ α := by
  set c := -Real.log ρ with hcdef
  have hc : 0 < c := by rw [hcdef, neg_pos]; exact Real.log_neg hρ0 hρ1
  set β := max α (1 / 2) with hβ
  have hβ1 : β < 1 := max_lt hα1 (by norm_num)
  set K := 4 + c + |C|
  have hK : 0 < K := by positivity
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_ge_atTop (2 * K / (c * δ)), eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0:ℝ) < n := by linarith
  set M := ⌊(n : ℝ) * δ / 2⌋₊
  have hM : (n : ℝ) * δ / 2 - 1 < M := by
    have := Nat.lt_floor_add_one ((n : ℝ) * δ / 2); linarith
  have hlog : Real.log (((n : ℝ) + 1) * ρ ^ M) = Real.log ((n : ℝ) + 1) - c * M := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
  -- `log (n+1) ≤ 4 n^β`
  have hnβ : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hn1' (le_max_right _ _)
  have hnα : (n : ℝ) ^ α ≤ (n : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hn1' (le_max_left _ _)
  have hβge : (1:ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1' (by positivity)
  have hl1 : Real.log ((n : ℝ) + 1) ≤ 4 * (n : ℝ) ^ β := by
    have h1 := Real.log_le_rpow_div (x := (n : ℝ) + 1) (by positivity)
      (by norm_num : (0:ℝ) < 1 / 2)
    have h2 : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (4 * n) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h3 : (4 * (n : ℝ)) ^ (1 / 2 : ℝ) = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hnpos.le]
      congr 1
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h3] at h2
    have : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by ring
    linarith
  have hsplit : c * δ / 2 * (n : ℝ) = c * δ / 2 * ((n : ℝ) ^ (1 - β) * (n : ℝ) ^ β) := by
    rw [← Real.rpow_add hnpos]; simp
  have hbig : K * (n : ℝ) ^ β ≤ c * δ / 2 * n := by
    have h1 : 2 * K / (c * δ) * (n : ℝ) ^ β ≤ (n : ℝ) ^ (1 - β) * (n : ℝ) ^ β :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    rw [hsplit]
    have h2 : K * (n : ℝ) ^ β = c * δ / 2 * (2 * K / (c * δ) * (n : ℝ) ^ β) := by
      field_simp
    rw [h2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hCα : -(|C| * (n : ℝ) ^ α) ≤ C * (n : ℝ) ^ α := by
    have := neg_abs_le C
    nlinarith [Real.rpow_nonneg hnpos.le α]
  rw [hlog]
  have hcM : c * ((n : ℝ) * δ / 2 - 1) ≤ c * M := mul_le_mul_of_nonneg_left hM.le hc.le
  nlinarith [abs_nonneg C]

lemma speedLog_le_of_le {s q : ℝ} {Q : ℝ≥0∞} (hs : 0 < s) (hq : 0 < q) (hQ : Q ≤ ENNReal.ofReal q)
    {C : ℝ} (hC : Real.log q ≤ C * s) : speedLog s Q ≤ (C : EReal) := by
  unfold speedLog
  calc ((s⁻¹ : ℝ) : EReal) * ENNReal.log Q ≤ ((s⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal q) :=
        mul_le_mul_of_nonneg_left (ENNReal.log_le_log hQ) (by exact_mod_cast (inv_pos.mpr hs).le)
    _ = ((s⁻¹ * Real.log q : ℝ) : EReal) := by
        rw [ENNReal.log_ofReal_of_pos hq, EReal.coe_mul]
    _ ≤ (C : EReal) := by
        apply EReal.coe_le_coe_iff.mpr
        rw [inv_mul_le_iff₀ hs]; linarith

/-- **Lemma 3.8.** `Ȳ_n` and `Z̄_n + S̄_n` are exponentially equivalent at speed `n^α`. -/
theorem lemma_3_8' {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ExpEquivalent P (Ybar U p) (fun n ω => Zbar U p n ω + Sbar U p n ω) dM1
      (fun n => (n : ℝ) ^ alpha p) := by
  intro δ hδ
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_rho h
  have hα0 : 0 < alpha p := by unfold alpha; have := h.p_pos; positivity
  have hα1 : alpha p < 1 := by
    unfold alpha; have := h.p_pos; rw [div_lt_one (by linarith)]; linarith
  -- the probability bound
  have hprob : ∀ n : ℕ, 1 ≤ n → 1 ≤ ⌊(n : ℝ) * δ / 2⌋₊ →
      P {ω | ENNReal.ofReal δ < dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω)} ≤
        ENNReal.ofReal (((n : ℝ) + 1) * ρ ^ ⌊(n : ℝ) * δ / 2⌋₊) := by
    intro n hn hM
    set M := ⌊(n : ℝ) * δ / 2⌋₊
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    have h2M : 2 * ((M : ℝ) / n) ≤ δ := by
      have : (M : ℝ) ≤ n * δ / 2 := Nat.floor_le (by positivity)
      rw [mul_div_assoc', div_le_iff₀ hnpos]; linarith
    have hsub : {ω | ENNReal.ofReal δ < dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω)} ⊆
        ⋃ a ∈ Finset.range (n + 1), {ω | 0 < ∑ i ∈ Finset.range M, U (a + i) ω} := by
      intro ω hω
      simp only [mem_setOf_eq] at hω
      by_contra hcon
      simp only [mem_iUnion, mem_setOf_eq, Finset.mem_range, not_exists, not_lt] at hcon
      have hgood : ∀ a ≤ n, chain U ω a = 0 →
          ¬ ∀ j, 1 ≤ j → j ≤ M → 0 < chain U ω (a + j) := by
        intro a ha hza hrun
        have := chain_run U ω hza M hrun
        have hpos := hrun M hM le_rfl
        rw [this] at hpos
        exact absurd (hcon a (by omega)) (not_le.mpr hpos)
      have := dM1_Ybar_ZS_le U p ω hn hgood
      exact absurd (lt_of_lt_of_le hω (le_trans this (ENNReal.ofReal_le_ofReal h2M)))
        (lt_irrefl _)
    calc P _ ≤ P (⋃ a ∈ Finset.range (n + 1), {ω | 0 < ∑ i ∈ Finset.range M, U (a + i) ω}) :=
          measure_mono hsub
      _ ≤ ∑ a ∈ Finset.range (n + 1), P {ω | 0 < ∑ i ∈ Finset.range M, U (a + i) ω} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ a ∈ Finset.range (n + 1), ENNReal.ofReal (ρ ^ M) :=
          Finset.sum_le_sum fun a _ => hρ a M
      _ = ENNReal.ofReal (((n : ℝ) + 1) * ρ ^ M) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [ENNReal.ofReal_add (by positivity) zero_le_one]
          simp
  -- conclusion
  rw [EReal.eq_bot_iff_forall_lt]
  intro y
  have hev : ∀ᶠ n : ℕ in atTop,
      speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ENNReal.ofReal δ < dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω)}) ≤
        ((y - 1 : ℝ) : EReal) := by
    have hMlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊(n : ℝ) * δ / 2⌋₊ := by
      have : Tendsto (fun n : ℕ => ⌊(n : ℝ) * δ / 2⌋₊) atTop atTop := by
        apply tendsto_nat_floor_atTop.comp
        exact (tendsto_natCast_atTop_atTop.atTop_mul_const hδ).atTop_div_const (by norm_num)
      exact this.eventually_ge_atTop 1
    filter_upwards [log_bound_eventually (C := y - 1) hρ0 hρ1 hδ hα1, hMlarge,
      eventually_ge_atTop 1] with n hlog hM hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    exact speedLog_le_of_le (Real.rpow_pos_of_pos hnpos _) (by positivity) (hprob n hn hM) hlog
  calc limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ENNReal.ofReal δ < dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω)})) atTop
      ≤ ((y - 1 : ℝ) : EReal) := limsup_le_of_le (by isBoundedDefault) hev
    _ < (y : EReal) := by exact_mod_cast (show y - 1 < y by linarith)

end ReflectedRWLDP.SamplePath

end Sec_Lemma38

section Sec_LDPfin

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### Exponential bounds and `speedLog` -/

lemma le_exp_of_speedLog_le {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} {C : ℝ} (h : speedLog s q ≤ C) :
    q ≤ ENNReal.ofReal (Real.exp (s * C)) := by
  rcases eq_or_ne q 0 with h0 | h0
  · rw [h0]; exact zero_le
  rcases eq_or_ne q ⊤ with ht | ht
  · exfalso
    rw [ht] at h
    unfold speedLog at h
    rw [ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hs)] at h
    exact absurd h (by simp)
  rw [speedLog_eq_real h0 ht, EReal.coe_le_coe_iff, div_le_iff₀ hs] at h
  rw [← ENNReal.ofReal_toReal ht]
  apply ENNReal.ofReal_le_ofReal
  have hpos : 0 < q.toReal := ENNReal.toReal_pos h0 ht
  calc q.toReal = Real.exp (Real.log q.toReal) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (s * C) := Real.exp_le_exp.mpr (by linarith)

lemma speedLog_le_of_le_exp {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} {C K : ℝ} (hK : 1 ≤ K)
    (h : q ≤ ENNReal.ofReal (K * Real.exp (s * C))) :
    speedLog s q ≤ ((C + Real.log K / s : ℝ) : EReal) := by
  apply speedLog_le_of_le hs (by positivity) h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  linarith

/-- A finite sum of quantities that are eventually `≤ e^{s C}` is eventually `≤ e^{s C'}` for any
`C' > C`. -/
lemma speedLog_sum_le {ι : Type*} (S : Finset ι) {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {b : ι → ℕ → ℝ≥0∞} {C : ℝ} (hb : ∀ l ∈ S, ∀ᶠ n in atTop, speedLog (s n) (b l n) ≤ C)
    {C' : ℝ} (hCC : C < C') :
    ∀ᶠ n in atTop, speedLog (s n) (∑ l ∈ S, b l n) ≤ C' := by
  have hs0 : ∀ᶠ n in atTop, 0 < s n := hs.eventually_gt_atTop 0
  have hall : ∀ᶠ n in atTop, ∀ l ∈ S, speedLog (s n) (b l n) ≤ C :=
    (Finset.eventually_all S).mpr hb
  set K : ℝ := (S.card : ℝ) + 1
  have hK : 1 ≤ K := by simp [K]
  have hlarge : ∀ᶠ n in atTop, Real.log K / (C' - C) ≤ s n := hs.eventually_ge_atTop _
  filter_upwards [hall, hs0, hlarge] with n h1 h2 h3
  have hsum : ∑ l ∈ S, b l n ≤ ENNReal.ofReal (K * Real.exp (s n * C)) := by
    calc ∑ l ∈ S, b l n ≤ ∑ l ∈ S, ENNReal.ofReal (Real.exp (s n * C)) :=
          Finset.sum_le_sum fun l hl => le_exp_of_speedLog_le h2 (h1 l hl)
      _ = ENNReal.ofReal (S.card * Real.exp (s n * C)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (K * Real.exp (s n * C)) := by
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          simp [K]
  refine le_trans (speedLog_le_of_le_exp h2 hK hsum) ?_
  apply EReal.coe_le_coe_iff.mpr
  have : Real.log K / s n ≤ C' - C := by
    rw [div_le_iff₀ h2]
    rw [div_le_iff₀ (by linarith)] at h3
    linarith
  linarith

/-- If `s_n⁻¹ log a_n → A` and eventually `s_n⁻¹ log b_n ≤ B < A`, then any `d_n` with
`a_n ≤ d_n + b_n` satisfies `liminf s_n⁻¹ log d_n ≥ A`. -/
theorem le_liminf_speedLog_of_diff' {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {a b d : ℕ → ℝ≥0∞} (hat : ∀ n, a n ≠ ⊤) {A B : ℝ} (hBA : B < A)
    (ha : Tendsto (fun n => speedLog (s n) (a n)) atTop (𝓝 (A : EReal)))
    (hb : ∀ᶠ n in atTop, speedLog (s n) (b n) ≤ B)
    (hd : ∀ᶠ n in atTop, a n ≤ d n + b n) :
    (A : EReal) ≤ liminf (fun n => speedLog (s n) (d n)) atTop := by
  have hs0 : ∀ᶠ n in atTop, 0 < s n := hs.eventually_gt_atTop 0
  obtain ⟨ha0, har⟩ := real_of_tendsto_speedLog hs0 hat ha
  have h1 : ∀ᶠ n in atTop, (A + B) / 2 < Real.log (a n).toReal / s n :=
    har.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ n in atTop, Real.log 2 ≤ s n * ((A - B) / 2) :=
    (hs.atTop_mul_const (by linarith : 0 < (A - B) / 2)).eventually (eventually_ge_atTop _)
  have key : ∀ᶠ n in atTop, ENNReal.ofReal ((a n).toReal / 2) ≤ d n := by
    filter_upwards [h1, h2, hs0, ha0, hb, hd] with n e1 e2 e3 e4 e5 e6
    have hapos : 0 < (a n).toReal := ENNReal.toReal_pos e4 (hat n)
    have hbe := le_exp_of_speedLog_le e3 e5
    have hbt : b n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbe
    have hbr : (b n).toReal ≤ Real.exp (s n * B) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbe
      rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
    have hla : s n * ((A + B) / 2) < Real.log (a n).toReal := by
      rw [lt_div_iff₀ e3] at e1; linarith
    have h2b : 2 * (b n).toReal ≤ (a n).toReal := by
      calc 2 * (b n).toReal ≤ 2 * Real.exp (s n * B) := by linarith
        _ = Real.exp (Real.log 2 + s n * B) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ Real.exp (s n * ((A + B) / 2)) := Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ Real.exp (Real.log (a n).toReal) := Real.exp_le_exp.mpr hla.le
        _ = (a n).toReal := Real.exp_log hapos
    rcases eq_or_ne (d n) ⊤ with hdt | hdt
    · rw [hdt]; exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal hdt]
    have : (a n).toReal ≤ (d n).toReal + (b n).toReal := by
      rw [← ENNReal.toReal_add hdt hbt]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdt, hbt⟩) e6
    linarith
  have hlim : Tendsto (fun n => ((Real.log (a n).toReal / s n - Real.log 2 / s n : ℝ) : EReal))
      atTop (𝓝 (A : EReal)) := by
    apply EReal.tendsto_coe.mpr
    simpa using har.sub (tendsto_const_nhds.div_atTop hs)
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [key, hs0, ha0] with n e1 e2 e3
  have hapos : 0 < (a n).toReal := ENNReal.toReal_pos e3 (hat n)
  calc ((Real.log (a n).toReal / s n - Real.log 2 / s n : ℝ) : EReal)
      = speedLog (s n) (ENNReal.ofReal ((a n).toReal / 2)) := by
        rw [speedLog_eq_real (by simp; positivity) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity), Real.log_div hapos.ne' (by norm_num)]
        congr 1; ring
    _ ≤ speedLog (s n) (d n) := speedLog_mono e2 e1

/-- Upper bounds `x ≤ −↑L` (for `x ≤ 0`) follow from `x ≤ −c` for all reals `c ≥ 0` below `L`. -/
lemma le_neg_coe_of_forall {x : EReal} {L : ℝ≥0∞} (hx : x ≤ 0)
    (h : ∀ c : ℝ, 0 ≤ c → ENNReal.ofReal c < L → x ≤ ((-c : ℝ) : EReal)) :
    x ≤ -((L : ℝ≥0∞) : EReal) := by
  rcases eq_or_ne L ⊤ with hL | hL
  · rw [hL]
    simp only [EReal.coe_ennreal_top, EReal.neg_top, le_bot_iff]
    apply (EReal.eq_bot_iff_forall_lt x).mpr
    intro y
    have := h (max (-y + 1) 0) (le_max_right _ _) (by rw [hL]; exact ENNReal.ofReal_lt_top)
    calc x ≤ ((-(max (-y + 1) 0) : ℝ) : EReal) := this
      _ < (y : EReal) := by
        apply EReal.coe_lt_coe_iff.mpr
        have := le_max_left (-y + 1) 0
        linarith
  · rw [← EReal.coe_ennreal_toReal hL]
    by_contra hc
    push Not at hc
    rw [← EReal.coe_neg] at hc
    obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.mp hc
    have hcL : -c < L.toReal := by
      have := EReal.coe_lt_coe_iff.mp hc1; linarith
    by_cases hc0 : 0 ≤ -c
    · have := h (-c) hc0 (by
        rw [← ENNReal.ofReal_toReal hL]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hcL)
      rw [neg_neg] at this
      exact absurd (lt_of_le_of_lt this hc2) (lt_irrefl _)
    · push Not at hc0
      have : (0 : EReal) < c := by exact_mod_cast (by linarith : (0:ℝ) < c)
      exact absurd (lt_of_le_of_lt hx (lt_trans this hc2)) (lt_irrefl _)

/-- `speedLog` of a probability is `≤ 0`. -/
lemma speedLog_le_zero {s : ℝ} (hs : 0 ≤ s) {q : ℝ≥0∞} (hq : q ≤ 1) : speedLog s q ≤ 0 := by
  unfold speedLog
  apply mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast inv_nonneg.mpr hs)
  calc ENNReal.log q ≤ ENNReal.log 1 := ENNReal.log_le_log hq
    _ = 0 := ENNReal.log_one

end ReflectedRWLDP.SamplePath

end Sec_LDPfin

section Sec_L32a

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### Generic `speedLog` / `EReal` glue for Lemma 3.2 -/

lemma exp_le_of_le_speedLog {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} {C : ℝ} (h : (C : EReal) ≤ speedLog s q) :
    ENNReal.ofReal (Real.exp (s * C)) ≤ q := by
  rcases eq_or_ne q 0 with h0 | h0
  · rw [h0, speedLog_zero hs] at h; exact absurd h (by simp)
  rcases eq_or_ne q ⊤ with ht | ht
  · rw [ht]; exact le_top
  rw [speedLog_eq_real h0 ht, EReal.coe_le_coe_iff, le_div_iff₀ hs] at h
  rw [← ENNReal.ofReal_toReal ht]
  apply ENNReal.ofReal_le_ofReal
  have hpos : 0 < q.toReal := ENNReal.toReal_pos h0 ht
  calc Real.exp (s * C) ≤ Real.exp (Real.log q.toReal) := Real.exp_le_exp.mpr (by linarith)
    _ = q.toReal := Real.exp_log hpos

lemma le_speedLog_of_exp_le {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} {C : ℝ}
    (h : ENNReal.ofReal (Real.exp (s * C)) ≤ q) : (C : EReal) ≤ speedLog s q := by
  have h0 : q ≠ 0 := by
    intro h0; rw [h0] at h
    exact absurd h (by simp [Real.exp_pos])
  rcases eq_or_ne q ⊤ with ht | ht
  · rw [ht]; unfold speedLog
    rw [ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hs)]; exact le_top
  rw [speedLog_eq_real h0 ht, EReal.coe_le_coe_iff, le_div_iff₀ hs]
  have h' := ENNReal.toReal_mono ht h
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h'
  have := Real.log_le_log (Real.exp_pos _) h'
  rw [Real.log_exp] at this; linarith

lemma ereal_le_of_forall_pos {x : EReal} {R : ℝ} (h : ∀ η : ℝ, 0 < η → x ≤ ((R + η : ℝ) : EReal)) :
    x ≤ (R : EReal) := by
  induction x using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd (h 1 one_pos) (by rw [top_le_iff]; exact EReal.coe_ne_top _)
  | coe x =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun η hη => ?_
    have := h η hη; rw [EReal.coe_le_coe_iff] at this; linarith

lemma ereal_ge_of_forall_pos {x : EReal} {R : ℝ} (h : ∀ η : ℝ, 0 < η → ((R - η : ℝ) : EReal) ≤ x) :
    (R : EReal) ≤ x := by
  induction x using EReal.rec with
  | bot => exact absurd (h 1 one_pos) (by rw [le_bot_iff]; exact EReal.coe_ne_bot _)
  | top => exact le_top
  | coe x =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun η hη => ?_
    have := h η hη; rw [EReal.coe_le_coe_iff] at this; linarith

lemma limsup_le_of_eventually {f : ℕ → EReal} {R : ℝ}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, f n ≤ ((R + η : ℝ) : EReal)) :
    limsup f atTop ≤ (R : EReal) :=
  ereal_le_of_forall_pos fun η hη => limsup_le_of_le (by isBoundedDefault) (h η hη)

lemma le_liminf_of_eventually {f : ℕ → EReal} {R : ℝ}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ((R - η : ℝ) : EReal) ≤ f n) :
    (R : EReal) ≤ liminf f atTop :=
  ereal_ge_of_forall_pos fun η hη => le_liminf_of_le (by isBoundedDefault) (h η hη)

lemma eventually_le_of_limsup_le {f : ℕ → EReal} {R : ℝ} (h : limsup f atTop ≤ (R : EReal))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, f n ≤ ((R + η : ℝ) : EReal) := by
  have hlt : limsup f atTop < ((R + η : ℝ) : EReal) :=
    lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr (by linarith))
  exact (eventually_lt_of_limsup_lt hlt).mono fun n hn => hn.le

lemma eventually_ge_of_le_liminf {f : ℕ → EReal} {R : ℝ} (h : (R : EReal) ≤ liminf f atTop)
    {η : ℝ} (hη : 0 < η) : ∀ᶠ n in atTop, ((R - η : ℝ) : EReal) ≤ f n := by
  have hlt : ((R - η : ℝ) : EReal) < liminf f atTop :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) h
  exact (eventually_lt_of_lt_liminf hlt).mono fun n hn => hn.le

lemma eventually_le_of_limsup_bot {f : ℕ → EReal} (h : limsup f atTop = ⊥) (C : ℝ) :
    ∀ᶠ n in atTop, f n ≤ (C : EReal) := by
  have hlt : limsup f atTop < (C : EReal) := by rw [h]; exact EReal.bot_lt_coe C
  exact (eventually_lt_of_limsup_lt hlt).mono fun n hn => hn.le

/-- Products: exponential upper bounds multiply. -/
lemma prod_le_exp {s : ℝ} (hs : 0 < s) {ι : Type*} (S : Finset ι) {q : ι → ℝ≥0∞} {c : ι → ℝ}
    (h : ∀ i ∈ S, speedLog s (q i) ≤ (c i : EReal)) :
    ∏ i ∈ S, q i ≤ ENNReal.ofReal (Real.exp (s * ∑ i ∈ S, c i)) := by
  calc ∏ i ∈ S, q i ≤ ∏ i ∈ S, ENNReal.ofReal (Real.exp (s * c i)) :=
        Finset.prod_le_prod' fun i hi => le_exp_of_speedLog_le hs (h i hi)
    _ = ENNReal.ofReal (Real.exp (s * ∑ i ∈ S, c i)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum,
          Finset.mul_sum]

lemma exp_le_prod {s : ℝ} (hs : 0 < s) {ι : Type*} (S : Finset ι) {q : ι → ℝ≥0∞} {c : ι → ℝ}
    (h : ∀ i ∈ S, (c i : EReal) ≤ speedLog s (q i)) :
    ENNReal.ofReal (Real.exp (s * ∑ i ∈ S, c i)) ≤ ∏ i ∈ S, q i := by
  calc ENNReal.ofReal (Real.exp (s * ∑ i ∈ S, c i))
      = ∏ i ∈ S, ENNReal.ofReal (Real.exp (s * c i)) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum,
          Finset.mul_sum]
    _ ≤ ∏ i ∈ S, q i := Finset.prod_le_prod' fun i hi => exp_le_of_le_speedLog hs (h i hi)

/-- `log (n+1) = o(n^α)` for `α > 0`. -/
lemma tendsto_log_div_rpow {α : ℝ} (hα : 0 < α) (c : ℝ) :
    Tendsto (fun n : ℕ => c * Real.log ((n : ℝ) + 1) / (n : ℝ) ^ α) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ α) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h3 := (h1.comp h2)
  have h4 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ α / (n : ℝ) ^ α) atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ α) atTop (𝓝 1) := by
      have h5 : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (𝓝 1) := by
        have := (tendsto_const_nhds (x := (1:ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
        simpa using this
      have := h5.rpow_const (p := α) (Or.inl one_ne_zero)
      simpa using this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.div_rpow (by positivity) hn'.le]
    congr 1; field_simp
  have := (h3.mul h4).const_mul c
  simp only [mul_zero, zero_mul] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp]
  have : ((n : ℝ) + 1) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by positivity) α).ne'
  field_simp

end ReflectedRWLDP.SamplePath

end Sec_L32a

section Sec_L32b

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### Counting and block factorisation for Lemma 3.2 -/

lemma ncount_zero (x : ℕ → ℝ) : NcountNat x 0 = 0 :=
  Nat.le_zero.mp (le_of_retTime_le x _ 0 (Ncount_mem x 0))

lemma ncount_mono (x : ℕ → ℝ) {m m' : ℕ} (h : m ≤ m') : NcountNat x m ≤ NcountNat x m' :=
  le_csSup (Nset_bdd x m') (le_trans (Ncount_mem x m) (by exact_mod_cast h))

lemma Ncount_mono' (x : ℕ → ℝ) {s t : ℝ} (h : s ≤ t) : Ncount x s ≤ Ncount x t :=
  ncount_mono x (Nat.floor_le_floor h)

lemma Ncount_zero' (x : ℕ → ℝ) : Ncount x 0 = 0 := by
  unfold Ncount; rw [Nat.floor_zero, ncount_zero]

lemma sum_Ioc_mono (x : ℕ → ℝ) (p : ℝ) {a b a' b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') :
    ∑ j ∈ Finset.Ioc a b, W x p j ≤ ∑ j ∈ Finset.Ioc a' b', W x p j :=
  Finset.sum_le_sum_of_subset (Finset.Ioc_subset_Ioc ha hb)

lemma prod_range_double {M : Type*} [CommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∏ j ∈ Finset.range (2 * k), f j = ∏ l ∈ Finset.range k, (f (2 * l) * f (2 * l + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, mul_assoc]

/-- **Gapped blocks.** Blocks `(b_l, e_l]` with `b_0 ≤ e_0 ≤ b_1 ≤ e_1 ≤ ⋯` are independent, and the
`l`-th block has the law of the first `e_l − b_l` cycles. -/
lemma gapped_blocks {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ}
    (h : Standing P U p) (k : ℕ) (b e : ℕ → ℕ) (hbe : ∀ l < k, b l ≤ e l)
    (heb : ∀ l < k, e l ≤ b (l + 1)) (c : ℕ → ℝ≥0∞) :
    P {ω | ∀ l < k, c l ≤ ∑ j ∈ Finset.Ioc (b l) (e l), W (chain U ω) p j} =
      ∏ l ∈ Finset.range k, P {ω | c l ≤ ∑ j ∈ Finset.Ioc 0 (e l - b l), W (chain U ω) p j} := by
  haveI := h.isProbability
  set pts : ℕ → ℕ := fun j => if j % 2 = 0 then b (j / 2) else e (j / 2) with hpts
  have hev : ∀ l, pts (2 * l) = b l := fun l => by simp [pts]
  have hod : ∀ l, pts (2 * l + 1) = e l := fun l => by
    simp only [pts]
    rw [if_neg (by omega), show (2 * l + 1) / 2 = l by omega]
  have hmono : Monotone (fun j : Fin (2 * k + 1) => pts j) := by
    refine Fin.monotone_iff_le_succ.mpr fun j => ?_
    simp only [Fin.val_succ, Fin.coe_castSucc]
    have hj := j.isLt
    rcases Nat.even_or_odd' (j : ℕ) with ⟨l, hl | hl⟩
    · rw [hl, hev, hod]; exact hbe l (by omega)
    · rw [hl, hod, show 2 * l + 1 + 1 = 2 * (l + 1) by ring, hev]; exact heb l (by omega)
  set c' : Fin (2 * k) → ℝ≥0∞ := fun j => if (j : ℕ) % 2 = 0 then c ((j : ℕ) / 2) else 0
  have key := cycle_blocks_indep P U p h (2 * k) (fun j => pts j) hmono c'
  have hL : {ω | ∀ l : Fin (2 * k), c' l ≤ ∑ j ∈ Finset.Ioc (pts l.castSucc) (pts l.succ),
      W (chain U ω) p j} =
      {ω | ∀ l < k, c l ≤ ∑ j ∈ Finset.Ioc (b l) (e l), W (chain U ω) p j} := by
    ext ω
    simp only [mem_setOf_eq, Fin.val_succ, Fin.coe_castSucc, c']
    constructor
    · intro H l hl
      have := H ⟨2 * l, by omega⟩
      simp only at this
      rwa [if_pos (by omega), hev, hod, show 2 * l / 2 = l by omega] at this
    · intro H j
      rcases Nat.even_or_odd' (j : ℕ) with ⟨l, hl | hl⟩
      · rw [hl, if_pos (by omega), hev, hod, show 2 * l / 2 = l by omega]
        exact H l (by have := j.isLt; omega)
      · rw [if_neg (by omega)]; exact zero_le
  rw [← hL, key]
  set F : ℕ → ℝ≥0∞ := fun j => P {ω | (if j % 2 = 0 then c (j / 2) else 0) ≤
    ∑ i ∈ Finset.Ioc 0 (pts (j + 1) - pts j), W (chain U ω) p i}
  have hF : ∀ j : Fin (2 * k), P {ω | c' j ≤ ∑ i ∈ Finset.Ioc 0 (pts j.succ - pts j.castSucc),
      W (chain U ω) p i} = F j := fun j => by simp [F, c']
  rw [Finset.prod_congr rfl (fun j _ => hF j), Fin.prod_univ_eq_prod_range F (2 * k),
    prod_range_double]
  refine Finset.prod_congr rfl fun l _ => ?_
  have h1 : F (2 * l + 1) = 1 := by
    simp only [F]
    rw [if_neg (by omega)]
    simp
  rw [h1, mul_one]
  simp only [F]
  rw [if_pos (by omega), show 2 * l / 2 = l by omega, hod, hev]

end ReflectedRWLDP.SamplePath

end Sec_L32b

section Sec_L32c

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `E τ₁` as a real number. -/
noncomputable def mT32 (P : Measure Ω) (U : ℕ → Ω → ℝ) : ℝ :=
  (∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P).toReal

/-- The event of Lemma 3.2. -/
def evA32 (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) (a : Fin k → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ i : Fin k, ENNReal.ofReal (n * a i) ≤
    ∑ j ∈ Finset.Ioc (Ncount (chain U ω) (n * t i.castSucc)) (Ncount (chain U ω) (n * t i.succ)),
      W (chain U ω) p j}

/-- `{∑_{j ≤ ⌊ns⌋} W_j ≥ n a}`. -/
def evQ32 (U : ℕ → Ω → ℝ) (p : ℝ) (s a : ℝ) (n : ℕ) : Set Ω :=
  {ω | ENNReal.ofReal (n * a) ≤ ∑ j ∈ Finset.Ioc 0 ⌊(n : ℝ) * s⌋₊, W (chain U ω) p j}

/-- The renewal counts at the grid times are in their windows. -/
def good32 (U : ℕ → Ω → ℝ) (m ε : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ i : Fin (k + 1), (n : ℝ) * (t i / m - ε) ≤ (Ncount (chain U ω) (n * t i) : ℝ) ∧
    (Ncount (chain U ω) (n * t i) : ℝ) ≤ (n : ℝ) * (t i / m + ε)}

lemma tendsto_speed {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ alpha p) atTop atTop :=
  (tendsto_rpow_atTop (alpha_pos' hp)).comp tendsto_natCast_atTop_atTop

lemma speed_pos {p : ℝ} (hp : 0 < p) : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ alpha p :=
  (tendsto_speed hp).eventually_gt_atTop 0

/-- Two-term version of `speedLog_sum_le`. -/
lemma speedLog_add_le {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {q q1 q2 : ℕ → ℝ≥0∞} {C C' : ℝ}
    (hCC : C < C') (h1 : ∀ᶠ n in atTop, speedLog (s n) (q1 n) ≤ C)
    (h2 : ∀ᶠ n in atTop, speedLog (s n) (q2 n) ≤ C) (hq : ∀ᶠ n in atTop, q n ≤ q1 n + q2 n) :
    ∀ᶠ n in atTop, speedLog (s n) (q n) ≤ C' := by
  have := speedLog_sum_le (Finset.univ : Finset (Fin 2)) hs (b := fun l n => ![q1 n, q2 n] l)
    (C := C) (fun l _ => by fin_cases l; exacts [h1, h2]) hCC
  filter_upwards [this, hq, hs.eventually_gt_atTop 0] with n e1 e2 e3
  refine le_trans (speedLog_mono e3 ?_) e1
  simpa [Fin.sum_univ_two] using e2

/-- The complement of the window event is negligible. -/
lemma good32_compl {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) {k : ℕ}
    (t : Fin (k + 1) → ℝ) (ht : ∀ i, 0 ≤ t i) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, speedLog ((n : ℝ) ^ alpha p) (P (good32 U (mT32 P U) ε t n)ᶜ) ≤ C := by
  have hs := tendsto_speed h.p_pos
  have hall := speedLog_sum_le (Finset.univ : Finset (Fin (k + 1))) hs
    (b := fun i n => P {ω | ¬ ((n : ℝ) * (t i / mT32 P U - ε) ≤
            (Ncount (chain U ω) (n * t i) : ℝ) ∧
          (Ncount (chain U ω) (n * t i) : ℝ) ≤ (n : ℝ) * (t i / mT32 P U + ε))})
    (C := C - 1) (C' := C) (fun i _ => eventually_le_of_limsup_bot
      (renewal_count_concentration P U p h (t i) ε (ht i) hε) _) (by linarith)
  filter_upwards [hall, speed_pos h.p_pos] with n e1 e2
  refine le_trans (speedLog_mono e2 ?_) e1
  have hsub : (good32 U (mT32 P U) ε t n)ᶜ ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin (k + 1))),
      {ω | ¬ ((n : ℝ) * (t i / mT32 P U - ε) ≤ (Ncount (chain U ω) (n * t i) : ℝ) ∧
          (Ncount (chain U ω) (n * t i) : ℝ) ≤ (n : ℝ) * (t i / mT32 P U + ε))} := by
    intro ω hω
    simp only [good32, mem_compl_iff, mem_setOf_eq, not_forall] at hω
    obtain ⟨i, hi⟩ := hω
    simp only [mem_iUnion, mem_setOf_eq]
    exact ⟨i, Finset.mem_univ _, hi⟩
  exact le_trans (measure_mono hsub) (measure_biUnion_finset_le _ _)

/-- The set of admissible values of the count vector. -/
noncomputable def tup32 {k : ℕ} (t : Fin (k + 1) → ℝ) (m ε : ℝ) (n : ℕ) :
    Finset (Fin (k + 1) → ℕ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin (k + 1) =>
    Finset.range (⌊(n : ℝ) * (t (Fin.last k) / m + ε)⌋₊ + 1))).filter (fun v => Monotone v ∧
      ∀ i : Fin k, v i.succ - v i.castSucc ≤ ⌊(n : ℝ) * ((t i.succ - t i.castSucc) / m + 2 * ε)⌋₊)

/-- The block event for a fixed vector of counts. -/
def evE32 (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (a : Fin k → ℝ) (n : ℕ) (v : Fin (k + 1) → ℕ) : Set Ω :=
  {ω | ∀ i : Fin k, ENNReal.ofReal (n * a i) ≤
    ∑ j ∈ Finset.Ioc (v i.castSucc) (v i.succ), W (chain U ω) p j}

lemma card_tup32_le {k : ℕ} (t : Fin (k + 1) → ℝ) (m ε : ℝ) (n : ℕ) :
    ((tup32 t m ε n).card : ℝ≥0∞) ≤
      ((⌊(n : ℝ) * (t (Fin.last k) / m + ε)⌋₊ + 1 : ℕ) : ℝ≥0∞) ^ (k + 1) := by
  classical
  unfold tup32
  have := Finset.card_filter_le (Fintype.piFinset (fun _ : Fin (k + 1) =>
    Finset.range (⌊(n : ℝ) * (t (Fin.last k) / m + ε)⌋₊ + 1))) (fun v => Monotone v ∧
      ∀ i : Fin k, v i.succ - v i.castSucc ≤ ⌊(n : ℝ) * ((t i.succ - t i.castSucc) / m + 2 * ε)⌋₊)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
    Fintype.card_fin] at this
  rw [← Nat.cast_pow]
  exact_mod_cast this

lemma mem_tup32 {k : ℕ} {t : Fin (k + 1) → ℝ} {m ε : ℝ} {n : ℕ} {v : Fin (k + 1) → ℕ} :
    v ∈ tup32 t m ε n ↔ (∀ i, v i < ⌊(n : ℝ) * (t (Fin.last k) / m + ε)⌋₊ + 1) ∧ Monotone v ∧
      ∀ i : Fin k, v i.succ - v i.castSucc ≤
        ⌊(n : ℝ) * ((t i.succ - t i.castSucc) / m + 2 * ε)⌋₊ := by
  classical
  unfold tup32
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]

lemma subset_tup32 (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ}
    (t : Fin (k + 1) → ℝ) (ht : StrictMono t) (a : Fin k → ℝ) {m ε : ℝ}
    (hm : 0 < m) (n : ℕ) :
    evA32 U p t a n ∩ good32 U m ε t n ⊆ ⋃ v ∈ tup32 t m ε n, evE32 U p a n v := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rintro ω ⟨hA, hG⟩
  have hvmono : Monotone (fun i => Ncount (chain U ω) (n * t i)) := fun i j hij =>
    Ncount_mono' _ (mul_le_mul_of_nonneg_left (ht.monotone hij) hn0)
  simp only [mem_iUnion]
  refine ⟨fun i => Ncount (chain U ω) (n * t i), mem_tup32.mpr ⟨fun i => ?_, hvmono, fun i => ?_⟩,
    by intro i; exact hA i⟩
  · apply Nat.lt_succ_of_le
    apply Nat.le_floor
    refine le_trans (hG i).2 (mul_le_mul_of_nonneg_left ?_ hn0)
    have := ht.monotone (Fin.le_last i)
    have : t i / m ≤ t (Fin.last k) / m := div_le_div_of_nonneg_right this hm.le
    linarith
  · apply Nat.le_floor
    have hle := hvmono (Fin.castSucc_le_succ i)
    simp only at hle ⊢
    rw [Nat.cast_sub hle]
    have h1 := (hG i.succ).2
    have h2 := (hG i.castSucc).1
    have : (n : ℝ) * ((t i.succ - t i.castSucc) / m + 2 * ε) =
        (n : ℝ) * (t i.succ / m + ε) - (n : ℝ) * (t i.castSucc / m - ε) := by ring
    linarith

lemma evE32_le {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) {k : ℕ}
    (t : Fin (k + 1) → ℝ) (a : Fin k → ℝ) {m ε : ℝ} (n : ℕ) {v : Fin (k + 1) → ℕ}
    (hv : v ∈ tup32 t m ε n) :
    P (evE32 U p a n v) ≤
      ∏ i : Fin k, P (evQ32 U p ((t i.succ - t i.castSucc) / m + 2 * ε) (a i) n) := by
  obtain ⟨_, hmono, hdiff⟩ := mem_tup32.mp hv
  have key := cycle_blocks_indep P U p h k v hmono (fun i => ENNReal.ofReal (n * a i))
  unfold evE32
  rw [key]
  refine Finset.prod_le_prod' fun i _ => measure_mono fun ω hω => ?_
  simp only [mem_setOf_eq, evQ32] at hω ⊢
  exact le_trans hω (sum_Ioc_mono _ _ le_rfl (hdiff i))

/-- **The tuple bound.** On the window event, the block sums are dominated by a union over the
possible values of the renewal counts. -/
lemma evA32_inter_good_le {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) {k : ℕ}
    (t : Fin (k + 1) → ℝ) (ht : StrictMono t) (a : Fin k → ℝ) {m ε : ℝ}
    (hm : 0 < m) (n : ℕ) :
    P (evA32 U p t a n ∩ good32 U m ε t n) ≤
      ((⌊(n : ℝ) * (t (Fin.last k) / m + ε)⌋₊ + 1 : ℕ) : ℝ≥0∞) ^ (k + 1) *
        ∏ i : Fin k, P (evQ32 U p ((t i.succ - t i.castSucc) / m + 2 * ε) (a i) n) := by
  calc P (evA32 U p t a n ∩ good32 U m ε t n)
      ≤ P (⋃ v ∈ tup32 t m ε n, evE32 U p a n v) := measure_mono (subset_tup32 U p t ht a hm n)
    _ ≤ ∑ v ∈ tup32 t m ε n, P (evE32 U p a n v) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ tup32 t m ε n,
          ∏ i : Fin k, P (evQ32 U p ((t i.succ - t i.castSucc) / m + 2 * ε) (a i) n) :=
        Finset.sum_le_sum fun v hv => evE32_le h t a n hv
    _ = ((tup32 t m ε n).card : ℝ≥0∞) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact card_tup32_le t m ε n

end ReflectedRWLDP.SamplePath

end Sec_L32c

section Sec_L32d

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

lemma nonneg_of_strictMono {k : ℕ} {t : Fin (k + 1) → ℝ} (ht0 : t 0 = 0) (ht : StrictMono t)
    (i : Fin (k + 1)) : 0 ≤ t i := by
  rw [← ht0]; exact ht.monotone (Fin.zero_le i)

/-- `(k+1) log(M_n + 1) = o(n^α)` when `M_n ≤ n D`. -/
lemma poly_small {α : ℝ} (hα : 0 < α) (D : ℝ) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((k : ℝ) + 1) * Real.log ((⌊(n : ℝ) * D⌋₊ + 1 : ℕ) : ℝ) / (n : ℝ) ^ α ≤ η := by
  have hlim := tendsto_log_div_rpow hα (2 * ((k : ℝ) + 1))
  filter_upwards [hlim.eventually (ge_mem_nhds hη), eventually_ge_atTop ⌈D⌉₊,
    eventually_gt_atTop 0] with n h1 h2 h3
  have hn : (0 : ℝ) < n := by exact_mod_cast h3
  have hD : D ≤ n := le_trans (Nat.le_ceil D) (by exact_mod_cast h2)
  have hM : ((⌊(n : ℝ) * D⌋₊ + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    push_cast
    rcases le_total D 0 with hD0 | hD0
    · rw [Nat.floor_eq_zero.mpr (by nlinarith)]; push_cast; nlinarith
    · have := Nat.floor_le (by positivity : 0 ≤ (n : ℝ) * D)
      nlinarith
  have hlog : Real.log ((⌊(n : ℝ) * D⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Real.log ((n : ℝ) + 1) := by
    calc Real.log ((⌊(n : ℝ) * D⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log (((n : ℝ) + 1) ^ 2) :=
          Real.log_le_log (by positivity) hM
      _ = 2 * Real.log ((n : ℝ) + 1) := by rw [Real.log_pow]; norm_num
  calc ((k : ℝ) + 1) * Real.log ((⌊(n : ℝ) * D⌋₊ + 1 : ℕ) : ℝ) / (n : ℝ) ^ α
      ≤ ((k : ℝ) + 1) * (2 * Real.log ((n : ℝ) + 1)) / (n : ℝ) ^ α := by
        gcongr
    _ = 2 * ((k : ℝ) + 1) * Real.log ((n : ℝ) + 1) / (n : ℝ) ^ α := by ring
    _ ≤ η := h1

/-- **Upper bound for fixed `ε`.** -/
theorem upper_fixed32 {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) {k : ℕ}
    (t : Fin (k + 1) → ℝ) (ht0 : t 0 = 0) (ht : StrictMono t) (a : Fin k → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hm : 0 < mT32 P U) (r : Fin k → ℝ)
    (hr : ∀ i, limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
      (P (evQ32 U p ((t i.succ - t i.castSucc) / mT32 P U + 2 * ε) (a i) n))) atTop ≤
        ((-r i : ℝ) : EReal)) :
    limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P (evA32 U p t a n))) atTop ≤
      ((-∑ i, r i : ℝ) : EReal) := by
  have hs := tendsto_speed h.p_pos
  have hα := alpha_pos' h.p_pos
  set m := mT32 P U
  set R := ∑ i, r i
  set D := t (Fin.last k) / m + ε
  apply limsup_le_of_eventually
  intro η hη
  set η' := η / (4 * ((k : ℝ) + 1))
  have hη' : 0 < η' := by positivity
  have hQ : ∀ᶠ n : ℕ in atTop, ∀ i, speedLog ((n : ℝ) ^ alpha p)
      (P (evQ32 U p ((t i.succ - t i.castSucc) / m + 2 * ε) (a i) n)) ≤ ((-r i + η' : ℝ) : EReal) :=
    eventually_all.mpr fun i => eventually_le_of_limsup_le (hr i) hη'
  have hG := good32_compl h t (nonneg_of_strictMono ht0 ht) hε (-R + η / 2)
  have hpoly := poly_small hα D k (show 0 < η / 4 by positivity)
  have h1 : ∀ᶠ n : ℕ in atTop, speedLog ((n : ℝ) ^ alpha p)
      (P (evA32 U p t a n ∩ good32 U m ε t n)) ≤ ((-R + η / 2 : ℝ) : EReal) := by
    filter_upwards [hQ, hpoly, speed_pos h.p_pos] with n e1 e2 e3
    set K : ℝ := ((⌊(n : ℝ) * D⌋₊ + 1 : ℕ) : ℝ) ^ (k + 1)
    have hK : 1 ≤ K := one_le_pow₀ (by
      have : (1 : ℝ) ≤ ((⌊(n : ℝ) * D⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
      exact this)
    have hprod := prod_le_exp e3 Finset.univ (fun i _ => e1 i)
    have hbound : P (evA32 U p t a n ∩ good32 U m ε t n) ≤
        ENNReal.ofReal (K * Real.exp ((n : ℝ) ^ alpha p * ∑ i, (-r i + η'))) := by
      refine le_trans (evA32_inter_good_le h t ht a hm n) ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      gcongr
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    refine le_trans (speedLog_le_of_le_exp e3 hK hbound) (EReal.coe_le_coe_iff.mpr ?_)
    have hlogK : Real.log K / (n : ℝ) ^ alpha p ≤ η / 4 := by
      simp only [K]
      rw [Real.log_pow]
      push_cast at e2 ⊢
      linarith
    have hsum : ∑ i : Fin k, (-r i + η') = -R + k * η' := by
      simp [R, Finset.sum_add_distrib, Finset.card_univ]
    have hkη : (k : ℝ) * η' ≤ η / 4 := by
      simp only [η']
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have h2 := speedLog_add_le (q := fun n => P (evA32 U p t a n)) hs
    (show -R + η / 2 < -R + η by linarith) h1 hG
    (Eventually.of_forall fun n => by
      refine le_trans (measure_le_inter_add_diff _ _ (good32 U m ε t n)) ?_
      gcongr
      exact diff_subset_compl _ _)
  exact h2

end ReflectedRWLDP.SamplePath

end Sec_L32d

section Sec_L32e

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The grid times indexed by naturals (frozen at `t_k`). -/
def tN32 {k : ℕ} (t : Fin (k + 1) → ℝ) (l : ℕ) : ℝ := t ⟨min l k, by omega⟩

lemma tN32_cs {k : ℕ} (t : Fin (k + 1) → ℝ) (i : Fin k) : tN32 t i = t i.castSucc := by
  unfold tN32; congr 1; ext; simp [min_eq_left i.isLt.le]

lemma tN32_s {k : ℕ} (t : Fin (k + 1) → ℝ) (i : Fin k) : tN32 t (i + 1) = t i.succ := by
  unfold tN32; congr 1; ext; simp [min_eq_left (Nat.succ_le_of_lt i.isLt)]

/-- The coefficients indexed by naturals. -/
def aN32 {k : ℕ} (a : Fin k → ℝ) (l : ℕ) : ℝ := if hl : l < k then a ⟨l, hl⟩ else 0

/-- Shrunk block endpoints. -/
noncomputable def bL32 {k : ℕ} (t : Fin (k + 1) → ℝ) (m ε : ℝ) (n l : ℕ) : ℕ :=
  ⌊(n : ℝ) * (tN32 t l / m + ε)⌋₊
noncomputable def eL32 {k : ℕ} (t : Fin (k + 1) → ℝ) (m ε : ℝ) (n l : ℕ) : ℕ :=
  ⌊(n : ℝ) * (tN32 t (l + 1) / m - ε)⌋₊

/-- The event that all shrunk blocks are large. -/
def evC32 (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) (a : Fin k → ℝ) (m ε : ℝ)
    (n : ℕ) : Set Ω :=
  {ω | ∀ l < k, ENNReal.ofReal (n * aN32 a l) ≤
    ∑ j ∈ Finset.Ioc (bL32 t m ε n l) (eL32 t m ε n l), W (chain U ω) p j}

lemma floor_add_bL32_le {k : ℕ} (t : Fin (k + 1) → ℝ) (ht0 : t 0 = 0) (ht : StrictMono t)
    {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) (hε2 : ∀ i : Fin k, 2 * ε < (t i.succ - t i.castSucc) / m)
    (n : ℕ) (i : Fin k) :
    ⌊(n : ℝ) * ((t i.succ - t i.castSucc) / m - 2 * ε)⌋₊ + bL32 t m ε n i ≤ eL32 t m ε n i := by
  unfold bL32 eL32
  rw [tN32_cs, tN32_s]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h0 : 0 ≤ t i.castSucc := nonneg_of_strictMono ht0 ht _
  have hA : 0 ≤ (n : ℝ) * ((t i.succ - t i.castSucc) / m - 2 * ε) :=
    mul_nonneg hn0 (by linarith [hε2 i])
  have hB : 0 ≤ (n : ℝ) * (t i.castSucc / m + ε) := mul_nonneg hn0 (by positivity)
  apply Nat.le_floor
  push_cast
  have e1 := Nat.floor_le hA
  have e2 := Nat.floor_le hB
  have : (n : ℝ) * ((t i.succ - t i.castSucc) / m - 2 * ε) + (n : ℝ) * (t i.castSucc / m + ε) =
      (n : ℝ) * (t i.succ / m - ε) := by ring
  linarith

lemma evC32_prob {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) {k : ℕ}
    (t : Fin (k + 1) → ℝ) (ht0 : t 0 = 0) (ht : StrictMono t) (a : Fin k → ℝ) {m ε : ℝ}
    (hm : 0 < m) (hε : 0 < ε) (hε2 : ∀ i : Fin k, 2 * ε < (t i.succ - t i.castSucc) / m) (n : ℕ) :
    ∏ i : Fin k, P (evQ32 U p ((t i.succ - t i.castSucc) / m - 2 * ε) (a i) n) ≤
      P (evC32 U p t a m ε n) := by
  have hbe : ∀ l < k, bL32 t m ε n l ≤ eL32 t m ε n l := fun l hl =>
    le_trans (Nat.le_add_left _ _) (floor_add_bL32_le t ht0 ht hm hε hε2 n ⟨l, hl⟩)
  have heb : ∀ l < k, eL32 t m ε n l ≤ bL32 t m ε n (l + 1) := fun l _ => by
    unfold bL32 eL32
    apply Nat.floor_le_floor
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  unfold evC32
  rw [gapped_blocks h k _ _ hbe heb, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_le_prod' fun i _ => measure_mono fun ω hω => ?_
  simp only [mem_setOf_eq, evQ32] at hω ⊢
  have hai : aN32 a i = a i := by simp [aN32]
  rw [hai]
  refine le_trans hω (sum_Ioc_mono _ _ le_rfl ?_)
  have := floor_add_bL32_le t ht0 ht hm hε hε2 n i
  omega

lemma evC32_subset (U : ℕ → Ω → ℝ) (p : ℝ) {k : ℕ} (t : Fin (k + 1) → ℝ) (a : Fin k → ℝ)
    {m ε : ℝ} (n : ℕ) :
    evC32 U p t a m ε n ∩ good32 U m ε t n ⊆ evA32 U p t a n := by
  rintro ω ⟨hC, hG⟩
  intro i
  have h1 := hC i i.isLt
  have hai : aN32 a i = a i := by simp [aN32]
  rw [hai] at h1
  refine le_trans h1 (sum_Ioc_mono _ _ ?_ ?_)
  · unfold bL32
    rw [tN32_cs]
    exact Nat.le_floor (hG i.castSucc).2
  · unfold eL32
    rw [tN32_s]
    calc ⌊(n : ℝ) * (t i.succ / m - ε)⌋₊ ≤ ⌊((Ncount (chain U ω) (n * t i.succ) : ℕ) : ℝ)⌋₊ :=
          Nat.floor_le_floor (hG i.succ).1
      _ = _ := Nat.floor_natCast _

/-- **Lower bound for fixed `ε`.** -/
theorem lower_fixed32 {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) {k : ℕ}
    (t : Fin (k + 1) → ℝ) (ht0 : t 0 = 0) (ht : StrictMono t) (a : Fin k → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hm : 0 < mT32 P U)
    (hε2 : ∀ i : Fin k, 2 * ε < (t i.succ - t i.castSucc) / mT32 P U) (r : Fin k → ℝ)
    (hr : ∀ i, ((-r i : ℝ) : EReal) ≤ liminf (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
      (P (evQ32 U p ((t i.succ - t i.castSucc) / mT32 P U - 2 * ε) (a i) n))) atTop) :
    ((-∑ i, r i : ℝ) : EReal) ≤
      liminf (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P (evA32 U p t a n))) atTop := by
  haveI := h.isProbability
  have hs := tendsto_speed h.p_pos
  set m := mT32 P U
  set R := ∑ i, r i
  apply le_liminf_of_eventually
  intro η hη
  set η' := η / (4 * ((k : ℝ) + 1))
  have hη' : 0 < η' := by positivity
  set C0 : ℝ := ∑ i : Fin k, (-r i - η')
  have hC0 : C0 = -R - k * η' := by
    simp [C0, R, Finset.sum_sub_distrib, Finset.card_univ]
  have hkη : (k : ℝ) * η' ≤ η / 4 := by
    simp only [η']
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hQ : ∀ᶠ n : ℕ in atTop, ∀ i, ((-r i - η' : ℝ) : EReal) ≤ speedLog ((n : ℝ) ^ alpha p)
      (P (evQ32 U p ((t i.succ - t i.castSucc) / m - 2 * ε) (a i) n)) :=
    eventually_all.mpr fun i => eventually_ge_of_le_liminf (hr i) hη'
  have hG := good32_compl h t (nonneg_of_strictMono ht0 ht) hε (C0 - 1)
  have hlog2 : ∀ᶠ n : ℕ in atTop, Real.log 2 / (n : ℝ) ^ alpha p ≤ η / 4 :=
    (tendsto_const_nhds.div_atTop hs).eventually (ge_mem_nhds (by positivity))
  have hsl : ∀ᶠ n : ℕ in atTop, Real.log 2 ≤ (n : ℝ) ^ alpha p := hs.eventually_ge_atTop _
  filter_upwards [hQ, hG, hlog2, hsl, speed_pos h.p_pos] with n e1 e2 e3 e4 e5
  set s := (n : ℝ) ^ alpha p
  have hC : ENNReal.ofReal (Real.exp (s * C0)) ≤ P (evC32 U p t a m ε n) :=
    le_trans (exp_le_prod e5 Finset.univ fun i _ => e1 i)
      (evC32_prob h t ht0 ht a hm hε hε2 n)
  have hGb : P (good32 U m ε t n)ᶜ ≤ ENNReal.ofReal (Real.exp (s * (C0 - 1))) :=
    le_exp_of_speedLog_le e5 e2
  have hCA : P (evC32 U p t a m ε n) ≤ P (evA32 U p t a n) + P (good32 U m ε t n)ᶜ := by
    calc P (evC32 U p t a m ε n)
        ≤ P (evC32 U p t a m ε n ∩ good32 U m ε t n) + P (evC32 U p t a m ε n \ good32 U m ε t n) :=
          measure_le_inter_add_diff _ _ _
      _ ≤ _ := by
          gcongr
          · exact evC32_subset U p t a n
          · exact diff_subset_compl _ _
  have hA : ENNReal.ofReal (Real.exp (s * (C0 - Real.log 2 / s))) ≤ P (evA32 U p t a n) := by
    have hAt : P (evA32 U p t a n) ≠ ⊤ := measure_ne_top _ _
    have key : Real.exp (s * C0) ≤ (P (evA32 U p t a n)).toReal + Real.exp (s * (C0 - 1)) := by
      have := le_trans hC (le_trans hCA (add_le_add (le_refl _) hGb))
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hAt, ENNReal.ofReal_ne_top⟩) this
      rwa [ENNReal.toReal_add hAt ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
    have hsplit : Real.exp (s * (C0 - 1)) = Real.exp (s * C0) * Real.exp (-s) := by
      rw [← Real.exp_add]; ring_nf
    have hhalf : Real.exp (-s) ≤ 1 / 2 := by
      have : Real.exp (-s) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg (Real.log 2), Real.exp_log (by norm_num)] at this
      linarith
    have heq : Real.exp (s * (C0 - Real.log 2 / s)) = Real.exp (s * C0) / 2 := by
      rw [show s * (C0 - Real.log 2 / s) = s * C0 - Real.log 2 by field_simp, Real.exp_sub,
        Real.exp_log (by norm_num)]
    rw [heq, ENNReal.ofReal_le_iff_le_toReal hAt]
    have hpos := Real.exp_pos (s * C0)
    nlinarith
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (le_speedLog_of_exp_le e5 hA)
  have : Real.log 2 / s ≤ η / 4 := e3
  linarith

end ReflectedRWLDP.SamplePath

end Sec_L32e

section Sec_L32f

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

lemma ereal_mul_ofReal {B : ℝ≥0∞} (hB : B ≠ ⊤) {y : ℝ} (hy : 0 ≤ y) :
    -((B * ENNReal.ofReal y : ℝ≥0∞) : EReal) = ((-(B.toReal * y) : ℝ) : EReal) := by
  rw [← ENNReal.ofReal_toReal hB, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    EReal.coe_ennreal_ofReal, max_eq_left (by exact_mod_cast mul_nonneg ENNReal.toReal_nonneg hy),
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg, EReal.coe_neg]

/-- The rate of one block as a real function of the excess. -/
noncomputable def F32 (B : ℝ) (α : ℝ) (x : ℝ) : ℝ := B * (max x 0) ^ α

lemma F32_continuous (B : ℝ) {α : ℝ} (hα : 0 ≤ α) : Continuous (F32 B α) :=
  continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ => Or.inr hα)

lemma mT32_ge_one {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    1 ≤ mT32 P U := by
  obtain ⟨h1, h2, _⟩ := cycle_means P U p h
  unfold mT32
  have := ENNReal.toReal_mono h2.ne h1
  simpa using this

lemma lam_eq {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} :
    lam P U p = (∫⁻ ω, W (chain U ω) p 1 ∂P).toReal / mT32 P U := by
  unfold lam mT32; rw [ENNReal.toReal_div]

/-- Continuity in `ε` of the total exponent. -/
lemma exists_eps_close {k : ℕ} (g : ℝ → Fin k → ℝ) (hg : ∀ i, Continuous fun ε => g ε i)
    (c : ℝ) (hc : 0 < c) {η : ℝ} (hη : 0 < η) :
    ∃ ε, 0 < ε ∧ ε < c ∧ |∑ i, g ε i - ∑ i, g 0 i| < η := by
  have hcont : Continuous fun ε => ∑ i, g ε i := continuous_finset_sum _ fun i _ => hg i
  have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), |∑ i, g ε i - ∑ i, g 0 i| < η := by
    have := (hcont.tendsto 0).eventually (Metric.ball_mem_nhds (∑ i, g 0 i) hη)
    filter_upwards [this] with ε hε
    rwa [Real.dist_eq] at hε
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |∑ i, g ε i - ∑ i, g 0 i| < η ∧ ε ∈ Ioo 0 c :=
    (eventually_nhdsWithin_of_eventually_nhds h1).and (Ioo_mem_nhdsGT hc)
  obtain ⟨ε, hε, hε2⟩ := h2.exists
  exact ⟨ε, hε2.1, hε2.2, hε⟩

theorem lemma_3_2_proof {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ}
    (h : Standing P U p) (k : ℕ) (t : Fin (k + 1) → ℝ) (ht0 : t 0 = 0)
    (ht : StrictMono t) (a : Fin k → ℝ) :
    limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ∀ i : Fin k, ENNReal.ofReal (n * a i) ≤
          ∑ j ∈ Finset.Ioc (Ncount (chain U ω) (n * t i.castSucc))
            (Ncount (chain U ω) (n * t i.succ)), W (chain U ω) p j})) atTop ≤
      -((Bstar P U p 0 * ∑ i : Fin k,
          ENNReal.ofReal ((max (a i - lam P U p * (t i.succ - t i.castSucc)) 0) ^ alpha p)
        : ℝ≥0∞) : EReal) ∧
    -((Bstar P U p 0 * ∑ i : Fin k,
          ENNReal.ofReal ((max (a i - lam P U p * (t i.succ - t i.castSucc)) 0) ^ alpha p)
        : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ∀ i : Fin k, ENNReal.ofReal (n * a i) ≤
          ∑ j ∈ Finset.Ioc (Ncount (chain U ω) (n * t i.castSucc))
            (Ncount (chain U ω) (n * t i.succ)), W (chain U ω) p j})) atTop := by
  have hα := alpha_pos' h.p_pos
  set B := Bstar P U p 0
  have hB : B ≠ ⊤ := (Bstar_finite P U p h 0 le_rfl).ne
  set m := mT32 P U with hmdef
  have hm : 0 < m := lt_of_lt_of_le one_pos (mT32_ge_one h)
  set mW := (∫⁻ ω, W (chain U ω) p 1 ∂P).toReal with hmWdef
  set Fb := F32 B.toReal (alpha p)
  have hF : Continuous Fb := F32_continuous _ hα.le
  have hconv : ∀ x : ℝ, -((B * ENNReal.ofReal ((max x 0) ^ alpha p) : ℝ≥0∞) : EReal) =
      ((-Fb x : ℝ) : EReal) := fun x =>
    ereal_mul_ofReal hB (Real.rpow_nonneg (le_max_right _ _) _)
  -- the target exponent
  have htarget : -((B * ∑ i : Fin k,
      ENNReal.ofReal ((max (a i - lam P U p * (t i.succ - t i.castSucc)) 0) ^ alpha p)
        : ℝ≥0∞) : EReal) = ((-∑ i : Fin k, Fb (a i - ((t i.succ - t i.castSucc) / m + 2 * 0) * mW)
          : ℝ) : EReal) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (le_max_right _ _) _)]
    rw [ereal_mul_ofReal hB (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (le_max_right _ _) _)]
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fb, F32]
    rw [lam_eq, ← hmdef, ← hmWdef]
    congr 3
    ring
  have hevA : ∀ n : ℕ, {ω | ∀ i : Fin k, ENNReal.ofReal (n * a i) ≤
      ∑ j ∈ Finset.Ioc (Ncount (chain U ω) (n * t i.castSucc))
        (Ncount (chain U ω) (n * t i.succ)), W (chain U ω) p j} = evA32 U p t a n := fun n => rfl
  simp only [hevA]
  rw [htarget]
  have hΔ : ∀ i : Fin k, 0 < (t i.succ - t i.castSucc) / m := fun i =>
    div_pos (by linarith [ht (Fin.castSucc_lt_succ (i := i))]) hm
  constructor
  · -- upper bound
    set g : ℝ → Fin k → ℝ := fun ε i => Fb (a i - ((t i.succ - t i.castSucc) / m + 2 * ε) * mW)
    have hg : ∀ i, Continuous fun ε => g ε i := fun i => hF.comp (by fun_prop)
    have hfix : ∀ ε : ℝ, 0 < ε → limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P (evA32 U p t a n))) atTop ≤ ((-∑ i, g ε i : ℝ) : EReal) := by
      intro ε hε
      refine upper_fixed32 h t ht0 ht a hε hm (fun i => g ε i) fun i => ?_
      have := cycle_sum_upper P U p h ((t i.succ - t i.castSucc) / m + 2 * ε) (a i)
        (by linarith [hΔ i])
      rw [hconv, ← hmWdef] at this
      exact this
    apply ereal_le_of_forall_pos
    intro η hη
    obtain ⟨ε, hε, -, hclose⟩ := exists_eps_close g hg 1 one_pos hη
    refine le_trans (hfix ε hε) (EReal.coe_le_coe_iff.mpr ?_)
    have := (abs_lt.mp hclose).1
    simp only [g] at this ⊢
    linarith
  · -- lower bound
    set g : ℝ → Fin k → ℝ := fun ε i => Fb (a i - ((t i.succ - t i.castSucc) / m - 2 * ε) * mW)
    have hg : ∀ i, Continuous fun ε => g ε i := fun i => hF.comp (by fun_prop)
    have hfix : ∀ ε : ℝ, 0 < ε → (∀ i : Fin k, 2 * ε < (t i.succ - t i.castSucc) / m) →
        ((-∑ i, g ε i : ℝ) : EReal) ≤ liminf (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
          (P (evA32 U p t a n))) atTop := by
      intro ε hε hε2
      refine lower_fixed32 h t ht0 ht a hε hm hε2 (fun i => g ε i) fun i => ?_
      have := cycle_sum_lower P U p h ((t i.succ - t i.castSucc) / m - 2 * ε) (a i)
        (by linarith [hε2 i])
      rw [hconv, ← hmWdef] at this
      exact this
    -- a uniform positive bound for `ε`
    obtain ⟨c, hc, hcle⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i : Fin k, 2 * c ≤ (t i.succ - t i.castSucc) / m := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; exact ⟨1, one_pos, fun i => Fin.elim0 i⟩
      · haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
        refine ⟨(Finset.univ.inf' Finset.univ_nonempty fun i : Fin k => (t i.succ - t i.castSucc) / m) / 2,
          ?_, fun i => ?_⟩
        · apply half_pos
          rw [Finset.lt_inf'_iff]
          exact fun i _ => hΔ i
        · have := Finset.inf'_le (fun i : Fin k => (t i.succ - t i.castSucc) / m) (Finset.mem_univ i)
          linarith
    apply ereal_ge_of_forall_pos
    intro η hη
    have hg0 : ∀ i, g 0 i = Fb (a i - ((t i.succ - t i.castSucc) / m + 2 * 0) * mW) := fun i => by
      simp [g]
    obtain ⟨ε, hε, hεc, hclose⟩ := exists_eps_close g hg c hc hη
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (hfix ε hε fun i => by linarith [hcle i])
    have := (abs_lt.mp hclose).2
    simp only [hg0] at this
    linarith

end ReflectedRWLDP.SamplePath

end Sec_L32f

open ReflectedRWLDP.SamplePath in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) (k : ℕ) (hk : 0 < k) (t : Fin (k + 1) → ℝ) (ht0 : t 0 = 0)
    (ht : StrictMono t) (a : Fin k → ℝ) :
    limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ∀ i : Fin k, ENNReal.ofReal (n * a i) ≤
          ∑ j ∈ Finset.Ioc (Ncount (chain U ω) (n * t i.castSucc))
            (Ncount (chain U ω) (n * t i.succ)), W (chain U ω) p j})) atTop ≤
      -((Bstar P U p 0 * ∑ i : Fin k,
          ENNReal.ofReal ((max (a i - lam P U p * (t i.succ - t i.castSucc)) 0) ^ alpha p)
        : ℝ≥0∞) : EReal) ∧
    -((Bstar P U p 0 * ∑ i : Fin k,
          ENNReal.ofReal ((max (a i - lam P U p * (t i.succ - t i.castSucc)) 0) ^ alpha p)
        : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ∀ i : Fin k, ENNReal.ofReal (n * a i) ≤
          ∑ j ∈ Finset.Ioc (Ncount (chain U ω) (n * t i.castSucc))
            (Ncount (chain U ω) (n * t i.succ)), W (chain U ω) p j})) atTop :=
  lemma_3_2_proof h k t ht0 ht a
