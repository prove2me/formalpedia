-- Prove2me | solution 1 for ReputationExit.single_crossing_smooth_noise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:25:11.691904+00:00
-- url     : https://prove2.me/submissions/9e11a7af-bd5e-45b3-9c9b-439169d6077c

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Theorems.hex_88.hex_01.Thm_ReputationExit_crossing_localization
import Theorems.hex_7f.hex_d8.Thm_ReputationExit_threshold_small_noise
import Theorems.hex_bb.hex_16.Thm_ReputationExit_cutoff_threshold
import Theorems.hex_87.hex_57.Thm_ReputationExit_gain_cost_difference
import Theorems.hex_26.hex_3c.Thm_ReputationExit_cutoff_gain_continuous

set_option autoImplicit false
set_option maxHeartbeats 1000000



namespace ReputationExit

open MeasureTheory Set

lemma ratio_alg {a W ag Wg M : ℝ} (ha : 0 ≤ a) (haW : a ≤ W) (hag : |ag| ≤ M) (hWg : |Wg| ≤ M)
    (hMW : M < W) :
    |(a + ag) / (W + Wg) - a / W| ≤ 2 * M / (W - M) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hag
  have hW : 0 < W := by linarith
  have hWWg : W - M ≤ W + Wg := by linarith [neg_abs_le Wg]
  have hden : 0 < W + Wg := by linarith
  have hWM : 0 < W - M := by linarith
  rw [div_sub_div _ _ hden.ne' hW.ne', abs_div, abs_of_pos (mul_pos hden hW)]
  rw [div_le_div_iff₀ (mul_pos hden hW) hWM]
  have h1 : |(a + ag) * W - (W + Wg) * a| ≤ 2 * W * M := by
    have e : (a + ag) * W - (W + Wg) * a = W * ag - a * Wg := by ring
    rw [e]
    calc |W * ag - a * Wg| ≤ |W * ag| + |a * Wg| := abs_sub _ _
      _ = W * |ag| + a * |Wg| := by rw [abs_mul, abs_mul, abs_of_pos hW, abs_of_nonneg ha]
      _ ≤ W * M + W * M := by
          gcongr
      _ = 2 * W * M := by ring
  calc |(a + ag) * W - (W + Wg) * a| * (W - M) ≤ 2 * W * M * (W - M) :=
        mul_le_mul_of_nonneg_right h1 hWM.le
    _ ≤ 2 * W * M * (W + Wg) := mul_le_mul_of_nonneg_left hWWg (by positivity)
    _ = 2 * M * ((W + Wg) * W) := by ring

/-- **Perturbation of a normalized weight.** Reweighting a finite positive weight `w` by `1 + g`
moves the normalized mass of every measurable set by at most `2M/(W-M)`, where `W = ∫ w` and
`M = ∫ w|g| < W`. -/
theorem ratio_perturbation_main {μ : Measure ℝ} (w g : ℝ → ℝ) (S : Set ℝ) (hS : MeasurableSet S)
    (hw : ∀ x, 0 ≤ w x) (hwi : Integrable w μ) (hwg : Integrable (fun x => w x * g x) μ)
    (hMW : ∫ x, w x * |g x| ∂μ < ∫ x, w x ∂μ) :
    |(∫ x in S, w x * (1 + g x) ∂μ) / (∫ x, w x * (1 + g x) ∂μ) -
        (∫ x in S, w x ∂μ) / (∫ x, w x ∂μ)| ≤
      2 * (∫ x, w x * |g x| ∂μ) / ((∫ x, w x ∂μ) - ∫ x, w x * |g x| ∂μ) := by
  have habs : Integrable (fun x => w x * |g x|) μ := by
    have := hwg.norm
    refine this.congr (Filter.Eventually.of_forall (fun x => ?_))
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw x)]
  have e1 : ∀ T : Set ℝ, ∫ x in T, w x * (1 + g x) ∂μ =
      (∫ x in T, w x ∂μ) + ∫ x in T, w x * g x ∂μ := by
    intro T
    rw [← integral_add hwi.integrableOn hwg.integrableOn]
    congr 1; funext x; ring
  have e2 : ∫ x, w x * (1 + g x) ∂μ = (∫ x, w x ∂μ) + ∫ x, w x * g x ∂μ := by
    have := e1 univ; simpa only [Measure.restrict_univ] using this
  rw [e1, e2]
  apply ratio_alg
  · exact setIntegral_nonneg hS (fun x _ => hw x)
  · exact setIntegral_le_integral hwi (Filter.Eventually.of_forall hw)
  · calc |∫ x in S, w x * g x ∂μ| ≤ ∫ x in S, |w x * g x| ∂μ := abs_integral_le_integral_abs
      _ = ∫ x in S, w x * |g x| ∂μ := by
          congr 1; funext x; rw [abs_mul, abs_of_nonneg (hw x)]
      _ ≤ ∫ x, w x * |g x| ∂μ := setIntegral_le_integral habs
          (Filter.Eventually.of_forall (fun x => mul_nonneg (hw x) (abs_nonneg _)))
  · calc |∫ x, w x * g x ∂μ| ≤ ∫ x, |w x * g x| ∂μ := abs_integral_le_integral_abs
      _ = ∫ x, w x * |g x| ∂μ := by
          congr 1; funext x; rw [abs_mul, abs_of_nonneg (hw x)]
  · exact hMW

end ReputationExit



namespace ReputationExit

open MeasureTheory Set Filter Topology

noncomputable section

/-- The relative distortion of the prior under a translation by `h`, after removing the linear
trend `b`. -/
def shiftDist (G : RegimeGame) (h b θ : ℝ) : ℝ := G.p (θ + h) / (Real.exp (b * h) * G.p θ) - 1

lemma shift_set_integral (F : ℝ → ℝ) (a h : ℝ) :
    ∫ θ in Iic (a - h), F (θ + h) = ∫ θ in Iic a, F θ := by
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  have e : (Iic (a - h)).indicator (fun θ => F (θ + h)) =
      fun θ => (Iic a).indicator F (θ + h) := by
    funext θ
    by_cases hθ : θ ≤ a - h
    · rw [indicator_of_mem (show θ ∈ Iic (a - h) from hθ),
        indicator_of_mem (show θ + h ∈ Iic a from by simp only [mem_Iic]; linarith)]
    · rw [indicator_of_notMem (show θ ∉ Iic (a - h) from hθ),
        indicator_of_notMem (show θ + h ∉ Iic a from by simp only [mem_Iic]; push Not at hθ ⊢; linarith)]
  rw [e, integral_add_right_eq_self (fun θ => (Iic a).indicator F θ) h]

/-- **Posterior at a shifted signal.** The posterior distribution function at the signal `y + h`
is the posterior at `y`, reweighted by `1 + g` with `g = shiftDist`, evaluated at `a - h`. -/
theorem cdf_shift_main (G : RegimeGame) {ς : ℝ} (hppos : ∀ x, 0 < G.p x) (y h a b : ℝ) :
    G.condCdfTheta ς (y + h) a =
      (∫ θ in Iic (a - h), G.postWeight ς y θ * (1 + shiftDist G h b θ)) /
        (∫ θ, G.postWeight ς y θ * (1 + shiftDist G h b θ)) := by
  set E := Real.exp (b * h) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have key : ∀ θ, G.postWeight ς y θ * (1 + shiftDist G h b θ) =
      G.postWeight ς (y + h) (θ + h) / E := by
    intro θ
    unfold RegimeGame.postWeight shiftDist
    have hp := (hppos θ).ne'
    rw [show y + h - (θ + h) = y - θ by ring]
    rw [hE]
    field_simp
    ring_nf
  simp_rw [key]
  rw [integral_div, integral_div, shift_set_integral (fun θ => G.postWeight ς (y + h) θ) a h,
    integral_add_right_eq_self (fun θ => G.postWeight ς (y + h) θ) h]
  unfold RegimeGame.condCdfTheta RegimeGame.postDensity
  rw [integral_div]
  by_cases hZ : ∫ t, G.postWeight ς (y + h) t = 0
  · rw [hZ]; simp
  · field_simp

/-- `|e^x - 1| ≤ 2|x|` for `|x| ≤ 1`. -/
lemma abs_exp_sub_one_le {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - 1| ≤ 2 * |x| := by
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0] at hx ⊢
    rw [abs_of_nonneg (by linarith [Real.add_one_le_exp x])]
    have := Real.exp_bound' (x := x) h0 hx (n := 1) (by norm_num)
    have h2 : Real.exp x ≤ 1 + x + x ^ 2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg h0]; exact hx)
      have h3 := le_abs_self (Real.exp x - 1 - x)
      linarith
    nlinarith
  · rw [abs_of_nonpos h0] at hx ⊢
    rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.2 h0])]
    linarith [Real.add_one_le_exp x]

end

end ReputationExit



namespace ReputationExit.T5

open MeasureTheory Set Filter Topology

noncomputable section

variable {q : ℝ → ℝ} {ς : ℝ} {qS' : ℝ}

lemma ker_univ (hς : 0 < ς) (hq1 : ∫ x, q x = 1) (y : ℝ) : ∫ θ, q ((y - θ) / ς) = ς := by
  rw [integral_sub_left_eq_self (fun s => q (s / ς)) (volume : Measure ℝ) y,
    Measure.integral_comp_div, hq1, abs_of_pos hς, smul_eq_mul, mul_one]

lemma ker_Ioi (hς : 0 < ς) (x t : ℝ) :
    ∫ θ in Ioi t, q ((x - θ) / ς) = ς * ∫ u in Iio ((x - t) / ς), q u := by
  set a := (x - t) / ς
  have e : ∀ θ, (Ioi t).indicator (fun θ => q ((x - θ) / ς)) θ =
      (fun y => (Iio a).indicator q (y / ς)) (x - θ) := by
    intro θ
    have : θ ∈ Ioi t ↔ (x - θ) / ς ∈ Iio a := by
      simp only [mem_Ioi, mem_Iio, a]
      rw [div_lt_div_iff_of_pos_right hς]; constructor <;> intro h <;> linarith
    by_cases h : θ ∈ Ioi t
    · show _ = (Iio a).indicator q ((x - θ) / ς)
      rw [indicator_of_mem h, indicator_of_mem (this.1 h)]
    · show _ = (Iio a).indicator q ((x - θ) / ς)
      rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.2 h'))]
  rw [← integral_indicator measurableSet_Ioi]
  simp_rw [e]
  rw [integral_sub_left_eq_self (fun y => (Iio a).indicator q (y / ς)) volume x,
    Measure.integral_comp_div, integral_indicator measurableSet_Iio, abs_of_pos hς, smul_eq_mul]

lemma ker_Iic (hς : 0 < ς) (x t : ℝ) :
    ∫ θ in Iic t, q ((x - θ) / ς) = ς * ∫ u in Ici ((x - t) / ς), q u := by
  set a := (x - t) / ς
  have e : ∀ θ, (Iic t).indicator (fun θ => q ((x - θ) / ς)) θ =
      (fun y => (Ici a).indicator q (y / ς)) (x - θ) := by
    intro θ
    have : θ ∈ Iic t ↔ (x - θ) / ς ∈ Ici a := by
      simp only [mem_Iic, mem_Ici, a]
      rw [div_le_div_iff_of_pos_right hς]; constructor <;> intro h <;> linarith
    by_cases h : θ ∈ Iic t
    · show _ = (Ici a).indicator q ((x - θ) / ς)
      rw [indicator_of_mem h, indicator_of_mem (this.1 h)]
    · show _ = (Ici a).indicator q ((x - θ) / ς)
      rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.2 h'))]
  rw [← integral_indicator measurableSet_Iic]
  simp_rw [e]
  rw [integral_sub_left_eq_self (fun y => (Ici a).indicator q (y / ς)) volume x,
    Measure.integral_comp_div, integral_indicator measurableSet_Ici, abs_of_pos hς, smul_eq_mul]

lemma ker_int (hς : 0 < ς) (hqi : Integrable q) (y : ℝ) :
    Integrable (fun θ => q ((y - θ) / ς)) := by
  have h1 : Integrable (fun θ : ℝ => q (θ / ς)) := hqi.comp_div hς.ne'
  have h2 := h1.comp_sub_left y
  exact h2

/-- Kernel mass outside `[y-s, y+s]`. -/
lemma ker_far (hς : 0 < ς) (hqi : Integrable q) (y : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ θ in (Icc (y - s) (y + s))ᶜ, q ((y - θ) / ς) =
      ς * ((∫ u in Ici (s / ς), q u) + ∫ u in Iio (-s / ς), q u) := by
  have hk := ker_int hς hqi y
  have hc : (Icc (y - s) (y + s))ᶜ = Iio (y - s) ∪ Ioi (y + s) := by
    ext θ; simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
  have hd : Disjoint (Iio (y - s)) (Ioi (y + s)) := by
    rw [Set.disjoint_left]; intro θ h1 h2
    simp only [mem_Iio, mem_Ioi] at h1 h2
    linarith
  rw [hc, setIntegral_union hd measurableSet_Ioi hk.integrableOn hk.integrableOn,
    ← integral_Iic_eq_integral_Iio, ker_Iic hς, ker_Ioi hς]
  rw [show (y - (y - s)) / ς = s / ς by ring, show (y - (y + s)) / ς = -s / ς by ring]
  ring

/-- Integrability of the posterior weight. -/
lemma pw_integrable (G : RegimeGame) (hς : 0 < ς) (hqc : Continuous G.q) (hqS : ∀ x, G.q x ≤ qS')
    (hqpos : ∀ x, 0 < G.q x) (hpi : Integrable G.p) (y : ℝ) : Integrable (G.postWeight ς y) := by
  unfold RegimeGame.postWeight
  refine hpi.mul_bdd (c := qS') ?_ (Eventually.of_forall (fun θ => ?_))
  · exact (hqc.comp ((continuous_const.sub continuous_id).div_const ς)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (hqpos _)]; exact hqS _

end

end ReputationExit.T5



namespace ReputationExit.P5

open MeasureTheory Set Filter Topology

noncomputable section

/-- `Q(t) = ∫_{(-∞,t)} q`. -/
def Qc (q : ℝ → ℝ) (t : ℝ) : ℝ := ∫ e in Iic t, q e

variable {q : ℝ → ℝ}

lemma Qc_sub (hqi : Integrable q) (a b : ℝ) : Qc q b - Qc q a = ∫ e in a..b, q e :=
  intervalIntegral.integral_Iic_sub_Iic hqi.integrableOn hqi.integrableOn

lemma Qc_cont (hqi : Integrable q) : Continuous (Qc q) := by
  have e : Qc q = fun b => Qc q 0 + ∫ e in (0 : ℝ)..b, q e := by
    funext b; rw [← Qc_sub hqi]; ring
  rw [e]
  exact continuous_const.add (intervalIntegral.continuous_primitive
    (fun a b => hqi.intervalIntegrable) 0)

lemma Qc_strictMono (hqi : Integrable q) (hqpos : ∀ x, 0 < q x) : StrictMono (Qc q) := by
  intro a b hab
  have := intervalIntegral.intervalIntegral_pos_of_pos_on hqi.intervalIntegrable
    (fun x _ => hqpos x) hab
  rw [← Qc_sub hqi] at this; linarith

lemma Qc_nonneg (hqpos : ∀ x, 0 < q x) (t : ℝ) : 0 ≤ Qc q t :=
  setIntegral_nonneg measurableSet_Iic (fun x _ => (hqpos x).le)

lemma Qc_le_one (hqi : Integrable q) (hqpos : ∀ x, 0 < q x) (hq1 : ∫ x, q x = 1) (t : ℝ) :
    Qc q t ≤ 1 := by
  rw [← hq1]
  exact setIntegral_le_integral hqi (Eventually.of_forall (fun x => (hqpos x).le))

/-- The aggregate attack against a cutoff profile. -/
lemma attack_cutoff (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (x θ : ℝ) :
    G.attackMass ς (RegimeGame.cutoff x).1 θ = Qc G.q ((x - θ) / ς) := by
  unfold RegimeGame.attackMass RegimeGame.cutoff Qc
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
  congr 1; funext e
  simp only [Set.indicator, Set.mem_Iio]
  have : θ + ς * e < x ↔ e < (x - θ) / ς := by
    rw [lt_div_iff₀ hς]; constructor <;> intro h <;> linarith
  by_cases h : e < (x - θ) / ς
  · rw [if_pos (this.2 h), if_pos h, one_mul]
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h, zero_mul]

/-- **Regime-change threshold of a cutoff profile.** If every dissident attacks exactly below
the signal `x`, the regime falls (`θ ≤ A(θ)`) exactly at the strengths `θ ≤ θ̂(x)`, and the
threshold `θ̂` is strictly increasing in the cutoff. -/
theorem cutoff_threshold (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqpos : ∀ x, 0 < G.q x)
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) :
    ∃ θh : ℝ → ℝ, StrictMono θh ∧
      ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x := by
  -- `φ_x(θ) = Q((x-θ)/ς) - θ` is continuous and strictly decreasing
  set φ : ℝ → ℝ → ℝ := fun x θ => Qc G.q ((x - θ) / ς) - θ with hφ
  have hanti : ∀ x, StrictAnti (φ x) := by
    intro x a b hab
    have : (x - b) / ς < (x - a) / ς := div_lt_div_of_pos_right (by linarith) hς
    have := Qc_strictMono hqi hqpos this
    simp only [hφ]; linarith
  have hcont : ∀ x, Continuous (φ x) := fun x =>
    ((Qc_cont hqi).comp ((continuous_const.sub continuous_id).div_const ς)).sub continuous_id
  have hroot : ∀ x, ∃ θ, φ x θ = 0 := by
    intro x
    have h1 : 0 ≤ φ x (-1) := by
      simp only [hφ]; linarith [Qc_nonneg hqpos ((x - -1) / ς)]
    have h2 : φ x 2 ≤ 0 := by
      simp only [hφ]; linarith [Qc_le_one hqi hqpos hq1 ((x - 2) / ς)]
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' (show (-1 : ℝ) ≤ 2 by norm_num)
      (hcont x).continuousOn ⟨h2, h1⟩
    exact ⟨θ, hθ⟩
  choose θh hθh using hroot
  have hiff : ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh x := by
    intro x θ
    rw [attack_cutoff G hς]
    have : θ ≤ Qc G.q ((x - θ) / ς) ↔ 0 ≤ φ x θ := by
      simp only [hφ]; constructor <;> intro h <;> linarith
    rw [this, ← hθh x]
    exact (hanti x).le_iff_ge
  refine ⟨θh, fun x y hxy => ?_, hiff⟩
  -- `θ̂(x) < θ̂(y)`
  have h1 : φ y (θh x) > 0 := by
    have hx := hθh x
    have : (x - θh x) / ς < (y - θh x) / ς := div_lt_div_of_pos_right (by linarith) hς
    have := Qc_strictMono hqi hqpos this
    simp only [hφ] at hx ⊢; linarith
  by_contra hle; push Not at hle
  have := (hanti y).antitone hle
  rw [hθh y] at this; linarith

end

end ReputationExit.P5



namespace ReputationExit.SN

open MeasureTheory Set Filter Topology P5 T5

noncomputable section

lemma cv (F : ℝ → ℝ) {ς : ℝ} (hς : 0 < ς) (y : ℝ) :
    ∫ θ, F ((y - θ) / ς) = ς * ∫ u, F u := by
  rw [integral_sub_left_eq_self (fun s => F (s / ς)) (volume : Measure ℝ) y,
    Measure.integral_comp_div, abs_of_pos hς, smul_eq_mul]

lemma cv_int {F : ℝ → ℝ} (hF : Integrable F) {ς : ℝ} (hς : 0 < ς) (y : ℝ) :
    Integrable (fun θ => F ((y - θ) / ς)) :=
  (hF.comp_div hς.ne').comp_sub_left y

/-- Global bound on the deviation of a bounded positive function from its tangent line. -/
lemma dbound {p : ℝ → ℝ} {θc p0 d ε r pS : ℝ} (hr : 0 < r) (hp0 : 0 ≤ p0)
    (hpS : ∀ x, p x ≤ pS) (hpnn : ∀ x, 0 ≤ p x)
    (hnear : ∀ θ, |θ - θc| < r → |p θ - p0 - d * (θ - θc)| ≤ ε * |θ - θc|) (hε : 0 ≤ ε) :
    ∀ θ, |p θ - p0 - d * (θ - θc)| ≤
      ε * |θ - θc| + (pS + p0 + |d| * r) / r ^ 2 * (θ - θc) ^ 2 := by
  intro θ
  have hpS0 : 0 ≤ pS := (hpnn 0).trans (hpS 0)
  by_cases h : |θ - θc| < r
  · have := hnear θ h
    have : 0 ≤ (pS + p0 + |d| * r) / r ^ 2 * (θ - θc) ^ 2 := by positivity
    linarith
  · push Not at h
    set t := |θ - θc| with ht
    have ht2 : (θ - θc) ^ 2 = t ^ 2 := (sq_abs _).symm
    have h1 : |p θ - p0 - d * (θ - θc)| ≤ pS + p0 + |d| * t := by
      calc |p θ - p0 - d * (θ - θc)| ≤ |p θ| + |p0| + |d * (θ - θc)| := by
            have := abs_sub (p θ - p0) (d * (θ - θc))
            have := abs_sub (p θ) p0
            linarith
        _ ≤ pS + p0 + |d| * t := by
            rw [abs_of_nonneg (hpnn θ), abs_of_nonneg hp0, abs_mul]; linarith [hpS θ]
    have h2 : pS + p0 + |d| * t ≤ (pS + p0 + |d| * r) / r ^ 2 * (θ - θc) ^ 2 := by
      rw [ht2, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hd := abs_nonneg d
      have hrt : r ≤ t := h
      have e1 : (pS + p0) * r ^ 2 ≤ (pS + p0) * t ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrt 2) (by linarith)
      have e2 : |d| * t * r ^ 2 ≤ |d| * r * t ^ 2 := by
        have : t * r ^ 2 ≤ r * t ^ 2 := by
          nlinarith [mul_nonneg (mul_nonneg hr.le (hr.le.trans hrt)) (sub_nonneg.2 hrt)]
        nlinarith
      nlinarith
    have : 0 ≤ ε * t := mul_nonneg hε (abs_nonneg _)
    linarith

/-- Mean value bound for a shift of a density whose derivative decays like `|w|^{-4}`. -/
lemma q_shift {q q' : ℝ → ℝ} {A S : ℝ} (hqd : ∀ w, HasDerivAt q (q' w) w)
    (hq'A : ∀ w, |q' w| * (1 + w ^ 2) ^ 2 ≤ A) {s v : ℝ} (hs : 0 ≤ s) (hsS : s ≤ S) :
    |q (v + s) - q v| ≤ s * (A * (2 + 2 * S ^ 2) ^ 2) / (1 + v ^ 2) ^ 2 := by
  rcases hs.eq_or_lt with h0 | hpos
  · subst h0; simp
  obtain ⟨w, hw, hwe⟩ := exists_hasDerivAt_eq_slope q q' (show v < v + s by linarith)
    (fun x _ => (hqd x).continuousAt.continuousWithinAt) (fun x _ => hqd x)
  have he : q (v + s) - q v = q' w * s := by
    rw [hwe, show v + s - v = s by ring]; field_simp
  rw [he, abs_mul, abs_of_pos hpos, le_div_iff₀ (by positivity)]
  have hvw : 1 + v ^ 2 ≤ (2 + 2 * S ^ 2) * (1 + w ^ 2) := by
    have h1 : |v - w| ≤ S := by
      rw [abs_le]; constructor <;> linarith [hw.1, hw.2]
    have h2 : (v - w) ^ 2 ≤ S ^ 2 := by
      have := sq_abs (v - w); rw [← this]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (v + w), sq_nonneg w, sq_nonneg S, mul_nonneg (sq_nonneg S) (sq_nonneg w)]
  have hvw2 : (1 + v ^ 2) ^ 2 ≤ (2 + 2 * S ^ 2) ^ 2 * (1 + w ^ 2) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hvw 2
  have hA := hq'A w
  have hq0 := abs_nonneg (q' w)
  calc |q' w| * s * (1 + v ^ 2) ^ 2 ≤ |q' w| * s * ((2 + 2 * S ^ 2) ^ 2 * (1 + w ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hvw2 (by positivity)
    _ = s * (2 + 2 * S ^ 2) ^ 2 * (|q' w| * (1 + w ^ 2) ^ 2) := by ring
    _ ≤ s * (2 + 2 * S ^ 2) ^ 2 * A := mul_le_mul_of_nonneg_left hA (by positivity)
    _ = s * (A * (2 + 2 * S ^ 2) ^ 2) := by ring

lemma q_abs_le {q : ℝ → ℝ} {A : ℝ} (hqpos : ∀ x, 0 < q x) (hqA : ∀ w, q w * (1 + w ^ 2) ^ 2 ≤ A)
    (u : ℝ) : q u * |u| ≤ A * (1 + u ^ 2)⁻¹ := by
  have h1 : |u| ≤ 1 + u ^ 2 := by
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc q u * |u| * (1 + u ^ 2) ≤ q u * (1 + u ^ 2) * (1 + u ^ 2) := by
        have := (hqpos u).le
        have := mul_le_mul_of_nonneg_left h1 this
        nlinarith
    _ = q u * (1 + u ^ 2) ^ 2 := by ring
    _ ≤ A := hqA u

lemma q_sq_le {q : ℝ → ℝ} {A : ℝ} (hqpos : ∀ x, 0 < q x) (hqA : ∀ w, q w * (1 + w ^ 2) ^ 2 ≤ A)
    (u : ℝ) : q u * u ^ 2 ≤ A * (1 + u ^ 2)⁻¹ := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have := (hqpos u).le
  calc q u * u ^ 2 * (1 + u ^ 2) ≤ q u * (1 + u ^ 2) * (1 + u ^ 2) := by
        have : u ^ 2 ≤ 1 + u ^ 2 := by linarith
        have := mul_le_mul_of_nonneg_left this (hqpos u).le
        nlinarith
    _ = q u * (1 + u ^ 2) ^ 2 := by ring
    _ ≤ A := hqA u

lemma Ici_eq {q : ℝ → ℝ} (hqi : Integrable q) (hq1 : ∫ x, q x = 1) (z : ℝ) :
    ∫ u in Ici z, q u = 1 - Qc q z := by
  unfold Qc
  rw [integral_Ici_eq_integral_Ioi]
  have := integral_add_compl (μ := volume) (measurableSet_Iic (a := z)) hqi
  rw [compl_Iic, hq1] at this
  linarith

/-- The error functional `E` of the posterior-versus-kernel comparison. -/
def Err (d ε B2 A pmin ς η : ℝ) : ℝ :=
  ((|d| + ε) * ς * A * Real.pi + 2 * ε * η + B2 * (2 * ς ^ 2 * A * Real.pi + 3 * η ^ 2)) / pmin

lemma Err_nonneg {d ε B2 A pmin ς η : ℝ} (hε : 0 ≤ ε) (hB2 : 0 ≤ B2) (hA : 0 ≤ A) (hpmin : 0 < pmin)
    (hς : 0 ≤ ς) (hη : 0 ≤ η) : 0 ≤ Err d ε B2 A pmin ς η := by
  unfold Err
  have := abs_nonneg d
  have := Real.pi_pos
  positivity

/-- **Posterior versus kernel.** Near `θc`, the posterior with prior `p` differs from the posterior
under a flat prior by the error functional, and its normalizer is at least `p(y) ς / 2`. -/
theorem post_kernel (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqc : Continuous G.q)
    (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x) (hqi : Integrable G.q)
    (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p) {qS A : ℝ} (hqS : ∀ x, G.q x ≤ qS)
    (hqA : ∀ w, G.q w * (1 + w ^ 2) ^ 2 ≤ A)
    {θc p0 d ε B2 pmin y : ℝ} (hε : 0 ≤ ε) (hB2 : 0 ≤ B2) (hpmin : 0 < pmin) (hpy : pmin ≤ G.p y)
    (hD : ∀ θ, |G.p θ - p0 - d * (θ - θc)| ≤ ε * |θ - θc| + B2 * (θ - θc) ^ 2)
    (hE : Err d ε B2 A pmin ς |y - θc| ≤ 1 / 2) :
    (∀ t, |G.condCdfTheta ς y t - (1 - Qc G.q ((y - t) / ς))| ≤
      4 * Err d ε B2 A pmin ς |y - θc|) ∧
    G.p y * ς / 2 ≤ ∫ θ, G.postWeight ς y θ := by
  set η := |y - θc| with hη
  set E := Err d ε B2 A pmin ς η with hEdef
  have hA0 : 0 ≤ A := (mul_nonneg (hqpos 0).le (by positivity)).trans (hqA 0)
  have hE0 : 0 ≤ E := Err_nonneg hε hB2 hA0 hpmin hς.le (abs_nonneg _)
  set k : ℝ → ℝ := fun θ => G.q ((y - θ) / ς) with hk
  set g : ℝ → ℝ := fun θ => G.p θ / G.p y - 1 with hg
  have hpy0 : 0 < G.p y := hppos y
  have hki : Integrable k := ker_int hς hqi y
  have hk0 : ∀ θ, 0 ≤ k θ := fun θ => (hqpos _).le
  have hkU : ∫ θ, k θ = ς := ker_univ hς hq1 y
  have hpwi : Integrable (G.postWeight ς y) := pw_integrable G hς hqc hqS hqpos hpi y
  have hkg_eq : ∀ θ, k θ * g θ = G.postWeight ς y θ / G.p y - k θ := by
    intro θ; simp only [hk, hg, RegimeGame.postWeight]; field_simp
  have hkgi : Integrable (fun θ => k θ * g θ) := by
    simp_rw [hkg_eq]; exact (hpwi.div_const _).sub hki
  -- pointwise majorant
  set c1 : ℝ := ((|d| + ε) * ς + 2 * B2 * ς ^ 2) * A / pmin with hc1
  set c2 : ℝ := (2 * ε * η + 3 * B2 * η ^ 2) / pmin with hc2
  set Ψ : ℝ → ℝ := fun u => c1 * (1 + u ^ 2)⁻¹ + c2 * G.q u with hΨ
  have hΨi : Integrable Ψ := (integrable_inv_one_add_sq.const_mul c1).add (hqi.const_mul c2)
  have hΨint : ∫ u, Ψ u = ς * 0 + E * 1 - 0 := by
    simp only [hΨ]
    rw [integral_add (integrable_inv_one_add_sq.const_mul c1) (hqi.const_mul c2),
      integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq, hq1, hEdef]
    unfold Err; rw [hc1, hc2]; field_simp; ring
  have hpt : ∀ θ, k θ * |g θ| ≤ Ψ ((y - θ) / ς) := by
    intro θ
    set u := (y - θ) / ς with hu
    have hθy : θ - y = -(ς * u) := by rw [hu]; field_simp; ring
    have hθy' : |θ - y| = ς * |u| := by rw [hθy, abs_neg, abs_mul, abs_of_pos hς]
    have hθy2 : (θ - y) ^ 2 = ς ^ 2 * u ^ 2 := by rw [hθy]; ring
    have hDθ := hD θ
    have hDy := hD y
    rw [← hη] at hDy
    have hyc2 : (y - θc) ^ 2 = η ^ 2 := by rw [hη, sq_abs]
    rw [hyc2] at hDy
    have hid : G.p θ - G.p y = d * (θ - y) + (G.p θ - p0 - d * (θ - θc)) -
        (G.p y - p0 - d * (y - θc)) := by ring
    have h1 : |θ - θc| ≤ |θ - y| + η := by
      have := abs_sub_le θ y θc; rw [hη]; linarith
    have h2 : (θ - θc) ^ 2 ≤ 2 * (θ - y) ^ 2 + 2 * η ^ 2 := by
      have : (θ - θc) ^ 2 = ((θ - y) + (y - θc)) ^ 2 := by ring
      rw [this, ← hyc2]; nlinarith [sq_nonneg ((θ - y) - (y - θc))]
    have hnum : |G.p θ - G.p y| ≤ (|d| + ε) * |θ - y| + 2 * ε * η +
        B2 * (2 * (θ - y) ^ 2 + 3 * η ^ 2) := by
      rw [hid]
      calc |d * (θ - y) + (G.p θ - p0 - d * (θ - θc)) - (G.p y - p0 - d * (y - θc))|
          ≤ |d * (θ - y)| + |G.p θ - p0 - d * (θ - θc)| + |G.p y - p0 - d * (y - θc)| := by
            have := abs_sub (d * (θ - y) + (G.p θ - p0 - d * (θ - θc))) (G.p y - p0 - d * (y - θc))
            have := abs_add_le (d * (θ - y)) (G.p θ - p0 - d * (θ - θc))
            linarith
        _ ≤ |d| * |θ - y| + (ε * (|θ - y| + η) + B2 * (2 * (θ - y) ^ 2 + 2 * η ^ 2)) +
            (ε * η + B2 * η ^ 2) := by
            rw [abs_mul]
            have e1 : ε * |θ - θc| ≤ ε * (|θ - y| + η) := mul_le_mul_of_nonneg_left h1 hε
            have e2 : B2 * (θ - θc) ^ 2 ≤ B2 * (2 * (θ - y) ^ 2 + 2 * η ^ 2) :=
              mul_le_mul_of_nonneg_left h2 hB2
            linarith
        _ = (|d| + ε) * |θ - y| + 2 * ε * η + B2 * (2 * (θ - y) ^ 2 + 3 * η ^ 2) := by ring
    have hgabs : |g θ| = |G.p θ - G.p y| / G.p y := by
      simp only [hg]; rw [div_sub_one hpy0.ne', abs_div, abs_of_pos hpy0]
    have hku : k θ = G.q u := rfl
    rw [hgabs, hku, hθy', hθy2] at *
    rw [hθy', hθy2] at hnum
    have hqu := (hqpos u).le
    have hgb : |G.p θ - G.p y| / G.p y ≤
        ((|d| + ε) * (ς * |u|) + 2 * ε * η + B2 * (2 * (ς ^ 2 * u ^ 2) + 3 * η ^ 2)) / pmin := by
      have hn0 := abs_nonneg (G.p θ - G.p y)
      calc |G.p θ - G.p y| / G.p y ≤ |G.p θ - G.p y| / pmin :=
            div_le_div_of_nonneg_left hn0 hpmin hpy
        _ ≤ _ := div_le_div_of_nonneg_right hnum hpmin.le
    calc G.q u * (|G.p θ - G.p y| / G.p y)
        ≤ G.q u * (((|d| + ε) * (ς * |u|) + 2 * ε * η + B2 * (2 * (ς ^ 2 * u ^ 2) + 3 * η ^ 2)) /
          pmin) := mul_le_mul_of_nonneg_left hgb hqu
      _ = ((|d| + ε) * ς * (G.q u * |u|) + 2 * B2 * ς ^ 2 * (G.q u * u ^ 2)) / pmin +
          c2 * G.q u := by rw [hc2]; field_simp; ring
      _ ≤ ((|d| + ε) * ς * (A * (1 + u ^ 2)⁻¹) + 2 * B2 * ς ^ 2 * (A * (1 + u ^ 2)⁻¹)) / pmin +
          c2 * G.q u := by
          have a1 := q_abs_le hqpos hqA u
          have a2 := q_sq_le hqpos hqA u
          have hd := abs_nonneg d
          gcongr
      _ = Ψ u := by simp only [hΨ]; rw [hc1]; field_simp
  have hM : ∫ θ, k θ * |g θ| ≤ ς * E := by
    calc ∫ θ, k θ * |g θ| ≤ ∫ θ, Ψ ((y - θ) / ς) :=
          integral_mono_of_nonneg (Eventually.of_forall (fun θ => mul_nonneg (hk0 θ) (abs_nonneg _)))
            (cv_int hΨi hς y) (Eventually.of_forall hpt)
      _ = ς * E := by rw [cv Ψ hς y, hΨint]; ring
  have hM0 : 0 ≤ ∫ θ, k θ * |g θ| :=
    integral_nonneg (fun θ => mul_nonneg (hk0 θ) (abs_nonneg _))
  have hMW : ∫ θ, k θ * |g θ| < ∫ θ, k θ := by
    rw [hkU]; nlinarith
  have hkgi' : |∫ θ, k θ * g θ| ≤ ∫ θ, k θ * |g θ| := by
    calc |∫ θ, k θ * g θ| ≤ ∫ θ, |k θ * g θ| := abs_integral_le_integral_abs
      _ = ∫ θ, k θ * |g θ| := by
          congr 1; funext θ; rw [abs_mul, abs_of_nonneg (hk0 θ)]
  have hw1 : ∀ θ, k θ * (1 + g θ) = G.postWeight ς y θ / G.p y := by
    intro θ; simp only [hk, hg, RegimeGame.postWeight]; field_simp; ring
  refine ⟨fun t => ?_, ?_⟩
  · have hR := ratio_perturbation_main (μ := volume) k g (Iic t) measurableSet_Iic hk0 hki hkgi hMW
    simp_rw [hw1] at hR
    rw [integral_div, integral_div, div_div_div_cancel_right₀ hpy0.ne'] at hR
    have hc : G.condCdfTheta ς y t =
        (∫ θ in Iic t, G.postWeight ς y θ) / ∫ θ, G.postWeight ς y θ := by
      unfold RegimeGame.condCdfTheta RegimeGame.postDensity; rw [integral_div]
    have hk2 : (∫ θ in Iic t, k θ) / (∫ θ, k θ) = 1 - Qc G.q ((y - t) / ς) := by
      rw [hkU, show (∫ θ in Iic t, k θ) = ς * ∫ u in Ici ((y - t) / ς), G.q u from
        ker_Iic hς y t, Ici_eq hqi hq1]
      field_simp
    rw [hc, ← hk2]
    refine hR.trans ?_
    rw [hkU]
    set M := ∫ θ, k θ * |g θ|
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  · have : ∫ θ, G.postWeight ς y θ = G.p y * ∫ θ, k θ * (1 + g θ) := by
      simp_rw [hw1]; rw [integral_div]; field_simp
    rw [this]
    have e : ∫ θ, k θ * (1 + g θ) = ς + ∫ θ, k θ * g θ := by
      rw [← hkU, ← integral_add hki hkgi]; congr 1; funext θ; ring
    rw [e]
    have h1 := (abs_le.1 hkgi').1
    have h2 : ς * E ≤ ς / 2 := by nlinarith
    have h3 : ς / 2 ≤ ς + ∫ θ, k θ * g θ := by linarith
    have := mul_le_mul_of_nonneg_left h3 hpy0.le
    linarith

end

end ReputationExit.SN



namespace ReputationExit.SN

open MeasureTheory Set Filter Topology P5 T5

noncomputable section

lemma uq_int {q : ℝ → ℝ} (hqc : Continuous q) (hqpos : ∀ x, 0 < q x) {A : ℝ}
    (hqA : ∀ w, q w * (1 + w ^ 2) ^ 2 ≤ A) : Integrable (fun u => u * q u) := by
  refine (integrable_inv_one_add_sq.const_mul A).mono' (continuous_id.mul hqc).aestronglyMeasurable
    (Eventually.of_forall (fun u => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hqpos u), mul_comm]
  exact q_abs_le hqpos hqA u

/-- `θ ↦ (a + d (θ - θc)) q((y-θ)/ς)` is integrable. -/
lemma lin_ker_int {q : ℝ → ℝ} (hqc : Continuous q) (hqpos : ∀ x, 0 < q x) (hqi : Integrable q)
    {A : ℝ} (hqA : ∀ w, q w * (1 + w ^ 2) ^ 2 ≤ A) {ς : ℝ} (hς : 0 < ς) (y a d θc : ℝ) :
    Integrable (fun θ => (a + d * (θ - θc)) * q ((y - θ) / ς)) := by
  set F : ℝ → ℝ := fun u => (a + d * (y - θc)) * q u - d * ς * (u * q u) with hF
  have hFi : Integrable F := (hqi.const_mul _).sub ((uq_int hqc hqpos hqA).const_mul _)
  refine (cv_int hFi hς y).congr (Eventually.of_forall (fun θ => ?_))
  simp only [hF]
  have : ς * ((y - θ) / ς) = y - θ := by field_simp
  have e : (a + d * (θ - θc)) = (a + d * (y - θc)) - d * (ς * ((y - θ) / ς)) := by rw [this]; ring
  rw [e]; ring

lemma abs_le_one_add_sq (v : ℝ) : |v| ≤ 1 + v ^ 2 := by
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_nonpos h]; nlinarith

lemma arith_a {a ς v K : ℝ} (hς : 0 < ς) (hK : 0 ≤ K) (ha : |a| ≤ K * ς) :
    |a - ς * v| ≤ ς * (K + 1) * (1 + v ^ 2) := by
  have h1 := abs_le_one_add_sq v
  calc |a - ς * v| ≤ |a| + |ς * v| := abs_sub _ _
    _ ≤ K * ς + ς * |v| := by rw [abs_mul, abs_of_pos hς]; linarith
    _ ≤ ς * (K + 1) * (1 + v ^ 2) := by
        have := mul_le_mul_of_nonneg_left h1 hς.le
        nlinarith [mul_nonneg hς.le (mul_nonneg hK (sq_nonneg v))]

lemma arith_b {a ς v K : ℝ} (hς : 0 < ς) (hK : 0 ≤ K) (ha : |a| ≤ K * ς) :
    (a - ς * v) ^ 2 ≤ 2 * ς ^ 2 * (K ^ 2 + 1) * (1 + v ^ 2) := by
  have h1 : |a| ^ 2 ≤ (K * ς) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at h1
  nlinarith [sq_nonneg (a + ς * v), sq_nonneg v, sq_nonneg K, sq_nonneg ς,
    mul_nonneg (sq_nonneg ς) (mul_nonneg (sq_nonneg K) (sq_nonneg v))]

/-- **Shift comparison.** Moving the signal and the threshold together by `h` changes the posterior
probability by at most an amount proportional to `h`, controlled by the tangent-line error of the
prior and the smoothness of the noise. -/
theorem shift_core (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqc : Continuous G.q)
    (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x) (hqi : Integrable G.q)
    (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p) {qS A : ℝ} (hqS : ∀ x, G.q x ≤ qS)
    (hqA : ∀ w, G.q w * (1 + w ^ 2) ^ 2 ≤ A) (q' : ℝ → ℝ) (hqd : ∀ w, HasDerivAt G.q (q' w) w)
    (hq'A : ∀ w, |q' w| * (1 + w ^ 2) ^ 2 ≤ A)
    {θc p0 d ε B2 pmin K S ρ : ℝ} (hε : 0 ≤ ε) (hB2 : 0 ≤ B2) (hpmin : 0 < pmin) (hK : 0 ≤ K)
    (hD : ∀ θ, |G.p θ - p0 - d * (θ - θc)| ≤ ε * |θ - θc| + B2 * (θ - θc) ^ 2)
    {y1 h T1 : ℝ} (hh : 0 < h) (hhS : h ≤ S * ς) (hy1 : |y1 - θc| ≤ K * ς)
    (hpy2 : pmin ≤ G.p (y1 + h))
    (hE1 : Err d ε B2 A pmin ς |y1 - θc| ≤ 1 / 2) (hE2 : Err d ε B2 A pmin ς |y1 + h - θc| ≤ 1 / 2)
    (hpy1 : pmin ≤ G.p y1)
    (hρ : ∀ θ ∈ Ioc T1 (T1 + h), |θ - θc| ≤ ρ) :
    |G.condCdfTheta ς (y1 + h) (T1 + h) - G.condCdfTheta ς y1 T1| ≤
      2 * (|d| * h * ς * (4 * Err d ε B2 A pmin ς |y1 - θc|) +
        2 * (h * (A * (2 + 2 * S ^ 2) ^ 2) * Real.pi *
          (ε * ς * (K + 1) + 2 * B2 * ς ^ 2 * (K ^ 2 + 1))) +
        h * qS * (ε * ρ + B2 * ρ ^ 2)) / (pmin * ς) := by
  set y2 := y1 + h with hy2
  set Er1 := Err d ε B2 A pmin ς |y1 - θc| with hEr1
  set A' := A * (2 + 2 * S ^ 2) ^ 2 with hA'
  have hA0 : 0 ≤ A := (mul_nonneg (hqpos 0).le (by positivity)).trans (hqA 0)
  set J := h * A' * Real.pi * (ε * ς * (K + 1) + 2 * B2 * ς ^ 2 * (K ^ 2 + 1)) with hJ
  set L := h * qS * (ε * ρ + B2 * ρ ^ 2) with hL
  set k1 : ℝ → ℝ := fun θ => G.q ((y1 - θ) / ς) with hk1
  set k2 : ℝ → ℝ := fun θ => G.q ((y2 - θ) / ς) with hk2
  set ℓ : ℝ → ℝ := fun θ => p0 + d * (θ - θc) with hℓ
  set D : ℝ → ℝ := fun θ => G.p θ - ℓ θ with hDdef
  have hDb : ∀ θ, |D θ| ≤ ε * |θ - θc| + B2 * (θ - θc) ^ 2 := by
    intro θ; have := hD θ; simp only [hDdef, hℓ]; rwa [← sub_sub]
  have hk1i : Integrable k1 := ker_int hς hqi y1
  have hk2i : Integrable k2 := ker_int hς hqi y2
  have hpk1 : Integrable (fun θ => G.p θ * k1 θ) := pw_integrable G hς hqc hqS hqpos hpi y1
  have hpk2 : Integrable (fun θ => G.p θ * k2 θ) := pw_integrable G hς hqc hqS hqpos hpi y2
  have hlk1 : Integrable (fun θ => ℓ θ * k1 θ) := lin_ker_int hqc hqpos hqi hqA hς y1 p0 d θc
  have hlk2 : Integrable (fun θ => ℓ θ * k2 θ) := lin_ker_int hqc hqpos hqi hqA hς y2 p0 d θc
  have hDk1 : Integrable (fun θ => D θ * k1 θ) := by
    refine (hpk1.sub hlk1).congr (Eventually.of_forall (fun θ => ?_)); simp only [hDdef, Pi.sub_apply]; ring
  have hDk2 : Integrable (fun θ => D θ * k2 θ) := by
    refine (hpk2.sub hlk2).congr (Eventually.of_forall (fun θ => ?_)); simp only [hDdef, Pi.sub_apply]; ring
  have hk0 : ∀ θ, 0 ≤ k2 θ := fun θ => (hqpos _).le
  -- the shift identities for the linear part
  have hk21 : ∀ θ, k2 (θ + h) = k1 θ := by
    intro θ; simp only [hk1, hk2, hy2]; congr 1; ring
  have hℓsh : ∀ θ, ℓ (θ + h) * k2 (θ + h) = ℓ θ * k1 θ + d * h * k1 θ := by
    intro θ; rw [hk21]; simp only [hℓ]; ring
  have hlinN : ∫ θ in Iic (T1 + h), ℓ θ * k2 θ =
      (∫ θ in Iic T1, ℓ θ * k1 θ) + d * h * ∫ θ in Iic T1, k1 θ := by
    rw [← shift_set_integral (fun θ => ℓ θ * k2 θ) (T1 + h) h, show T1 + h - h = T1 by ring]
    simp_rw [hℓsh]
    rw [integral_add hlk1.integrableOn (hk1i.integrableOn.const_mul _), integral_const_mul]
  have hlinZ : ∫ θ, ℓ θ * k2 θ = (∫ θ, ℓ θ * k1 θ) + d * h * ς := by
    rw [← integral_add_right_eq_self (fun θ => ℓ θ * k2 θ) h]
    simp_rw [hℓsh]
    rw [integral_add hlk1 (hk1i.const_mul _), integral_const_mul, ker_univ hς hq1 y1]
  -- decomposition of the four integrals
  have hpN : ∀ (s : Set ℝ) (k : ℝ → ℝ), Integrable (fun θ => ℓ θ * k θ) →
      Integrable (fun θ => D θ * k θ) →
      ∫ θ in s, G.p θ * k θ = (∫ θ in s, ℓ θ * k θ) + ∫ θ in s, D θ * k θ := by
    intro s k h1 h2
    rw [← integral_add h1.integrableOn h2.integrableOn]; congr 1; funext θ; simp only [hDdef]; ring
  have hpZ : ∀ (k : ℝ → ℝ), Integrable (fun θ => ℓ θ * k θ) →
      Integrable (fun θ => D θ * k θ) →
      ∫ θ, G.p θ * k θ = (∫ θ, ℓ θ * k θ) + ∫ θ, D θ * k θ := by
    intro k h1 h2
    rw [← integral_add h1 h2]; congr 1; funext θ; simp only [hDdef]; ring
  set N1 := ∫ θ in Iic T1, G.p θ * k1 θ with hN1
  set N2 := ∫ θ in Iic (T1 + h), G.p θ * k2 θ with hN2
  set Z1 := ∫ θ, G.p θ * k1 θ with hZ1
  set Z2 := ∫ θ, G.p θ * k2 θ with hZ2
  set I1 := ∫ θ in Iic T1, k1 θ with hI1
  have hsplit : ∫ θ in Iic (T1 + h), D θ * k2 θ =
      (∫ θ in Iic T1, D θ * k2 θ) + ∫ θ in Ioc T1 (T1 + h), D θ * k2 θ := by
    rw [← Iic_union_Ioc_eq_Iic (show T1 ≤ T1 + h by linarith)]
    exact setIntegral_union (Set.disjoint_left.2 (fun x hx hx' => by
      simp only [mem_Iic] at hx; simp only [mem_Ioc] at hx'; linarith)) measurableSet_Ioc
      hDk2.integrableOn hDk2.integrableOn
  set ΔN := (∫ θ in Iic T1, D θ * (k2 θ - k1 θ)) + ∫ θ in Ioc T1 (T1 + h), D θ * k2 θ with hΔN
  set ΔZ := ∫ θ, D θ * (k2 θ - k1 θ) with hΔZ
  have hNd : N2 - N1 = d * h * I1 + ΔN := by
    rw [hN2, hN1, hpN _ _ hlk2 hDk2, hpN _ _ hlk1 hDk1, hlinN, hsplit, hΔN]
    have : ∫ θ in Iic T1, D θ * (k2 θ - k1 θ) =
        (∫ θ in Iic T1, D θ * k2 θ) - ∫ θ in Iic T1, D θ * k1 θ := by
      rw [← integral_sub hDk2.integrableOn hDk1.integrableOn]; congr 1; funext θ; ring
    rw [this]; ring
  have hZd : Z2 - Z1 = d * h * ς + ΔZ := by
    rw [hZ2, hZ1, hpZ _ hlk2 hDk2, hpZ _ hlk1 hDk1, hlinZ, hΔZ]
    have : ∫ θ, D θ * (k2 θ - k1 θ) = (∫ θ, D θ * k2 θ) - ∫ θ, D θ * k1 θ := by
      rw [← integral_sub hDk2 hDk1]; congr 1; funext θ; ring
    rw [this]; ring
  -- the smoothness bound
  set s := h / ς with hs
  have hs0 : 0 ≤ s := by positivity
  have hsS : s ≤ S := by rw [hs, div_le_iff₀ hς]; exact hhS
  set c3 := s * A' * (ε * ς * (K + 1) + 2 * B2 * ς ^ 2 * (K ^ 2 + 1)) with hc3
  have hmaj : ∀ θ, ‖D θ * (k2 θ - k1 θ)‖ ≤ (fun v => c3 * (1 + v ^ 2)⁻¹) ((y1 - θ) / ς) := by
    intro θ
    set v := (y1 - θ) / ς with hv
    have hθ : θ - θc = (y1 - θc) - ς * v := by rw [hv]; field_simp; ring
    have hk2v : k2 θ = G.q (v + s) := by
      simp only [hk2, hy2, hv, hs]; congr 1; field_simp; ring
    have hk1v : k1 θ = G.q v := rfl
    have hsh := q_shift (A := A) (S := S) hqd hq'A hs0 hsS (v := v)
    rw [Real.norm_eq_abs, abs_mul, hk2v, hk1v]
    have hv2 : 0 < 1 + v ^ 2 := by positivity
    have hθa : |θ - θc| ≤ ς * (K + 1) * (1 + v ^ 2) := by rw [hθ]; exact arith_a hς hK hy1
    have hθb : (θ - θc) ^ 2 ≤ 2 * ς ^ 2 * (K ^ 2 + 1) * (1 + v ^ 2) := by
      rw [hθ]; exact arith_b hς hK hy1
    have hDθ : |D θ| ≤ (ε * ς * (K + 1) + 2 * B2 * ς ^ 2 * (K ^ 2 + 1)) * (1 + v ^ 2) := by
      have e1 := mul_le_mul_of_nonneg_left hθa hε
      have e2 := mul_le_mul_of_nonneg_left hθb hB2
      calc |D θ| ≤ ε * |θ - θc| + B2 * (θ - θc) ^ 2 := hDb θ
        _ ≤ ε * (ς * (K + 1) * (1 + v ^ 2)) + B2 * (2 * ς ^ 2 * (K ^ 2 + 1) * (1 + v ^ 2)) :=
          add_le_add e1 e2
        _ = _ := by ring
    have hDθ0 := abs_nonneg (D θ)
    have hq0 := abs_nonneg (G.q (v + s) - G.q v)
    calc |D θ| * |G.q (v + s) - G.q v|
        ≤ ((ε * ς * (K + 1) + 2 * B2 * ς ^ 2 * (K ^ 2 + 1)) * (1 + v ^ 2)) *
          (s * A' / (1 + v ^ 2) ^ 2) := mul_le_mul hDθ hsh hq0 (by positivity)
      _ = c3 * (1 + v ^ 2)⁻¹ := by rw [hc3]; field_simp
  have hmaji : Integrable (fun θ => (fun v => c3 * (1 + v ^ 2)⁻¹) ((y1 - θ) / ς)) :=
    cv_int (integrable_inv_one_add_sq.const_mul c3) hς y1
  have hmajv : ∫ θ, (fun v => c3 * (1 + v ^ 2)⁻¹) ((y1 - θ) / ς) = J := by
    rw [cv (fun v => c3 * (1 + v ^ 2)⁻¹) hς y1, integral_const_mul, integral_univ_inv_one_add_sq,
      hc3, hJ, hs]
    field_simp
  have hDZb : |ΔZ| ≤ J := by
    rw [← hmajv]
    have := norm_integral_le_of_norm_le hmaji (Eventually.of_forall hmaj)
    rwa [Real.norm_eq_abs] at this
  have hDNb1 : |∫ θ in Iic T1, D θ * (k2 θ - k1 θ)| ≤ J := by
    rw [← hmajv]
    calc |∫ θ in Iic T1, D θ * (k2 θ - k1 θ)| ≤ ∫ θ in Iic T1, (fun v => c3 * (1 + v ^ 2)⁻¹) ((y1 - θ) / ς) := by
          have := norm_integral_le_of_norm_le (μ := volume.restrict (Iic T1)) hmaji.integrableOn
            (Eventually.of_forall hmaj)
          rwa [Real.norm_eq_abs] at this
      _ ≤ _ := setIntegral_le_integral hmaji (Eventually.of_forall (fun θ => by
          have := mul_nonneg hs0 (mul_nonneg hA0 (by positivity : (0 : ℝ) ≤ (2 + 2 * S ^ 2) ^ 2))
          positivity))
  have hDNb2 : |∫ θ in Ioc T1 (T1 + h), D θ * k2 θ| ≤ L := by
    calc |∫ θ in Ioc T1 (T1 + h), D θ * k2 θ| ≤ ∫ θ in Ioc T1 (T1 + h), qS * (ε * ρ + B2 * ρ ^ 2) := by
          have := norm_integral_le_of_norm_le (μ := volume.restrict (Ioc T1 (T1 + h)))
            (g := fun _ => qS * (ε * ρ + B2 * ρ ^ 2)) (integrableOn_const (by simp))
            ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall (fun θ hθ => by
              have hn : ‖D θ * k2 θ‖ = |D θ| * k2 θ := by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk0 θ)]
              rw [hn]
              have h1 := hρ θ hθ
              have h2 : (θ - θc) ^ 2 ≤ ρ ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
              have h3 : |D θ| ≤ ε * ρ + B2 * ρ ^ 2 := by
                have := hDb θ
                have := mul_le_mul_of_nonneg_left h1 hε
                have := mul_le_mul_of_nonneg_left h2 hB2
                linarith
              have h4 : k2 θ ≤ qS := hqS _
              have h5 : 0 ≤ ε * ρ + B2 * ρ ^ 2 := (abs_nonneg _).trans h3
              calc |D θ| * k2 θ ≤ (ε * ρ + B2 * ρ ^ 2) * qS :=
                    mul_le_mul h3 h4 (hk0 θ) h5
                _ = qS * (ε * ρ + B2 * ρ ^ 2) := by ring)))
          rwa [Real.norm_eq_abs] at this
      _ = L := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul, hL]; ring
  -- posterior-versus-kernel at `y1` and normalizer at `y2`
  obtain ⟨hPK1, hZ1lo⟩ := post_kernel G hς hqc hqpos hppos hqi hq1 hpi hqS hqA hε hB2 hpmin hpy1
    hD hE1
  obtain ⟨-, hZ2lo⟩ := post_kernel G hς hqc hqpos hppos hqi hq1 hpi hqS hqA hε hB2 hpmin hpy2
    hD hE2
  have hc : ∀ x t, G.condCdfTheta ς x t =
      (∫ θ in Iic t, G.postWeight ς x θ) / ∫ θ, G.postWeight ς x θ := by
    intro x t; unfold RegimeGame.condCdfTheta RegimeGame.postDensity; rw [integral_div]
  have hP1 : G.condCdfTheta ς y1 T1 = N1 / Z1 := hc y1 T1
  have hP2 : G.condCdfTheta ς y2 (T1 + h) = N2 / Z2 := hc y2 (T1 + h)
  have hZ1pos : 0 < Z1 := by
    have : 0 < G.p y1 * ς / 2 := by have := hppos y1; positivity
    exact this.trans_le hZ1lo
  have hZ2pos' : pmin * ς / 2 ≤ Z2 := by
    have := mul_le_mul_of_nonneg_right hpy2 hς.le
    calc pmin * ς / 2 ≤ G.p y2 * ς / 2 := by linarith
      _ ≤ Z2 := hZ2lo
  have hN10 : 0 ≤ N1 := setIntegral_nonneg measurableSet_Iic
    (fun θ _ => mul_nonneg (hppos θ).le (hqpos _).le)
  have hN1Z1 : N1 ≤ Z1 := setIntegral_le_integral hpk1
    (Eventually.of_forall (fun θ => mul_nonneg (hppos θ).le (hqpos _).le))
  set Pr1 := N1 / Z1 with hPr1
  have hPr10 : 0 ≤ Pr1 := div_nonneg hN10 hZ1pos.le
  have hPr11 : Pr1 ≤ 1 := (div_le_one hZ1pos).2 hN1Z1
  have hI1 : I1 = ς * (1 - Qc G.q ((y1 - T1) / ς)) := by
    rw [hI1, show (∫ θ in Iic T1, k1 θ) = ς * ∫ u in Ici ((y1 - T1) / ς), G.q u from
      ker_Iic hς y1 T1, Ici_eq hqi hq1]
  have hPK := hPK1 T1
  rw [hP1, ← hEr1] at hPK
  have hIP : |I1 - Pr1 * ς| ≤ ς * (4 * Er1) := by
    rw [hI1, show ς * (1 - Qc G.q ((y1 - T1) / ς)) - Pr1 * ς =
      ς * (-(Pr1 - (1 - Qc G.q ((y1 - T1) / ς)))) by ring, abs_mul, abs_neg, abs_of_pos hς]
    exact mul_le_mul_of_nonneg_left hPK hς.le
  -- assemble
  have hkey : N2 / Z2 - Pr1 = (d * h * (I1 - Pr1 * ς) + ΔN - Pr1 * ΔZ) / Z2 := by
    have hZ2pos : 0 < Z2 := lt_of_lt_of_le (by have := hpmin; positivity) hZ2pos'
    rw [eq_div_iff hZ2pos.ne']
    have e1 : N2 = N1 + d * h * I1 + ΔN := by linarith
    have e2 : Z2 = Z1 + d * h * ς + ΔZ := by linarith
    rw [hPr1]
    field_simp
    rw [e1, e2]; ring
  rw [hP2, hP1, hkey]
  have hnum : |d * h * (I1 - Pr1 * ς) + ΔN - Pr1 * ΔZ| ≤
      |d| * h * ς * (4 * Er1) + 2 * J + L := by
    have h1 : |d * h * (I1 - Pr1 * ς)| ≤ |d| * h * (ς * (4 * Er1)) := by
      rw [abs_mul, abs_mul, abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left hIP (by positivity)
    have h2 : |ΔN| ≤ J + L := by
      rw [hΔN]; exact (abs_add_le _ _).trans (by linarith)
    have h3 : |Pr1 * ΔZ| ≤ J := by
      rw [abs_mul, abs_of_nonneg hPr10]
      calc Pr1 * |ΔZ| ≤ 1 * |ΔZ| := mul_le_mul_of_nonneg_right hPr11 (abs_nonneg _)
        _ ≤ J := by linarith
    calc |d * h * (I1 - Pr1 * ς) + ΔN - Pr1 * ΔZ|
        ≤ |d * h * (I1 - Pr1 * ς)| + |ΔN| + |Pr1 * ΔZ| := by
          have := abs_sub (d * h * (I1 - Pr1 * ς) + ΔN) (Pr1 * ΔZ)
          have := abs_add_le (d * h * (I1 - Pr1 * ς)) ΔN
          linarith
      _ ≤ |d| * h * ς * (4 * Er1) + 2 * J + L := by
          have e : |d| * h * (ς * (4 * Er1)) = |d| * h * ς * (4 * Er1) := by ring
          linarith
  have hZ2pos : 0 < pmin * ς / 2 := by positivity
  rw [abs_div, abs_of_pos (hZ2pos.trans_le hZ2pos')]
  calc |d * h * (I1 - Pr1 * ς) + ΔN - Pr1 * ΔZ| / Z2
      ≤ (|d| * h * ς * (4 * Er1) + 2 * J + L) / (pmin * ς / 2) :=
        div_le_div₀ ((abs_nonneg _).trans hnum) hnum hZ2pos hZ2pos'
    _ = 2 * (|d| * h * ς * (4 * Er1) + 2 * J + L) / (pmin * ς) := by field_simp

end

end ReputationExit.SN



namespace ReputationExit.T5

open MeasureTheory Set Filter Topology

noncomputable section

/-- **Core comparison.** The posterior probability of `θ ≤ θ̂` at the signal `y₁` exceeds that at the
shifted signal `y₁ + h` (with threshold moved by `h - ςΔ`) by at least the mass of a thin interval,
minus the distortion of the prior. -/
theorem core_compare (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqc : Continuous G.q)
    (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x) (hqi : Integrable G.q)
    (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p) {qS pS : ℝ} (hqS : ∀ x, G.q x ≤ qS)
    (hpS : ∀ x, G.p x ≤ pS)
    {y1 h θ1 Δ b s pmin pmax qK ρn ρf : ℝ} (hΔ : 0 < Δ) (hs : 0 ≤ s) (hpmin : 0 < pmin)
    (hqK0 : 0 ≤ qK) (hρf0 : 0 ≤ ρf)
    (hpN : ∀ θ ∈ Icc (y1 - s) (y1 + s), pmin ≤ G.p θ ∧ G.p θ ≤ pmax)
    (hsub : Ioc (θ1 - ς * Δ) θ1 ⊆ Icc (y1 - s) (y1 + s))
    (hqK : ∀ θ ∈ Ioc (θ1 - ς * Δ) θ1, qK ≤ G.q ((y1 - θ) / ς))
    (hρn : ∀ θ ∈ Icc (y1 - s) (y1 + s), |shiftDist G h b θ| ≤ ρn)
    (hρf : ∀ θ, |shiftDist G h b θ| ≤ ρf)
    (hT : (∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u) ≤ 1 / 2)
    (hM : ρn + ρf * pS * ((∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u)) /
      (pmin * (1 - ((∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u)))) ≤ 1 / 2) :
    Δ * pmin * qK / (pmax + pS * ((∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u))) -
      4 * (ρn + ρf * pS * ((∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u)) /
        (pmin * (1 - ((∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u))))) ≤
      G.condCdfTheta ς y1 θ1 - G.condCdfTheta ς (y1 + h) (θ1 - ς * Δ + h) := by
  set KT := (∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u) with hKT
  set N := Icc (y1 - s) (y1 + s) with hN
  set w := G.postWeight ς y1 with hw
  set g := shiftDist G h b with hg
  set k : ℝ → ℝ := fun θ => G.q ((y1 - θ) / ς) with hk
  have hwk : ∀ θ, w θ = G.p θ * k θ := fun θ => rfl
  have hwi : Integrable w := pw_integrable G hς hqc hqS hqpos hpi y1
  have hki : Integrable k := ker_int hς hqi y1
  have hw0 : ∀ θ, 0 ≤ w θ := fun θ => (mul_pos (hppos θ) (hqpos _)).le
  have hk0 : ∀ θ, 0 ≤ k θ := fun θ => (hqpos _).le
  have hKT0 : 0 ≤ KT := add_nonneg (setIntegral_nonneg measurableSet_Ici (fun u _ => (hqpos u).le))
    (setIntegral_nonneg measurableSet_Iio (fun u _ => (hqpos u).le))
  -- kernel masses
  have hkU : ∫ θ, k θ = ς := ker_univ hς hq1 y1
  have hkF : ∫ θ in Nᶜ, k θ = ς * KT := ker_far hς hqi y1 hs
  have hkN : ∫ θ in N, k θ = ς - ς * KT := by
    have := integral_add_compl (μ := volume) (measurableSet_Icc (a := y1 - s) (b := y1 + s)) hki
    rw [← hN] at this; rw [hkF, hkU] at this; linarith
  -- normalizer bounds
  have hWsplit : ∫ θ, w θ = (∫ θ in N, w θ) + ∫ θ in Nᶜ, w θ :=
    (integral_add_compl (measurableSet_Icc (a := y1 - s) (b := y1 + s)) hwi).symm
  have hWN_lo : pmin * (ς - ς * KT) ≤ ∫ θ in N, w θ := by
    rw [← hkN, ← integral_const_mul]
    refine setIntegral_mono_on (hki.integrableOn.const_mul _) hwi.integrableOn measurableSet_Icc
      (fun θ hθ => ?_)
    rw [hwk]; exact mul_le_mul_of_nonneg_right (hpN θ hθ).1 (hk0 θ)
  have hWN_hi : ∫ θ in N, w θ ≤ pmax * (ς - ς * KT) := by
    rw [← hkN, ← integral_const_mul]
    refine setIntegral_mono_on hwi.integrableOn (hki.integrableOn.const_mul _) measurableSet_Icc
      (fun θ hθ => ?_)
    rw [hwk]; exact mul_le_mul_of_nonneg_right (hpN θ hθ).2 (hk0 θ)
  have hWF_hi : ∫ θ in Nᶜ, w θ ≤ pS * (ς * KT) := by
    rw [← hkF, ← integral_const_mul]
    refine setIntegral_mono hwi.integrableOn (hki.integrableOn.const_mul _) (fun θ => ?_)
    rw [hwk]; exact mul_le_mul_of_nonneg_right (hpS θ) (hk0 θ)
  have hWF_lo : 0 ≤ ∫ θ in Nᶜ, w θ := setIntegral_nonneg measurableSet_Icc.compl (fun θ _ => hw0 θ)
  set W := ∫ θ, w θ with hWdef
  have hςKT : ς * KT ≤ ς / 2 := by nlinarith
  have hW_lo : pmin * (ς - ς * KT) ≤ W := by linarith
  have hWpos : 0 < W := by
    have : 0 < pmin * (ς - ς * KT) := mul_pos hpmin (by linarith)
    linarith
  have hpmax : pmin ≤ pmax := by
    have h1 : 0 < ς - ς * KT := by linarith
    have := hWN_lo.trans hWN_hi
    exact le_of_mul_le_mul_right this h1
  have hW_hi : W ≤ pmax * ς + pS * (ς * KT) := by
    have : pmax * (ς - ς * KT) ≤ pmax * ς := by
      have : 0 ≤ pmax := hpmin.le.trans hpmax
      nlinarith [mul_nonneg this (mul_nonneg hς.le hKT0)]
    linarith
  -- the perturbation size
  have hwg : Integrable (fun θ => w θ * g θ) := by
    have e : (fun θ => w θ * g θ) = fun θ =>
        G.postWeight ς (y1 + h) (θ + h) / Real.exp (b * h) - w θ := by
      funext θ
      simp only [hw, hg, shiftDist, RegimeGame.postWeight]
      rw [show y1 + h - (θ + h) = y1 - θ by ring]
      have := (hppos θ).ne'
      field_simp
    rw [e]
    have h2 : Integrable (fun θ => G.postWeight ς (y1 + h) (θ + h)) :=
      (pw_integrable G hς hqc hqS hqpos hpi (y1 + h)).comp_add_right h
    exact (h2.div_const _).sub hwi
  have hwabs : Integrable (fun θ => w θ * |g θ|) := by
    refine hwg.norm.congr (Eventually.of_forall (fun θ => ?_))
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 θ)]
  set M := ∫ θ, w θ * |g θ| with hMdef
  have hMsplit : M = (∫ θ in N, w θ * |g θ|) + ∫ θ in Nᶜ, w θ * |g θ| :=
    (integral_add_compl (measurableSet_Icc (a := y1 - s) (b := y1 + s)) hwabs).symm
  have hMN : ∫ θ in N, w θ * |g θ| ≤ ρn * ∫ θ in N, w θ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hwabs.integrableOn (hwi.integrableOn.const_mul _) measurableSet_Icc
      (fun θ hθ => ?_)
    rw [mul_comm ρn]; exact mul_le_mul_of_nonneg_left (hρn θ hθ) (hw0 θ)
  have hMF : ∫ θ in Nᶜ, w θ * |g θ| ≤ ρf * ∫ θ in Nᶜ, w θ := by
    rw [← integral_const_mul]
    refine setIntegral_mono hwabs.integrableOn (hwi.integrableOn.const_mul _) (fun θ => ?_)
    rw [mul_comm ρf]; exact mul_le_mul_of_nonneg_left (hρf θ) (hw0 θ)
  have hρn0 : 0 ≤ ρn := (abs_nonneg _).trans (hρn y1 ⟨by linarith, by linarith⟩)
  set R := ρn + ρf * pS * KT / (pmin * (1 - KT)) with hR
  have hpS0 : 0 ≤ pS := (hppos 0).le.trans (hpS 0)
  have hMR : M ≤ R * W := by
    have h1 : ∫ θ in N, w θ ≤ W := by linarith
    have h2 : ρf * ∫ θ in Nᶜ, w θ ≤ ρf * pS * KT / (pmin * (1 - KT)) * W := by
      have hden : 0 < pmin * (1 - KT) := mul_pos hpmin (by linarith)
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      have hWl : pmin * (1 - KT) * ς ≤ W := by nlinarith
      calc ρf * (∫ θ in Nᶜ, w θ) * (pmin * (1 - KT)) ≤ ρf * (pS * (ς * KT)) * (pmin * (1 - KT)) := by
            apply mul_le_mul_of_nonneg_right _ hden.le
            exact mul_le_mul_of_nonneg_left hWF_hi hρf0
        _ = ρf * pS * KT * (pmin * (1 - KT) * ς) := by ring
        _ ≤ ρf * pS * KT * W := by
            apply mul_le_mul_of_nonneg_left hWl
            exact mul_nonneg (mul_nonneg hρf0 hpS0) hKT0
    have h3 : ρn * ∫ θ in N, w θ ≤ ρn * W := mul_le_mul_of_nonneg_left h1 hρn0
    rw [hMsplit, hR, add_mul]; linarith
  have hMW : M < W := by nlinarith
  -- the first posterior
  set a' := θ1 - ς * Δ with ha'
  have hF1 : G.condCdfTheta ς y1 θ1 = ((∫ θ in Iic a', w θ) + ∫ θ in Ioc a' θ1, w θ) / W := by
    unfold RegimeGame.condCdfTheta RegimeGame.postDensity
    rw [integral_div]
    congr 1
    have hdis : Disjoint (Iic a') (Ioc a' θ1) := Iic_disjoint_Ioc le_rfl
    have hle : a' ≤ θ1 := by
      have : 0 ≤ ς * Δ := mul_nonneg hς.le hΔ.le
      show θ1 - ς * Δ ≤ θ1; linarith
    rw [← setIntegral_union hdis measurableSet_Ioc hwi.integrableOn hwi.integrableOn,
      Iic_union_Ioc_eq_Iic hle]
  -- the second posterior
  have hF2 : G.condCdfTheta ς (y1 + h) (a' + h) =
      (∫ θ in Iic a', w θ * (1 + g θ)) / (∫ θ, w θ * (1 + g θ)) := by
    rw [cdf_shift_main G hppos y1 h (a' + h) b, add_sub_cancel_right]
  have hpert := ratio_perturbation_main (μ := volume) w g (Iic a') measurableSet_Iic hw0 hwi hwg hMW
  rw [hF2, hF1]
  -- the thin interval
  have hA : pmin * qK * (ς * Δ) ≤ ∫ θ in Ioc a' θ1, w θ := by
    have hle : a' ≤ θ1 := by
      have : 0 ≤ ς * Δ := mul_nonneg hς.le hΔ.le
      show θ1 - ς * Δ ≤ θ1; linarith
    have hvol : ∫ θ in Ioc a' θ1, pmin * qK = pmin * qK * (ς * Δ) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hle]
      show (θ1 - (θ1 - ς * Δ)) * (pmin * qK) = _
      ring
    rw [← hvol]
    refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
      hwi.integrableOn measurableSet_Ioc (fun θ hθ => ?_)
    rw [hwk]
    exact mul_le_mul (hpN θ (hsub hθ)).1 (hqK θ hθ) hqK0 (hppos θ).le
  -- combine
  have hRhalf : R ≤ 1 / 2 := hM
  have hpertR : 2 * M / (W - M) ≤ 4 * R := by
    have hR0 : 0 ≤ R := add_nonneg hρn0 (div_nonneg (mul_nonneg (mul_nonneg hρf0 hpS0) hKT0)
      (mul_pos hpmin (by linarith)).le)
    have h1 : 4 * R * M ≤ 4 * R * (R * W) := mul_le_mul_of_nonneg_left hMR (by linarith)
    have h2 : R * (R * W) ≤ (1 / 2) * (R * W) :=
      mul_le_mul_of_nonneg_right hRhalf (mul_nonneg hR0 hWpos.le)
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hAW : Δ * pmin * qK / (pmax + pS * KT) ≤ (∫ θ in Ioc a' θ1, w θ) / W := by
    have hden : 0 < pmax + pS * KT := by
      have := mul_nonneg hpS0 hKT0; linarith
    rw [div_le_div_iff₀ hden hWpos]
    have : (pmax * ς + pS * (ς * KT)) = ς * (pmax + pS * KT) := by ring
    calc Δ * pmin * qK * W ≤ Δ * pmin * qK * (ς * (pmax + pS * KT)) := by
          apply mul_le_mul_of_nonneg_left (by linarith)
          exact mul_nonneg (mul_nonneg hΔ.le hpmin.le) hqK0
      _ = pmin * qK * (ς * Δ) * (pmax + pS * KT) := by ring
      _ ≤ (∫ θ in Ioc a' θ1, w θ) * (pmax + pS * KT) := mul_le_mul_of_nonneg_right hA hden.le
  have hsplit : ((∫ θ in Iic a', w θ) + ∫ θ in Ioc a' θ1, w θ) / W =
      (∫ θ in Iic a', w θ) / W + (∫ θ in Ioc a' θ1, w θ) / W := add_div _ _ _
  rw [hsplit]
  have := (abs_le.1 (hpert.trans hpertR)).2
  linarith

end

end ReputationExit.T5



namespace ReputationExit.T5

open MeasureTheory Set Filter Topology P5

noncomputable section

lemma strict_ball {f : ℝ → ℝ} {b x : ℝ} (h : HasStrictDerivAt f b x) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ s t, |s - x| < r → |t - x| < r → |f s - f t - b * (s - t)| ≤ ε * |s - t| := by
  have h1 := (hasStrictDerivAt_iff_hasStrictFDerivAt.1 h).isLittleO
  have h2 := h1.def hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨r, hr, fun s t hs ht => ?_⟩
  have hd : dist (s, t) (x, x) < r := by
    rw [Prod.dist_eq]; exact max_lt (by rwa [Real.dist_eq]) (by rwa [Real.dist_eq])
  have := hball hd
  simp only [Real.norm_eq_abs, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul] at this
  rw [mul_comm b]; exact this

variable {q : ℝ → ℝ}

lemma Qc_top (hqi : Integrable q) (hq1 : ∫ x, q x = 1) : Tendsto (Qc q) atTop (𝓝 1) := by
  have h := tendsto_setIntegral_of_monotone (μ := volume) (f := q) (s := fun t : ℝ => Iic t)
    (fun t => measurableSet_Iic) (fun a b hab => Iic_subset_Iic.2 hab)
    (by rw [iUnion_Iic]; exact hqi.integrableOn)
  rw [iUnion_Iic, setIntegral_univ, hq1] at h
  exact h

lemma Qc_bot : Tendsto (Qc q) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

lemma tail_small (hqi : Integrable q) (hq1 : ∫ x, q x = 1) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ς : ℝ => (∫ u in Ici (s / ς), q u) + ∫ u in Iio (-s / ς), q u)
      (𝓝[>] 0) (𝓝 0) := by
  have hR : Tendsto (fun ς : ℝ => s / ς) (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop hs
  have e1 : ∀ R : ℝ, ∫ u in Ici R, q u = 1 - Qc q R := by
    intro R
    have := integral_add_compl (μ := volume) (measurableSet_Ici (a := R)) hqi
    rw [compl_Ici, hq1, ← integral_Iic_eq_integral_Iio] at this
    unfold Qc; linarith
  have e2 : ∀ R : ℝ, ∫ u in Iio (-R), q u = Qc q (-R) := by
    intro R; unfold Qc; rw [integral_Iic_eq_integral_Iio]
  simp_rw [e1, neg_div, e2]
  have h1 : Tendsto (fun ς : ℝ => 1 - Qc q (s / ς)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Qc_top hqi hq1).comp hR).const_sub 1
    simpa using this
  have h2 : Tendsto (fun ς : ℝ => Qc q (-(s / ς))) (𝓝[>] 0) (𝓝 0) :=
    Qc_bot.comp (tendsto_neg_atTop_atBot.comp hR)
  simpa using h1.add h2

lemma shiftDist_eq (G : RegimeGame) (hppos : ∀ x, 0 < G.p x) (h b θ : ℝ) :
    shiftDist G h b θ =
      Real.exp (Real.log (G.p (θ + h)) - Real.log (G.p θ) - b * h) - 1 := by
  unfold shiftDist
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log (hppos _), Real.exp_log (hppos _)]
  field_simp

lemma evIoo5 {P : ℝ → Prop} (h : ∀ᶠ ς in 𝓝[>] (0 : ℝ), P ς) :
    ∃ ς0 > 0, ∀ ς ∈ Ioo (0 : ℝ) ς0, P ς := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨u, hu, fun ς hς => hsub hς⟩

end

end ReputationExit.T5



namespace ReputationExit.T5

open MeasureTheory Set Filter Topology

noncomputable section

/-- **Core comparison (prior-Lipschitz form).** The posterior probability of `θ ≤ θ̂` at the signal `y₁` exceeds that at the
shifted signal `y₁ + h` (with threshold moved by `h - ςΔ`) by at least the mass of a thin interval,
minus the distortion of the prior. -/
theorem core_compare2 (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqc : Continuous G.q)
    (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x) (hqi : Integrable G.q)
    (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p) {qS pS : ℝ} (hqS : ∀ x, G.q x ≤ qS)
    (hpS : ∀ x, G.p x ≤ pS)
    {y1 h θ1 Δ b s pmin pmax qK ρn ρf : ℝ} (hΔ : 0 < Δ) (hs : 0 ≤ s) (hpmin : 0 < pmin)
    (hqK0 : 0 ≤ qK) (hρf0 : 0 ≤ ρf)
    (hpN : ∀ θ ∈ Icc (y1 - s) (y1 + s), pmin ≤ G.p θ ∧ G.p θ ≤ pmax)
    (hsub : Ioc (θ1 - ς * Δ) θ1 ⊆ Icc (y1 - s) (y1 + s))
    (hqK : ∀ θ ∈ Ioc (θ1 - ς * Δ) θ1, qK ≤ G.q ((y1 - θ) / ς))
    (hρn : ∀ θ ∈ Icc (y1 - s) (y1 + s), |shiftDist G h b θ| ≤ ρn)
    (hρf : ∀ θ, G.p θ * |shiftDist G h b θ| ≤ ρf * pS)
    (hT : (∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u) ≤ 1 / 2)
    (hM : ρn + ρf * pS * ((∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u)) /
      (pmin * (1 - ((∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u)))) ≤ 1 / 2) :
    Δ * pmin * qK / (pmax + pS * ((∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u))) -
      4 * (ρn + ρf * pS * ((∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u)) /
        (pmin * (1 - ((∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u))))) ≤
      G.condCdfTheta ς y1 θ1 - G.condCdfTheta ς (y1 + h) (θ1 - ς * Δ + h) := by
  set KT := (∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u) with hKT
  set N := Icc (y1 - s) (y1 + s) with hN
  set w := G.postWeight ς y1 with hw
  set g := shiftDist G h b with hg
  set k : ℝ → ℝ := fun θ => G.q ((y1 - θ) / ς) with hk
  have hwk : ∀ θ, w θ = G.p θ * k θ := fun θ => rfl
  have hwi : Integrable w := pw_integrable G hς hqc hqS hqpos hpi y1
  have hki : Integrable k := ker_int hς hqi y1
  have hw0 : ∀ θ, 0 ≤ w θ := fun θ => (mul_pos (hppos θ) (hqpos _)).le
  have hk0 : ∀ θ, 0 ≤ k θ := fun θ => (hqpos _).le
  have hKT0 : 0 ≤ KT := add_nonneg (setIntegral_nonneg measurableSet_Ici (fun u _ => (hqpos u).le))
    (setIntegral_nonneg measurableSet_Iio (fun u _ => (hqpos u).le))
  -- kernel masses
  have hkU : ∫ θ, k θ = ς := ker_univ hς hq1 y1
  have hkF : ∫ θ in Nᶜ, k θ = ς * KT := ker_far hς hqi y1 hs
  have hkN : ∫ θ in N, k θ = ς - ς * KT := by
    have := integral_add_compl (μ := volume) (measurableSet_Icc (a := y1 - s) (b := y1 + s)) hki
    rw [← hN] at this; rw [hkF, hkU] at this; linarith
  -- normalizer bounds
  have hWsplit : ∫ θ, w θ = (∫ θ in N, w θ) + ∫ θ in Nᶜ, w θ :=
    (integral_add_compl (measurableSet_Icc (a := y1 - s) (b := y1 + s)) hwi).symm
  have hWN_lo : pmin * (ς - ς * KT) ≤ ∫ θ in N, w θ := by
    rw [← hkN, ← integral_const_mul]
    refine setIntegral_mono_on (hki.integrableOn.const_mul _) hwi.integrableOn measurableSet_Icc
      (fun θ hθ => ?_)
    rw [hwk]; exact mul_le_mul_of_nonneg_right (hpN θ hθ).1 (hk0 θ)
  have hWN_hi : ∫ θ in N, w θ ≤ pmax * (ς - ς * KT) := by
    rw [← hkN, ← integral_const_mul]
    refine setIntegral_mono_on hwi.integrableOn (hki.integrableOn.const_mul _) measurableSet_Icc
      (fun θ hθ => ?_)
    rw [hwk]; exact mul_le_mul_of_nonneg_right (hpN θ hθ).2 (hk0 θ)
  have hWF_hi : ∫ θ in Nᶜ, w θ ≤ pS * (ς * KT) := by
    rw [← hkF, ← integral_const_mul]
    refine setIntegral_mono hwi.integrableOn (hki.integrableOn.const_mul _) (fun θ => ?_)
    rw [hwk]; exact mul_le_mul_of_nonneg_right (hpS θ) (hk0 θ)
  have hWF_lo : 0 ≤ ∫ θ in Nᶜ, w θ := setIntegral_nonneg measurableSet_Icc.compl (fun θ _ => hw0 θ)
  set W := ∫ θ, w θ with hWdef
  have hςKT : ς * KT ≤ ς / 2 := by nlinarith
  have hW_lo : pmin * (ς - ς * KT) ≤ W := by linarith
  have hWpos : 0 < W := by
    have : 0 < pmin * (ς - ς * KT) := mul_pos hpmin (by linarith)
    linarith
  have hpmax : pmin ≤ pmax := by
    have h1 : 0 < ς - ς * KT := by linarith
    have := hWN_lo.trans hWN_hi
    exact le_of_mul_le_mul_right this h1
  have hW_hi : W ≤ pmax * ς + pS * (ς * KT) := by
    have : pmax * (ς - ς * KT) ≤ pmax * ς := by
      have : 0 ≤ pmax := hpmin.le.trans hpmax
      nlinarith [mul_nonneg this (mul_nonneg hς.le hKT0)]
    linarith
  -- the perturbation size
  have hwg : Integrable (fun θ => w θ * g θ) := by
    have e : (fun θ => w θ * g θ) = fun θ =>
        G.postWeight ς (y1 + h) (θ + h) / Real.exp (b * h) - w θ := by
      funext θ
      simp only [hw, hg, shiftDist, RegimeGame.postWeight]
      rw [show y1 + h - (θ + h) = y1 - θ by ring]
      have := (hppos θ).ne'
      field_simp
    rw [e]
    have h2 : Integrable (fun θ => G.postWeight ς (y1 + h) (θ + h)) :=
      (pw_integrable G hς hqc hqS hqpos hpi (y1 + h)).comp_add_right h
    exact (h2.div_const _).sub hwi
  have hwabs : Integrable (fun θ => w θ * |g θ|) := by
    refine hwg.norm.congr (Eventually.of_forall (fun θ => ?_))
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 θ)]
  set M := ∫ θ, w θ * |g θ| with hMdef
  have hMsplit : M = (∫ θ in N, w θ * |g θ|) + ∫ θ in Nᶜ, w θ * |g θ| :=
    (integral_add_compl (measurableSet_Icc (a := y1 - s) (b := y1 + s)) hwabs).symm
  have hMN : ∫ θ in N, w θ * |g θ| ≤ ρn * ∫ θ in N, w θ := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hwabs.integrableOn (hwi.integrableOn.const_mul _) measurableSet_Icc
      (fun θ hθ => ?_)
    rw [mul_comm ρn]; exact mul_le_mul_of_nonneg_left (hρn θ hθ) (hw0 θ)
  have hMF : ∫ θ in Nᶜ, w θ * |g θ| ≤ ρf * (pS * (ς * KT)) := by
    rw [← hkF, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_mono hwabs.integrableOn
      ((hki.integrableOn.const_mul _).const_mul _) (fun θ => ?_)
    have e : w θ * |g θ| = k θ * (G.p θ * |shiftDist G h b θ|) := by
      rw [hwk, hg]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left (hρf θ) (hk0 θ)
    linarith
  have hρn0 : 0 ≤ ρn := (abs_nonneg _).trans (hρn y1 ⟨by linarith, by linarith⟩)
  set R := ρn + ρf * pS * KT / (pmin * (1 - KT)) with hR
  have hpS0 : 0 ≤ pS := (hppos 0).le.trans (hpS 0)
  have hMR : M ≤ R * W := by
    have h1 : ∫ θ in N, w θ ≤ W := by linarith
    have h2 : ρf * (pS * (ς * KT)) ≤ ρf * pS * KT / (pmin * (1 - KT)) * W := by
      have hden : 0 < pmin * (1 - KT) := mul_pos hpmin (by linarith)
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      have hWl : pmin * (1 - KT) * ς ≤ W := by nlinarith
      calc ρf * (pS * (ς * KT)) * (pmin * (1 - KT))
          = ρf * pS * KT * (pmin * (1 - KT) * ς) := by ring
        _ ≤ ρf * pS * KT * W := by
            apply mul_le_mul_of_nonneg_left hWl
            exact mul_nonneg (mul_nonneg hρf0 hpS0) hKT0
    have h3 : ρn * ∫ θ in N, w θ ≤ ρn * W := mul_le_mul_of_nonneg_left h1 hρn0
    rw [hMsplit, hR, add_mul]; linarith
  have hMW : M < W := by nlinarith
  -- the first posterior
  set a' := θ1 - ς * Δ with ha'
  have hF1 : G.condCdfTheta ς y1 θ1 = ((∫ θ in Iic a', w θ) + ∫ θ in Ioc a' θ1, w θ) / W := by
    unfold RegimeGame.condCdfTheta RegimeGame.postDensity
    rw [integral_div]
    congr 1
    have hdis : Disjoint (Iic a') (Ioc a' θ1) := Iic_disjoint_Ioc le_rfl
    have hle : a' ≤ θ1 := by
      have : 0 ≤ ς * Δ := mul_nonneg hς.le hΔ.le
      show θ1 - ς * Δ ≤ θ1; linarith
    rw [← setIntegral_union hdis measurableSet_Ioc hwi.integrableOn hwi.integrableOn,
      Iic_union_Ioc_eq_Iic hle]
  -- the second posterior
  have hF2 : G.condCdfTheta ς (y1 + h) (a' + h) =
      (∫ θ in Iic a', w θ * (1 + g θ)) / (∫ θ, w θ * (1 + g θ)) := by
    rw [cdf_shift_main G hppos y1 h (a' + h) b, add_sub_cancel_right]
  have hpert := ratio_perturbation_main (μ := volume) w g (Iic a') measurableSet_Iic hw0 hwi hwg hMW
  rw [hF2, hF1]
  -- the thin interval
  have hA : pmin * qK * (ς * Δ) ≤ ∫ θ in Ioc a' θ1, w θ := by
    have hle : a' ≤ θ1 := by
      have : 0 ≤ ς * Δ := mul_nonneg hς.le hΔ.le
      show θ1 - ς * Δ ≤ θ1; linarith
    have hvol : ∫ θ in Ioc a' θ1, pmin * qK = pmin * qK * (ς * Δ) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hle]
      show (θ1 - (θ1 - ς * Δ)) * (pmin * qK) = _
      ring
    rw [← hvol]
    refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
      hwi.integrableOn measurableSet_Ioc (fun θ hθ => ?_)
    rw [hwk]
    exact mul_le_mul (hpN θ (hsub hθ)).1 (hqK θ hθ) hqK0 (hppos θ).le
  -- combine
  have hRhalf : R ≤ 1 / 2 := hM
  have hpertR : 2 * M / (W - M) ≤ 4 * R := by
    have hR0 : 0 ≤ R := add_nonneg hρn0 (div_nonneg (mul_nonneg (mul_nonneg hρf0 hpS0) hKT0)
      (mul_pos hpmin (by linarith)).le)
    have h1 : 4 * R * M ≤ 4 * R * (R * W) := mul_le_mul_of_nonneg_left hMR (by linarith)
    have h2 : R * (R * W) ≤ (1 / 2) * (R * W) :=
      mul_le_mul_of_nonneg_right hRhalf (mul_nonneg hR0 hWpos.le)
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hAW : Δ * pmin * qK / (pmax + pS * KT) ≤ (∫ θ in Ioc a' θ1, w θ) / W := by
    have hden : 0 < pmax + pS * KT := by
      have := mul_nonneg hpS0 hKT0; linarith
    rw [div_le_div_iff₀ hden hWpos]
    have : (pmax * ς + pS * (ς * KT)) = ς * (pmax + pS * KT) := by ring
    calc Δ * pmin * qK * W ≤ Δ * pmin * qK * (ς * (pmax + pS * KT)) := by
          apply mul_le_mul_of_nonneg_left (by linarith)
          exact mul_nonneg (mul_nonneg hΔ.le hpmin.le) hqK0
      _ = pmin * qK * (ς * Δ) * (pmax + pS * KT) := by ring
      _ ≤ (∫ θ in Ioc a' θ1, w θ) * (pmax + pS * KT) := mul_le_mul_of_nonneg_right hA hden.le
  have hsplit : ((∫ θ in Iic a', w θ) + ∫ θ in Ioc a' θ1, w θ) / W =
      (∫ θ in Iic a', w θ) / W + (∫ θ in Ioc a' θ1, w θ) / W := add_div _ _ _
  rw [hsplit]
  have := (abs_le.1 (hpert.trans hpertR)).2
  linarith

end

end ReputationExit.T5



namespace ReputationExit.T5

open MeasureTheory Set Filter Topology P5

noncomputable section

/-- A chosen critical-state map for every noise level. -/
def ThrE (G : RegimeGame) (hqpos : ∀ x, 0 < G.q x) (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1)
    (ς : ℝ) : ℝ → ℝ :=
  if h : 0 < ς then Classical.choose (ReputationExit.cutoff_threshold G h hqpos hqi hq1)
  else fun _ => 0

lemma ThrE_spec (G : RegimeGame) (hqpos : ∀ x, 0 < G.q x) (hqi : Integrable G.q)
    (hq1 : ∫ x, G.q x = 1) {ς : ℝ} (hς : 0 < ς) :
    StrictMono (ThrE G hqpos hqi hq1 ς) ∧
      ∀ x θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ ThrE G hqpos hqi hq1 ς x := by
  unfold ThrE; rw [dif_pos hς]
  exact Classical.choose_spec (ReputationExit.cutoff_threshold G hς hqpos hqi hq1)

/-- The fixed-point equation of a critical-state map. -/
lemma thr_fix (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqi : Integrable G.q)
    (θh : ℝ → ℝ) (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) (k : ℝ) :
    θh k = Qc G.q ((k - θh k) / ς) := by
  have hA := attack_cutoff G hς k
  apply le_antisymm
  · have := (hθh k (θh k)).2 le_rfl; rwa [hA] at this
  · by_contra hlt; push Not at hlt
    set φ : ℝ → ℝ := fun θ => Qc G.q ((k - θ) / ς) - θ with hφ
    have hφc : Continuous φ := ((Qc_cont hqi).comp
      ((continuous_const.sub continuous_id).div_const ς)).sub continuous_id
    have hpos : 0 < φ (θh k) := by simp only [hφ]; linarith
    have hev : ∀ᶠ θ in 𝓝 (θh k), 0 < φ θ := (hφc.tendsto (θh k)).eventually (lt_mem_nhds hpos)
    have hev' : ∀ᶠ θ in 𝓝[>] (θh k), 0 < φ θ ∧ θh k < θ :=
      (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨θ, h1, h2⟩ := hev'.exists
    have h3 : θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ := by
      rw [hA]; simp only [hφ] at h1; linarith
    have := (hθh k θ).1 h3
    linarith

lemma prior_near (G : RegimeGame) (hppos : ∀ x, 0 < G.p x) {L θc ρ θ : ℝ} (hL0 : 0 ≤ L)
    (hl0 : |Real.log (G.p θ) - Real.log (G.p θc)| ≤ L * |θ - θc|) (hd : |θ - θc| ≤ ρ) :
    G.p θc * Real.exp (-(L * ρ)) ≤ G.p θ ∧ G.p θ ≤ G.p θc * Real.exp (L * ρ) := by
  have hl := hl0.trans (mul_le_mul_of_nonneg_left hd hL0)
  rw [abs_le] at hl
  have e : G.p θ = Real.exp (Real.log (G.p θ)) := (Real.exp_log (hppos θ)).symm
  have e0 : G.p θc = Real.exp (Real.log (G.p θc)) := (Real.exp_log (hppos θc)).symm
  constructor
  · rw [e, e0, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith [hl.1]
  · rw [e, e0, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith [hl.2]

lemma dist_bound (G : RegimeGame) (hppos : ∀ x, 0 < G.p x) {h b θ B : ℝ}
    (hx : |Real.log (G.p (θ + h)) - Real.log (G.p θ) - b * h| ≤ B) (hB : B ≤ 1) :
    |shiftDist G h b θ| ≤ 2 * B := by
  rw [shiftDist_eq G hppos]
  calc _ ≤ 2 * |Real.log (G.p (θ + h)) - Real.log (G.p θ) - b * h| :=
        abs_exp_sub_one_le (hx.trans hB)
    _ ≤ 2 * B := by linarith

lemma arith_bounds {Δ qK pmin pmax pS KT ε h L b K1 qS : ℝ} (hΔ : 0 < Δ) (hqK0 : 0 < qK)
    (hpmin0 : 0 < pmin) (hpS0 : 0 < pS) (hKT0 : 0 ≤ KT) (hKTh : KT ≤ 1 / 2)
    (hKTp : pS * KT ≤ pmax) (hKTq : KT ≤ qK * pmin / (400 * (qS + 1) * K1 * pS))
    (hpm3 : pmax ≤ 3 * pmin) (hhq : h ≤ (qS + 1) * Δ) (hh0 : 0 < h) (hh1 : h ≤ 1 / 10)
    (hLb : L + |b| ≤ K1) (hLb0 : 0 ≤ L + |b|) (hK1 : 1 ≤ K1) (hqKS : qK ≤ qS)
    (hKh : K1 * h ≤ 1 / 10) (hpmax0 : 0 < pmax)
    (hε : ε = qK / (200 * (qS + 1))) :
    2 * ε * h + (2 * (L + |b|) * h) * pS * KT / (pmin * (1 - KT)) ≤ 1 / 2 ∧
    0 < Δ * pmin * qK / (pmax + pS * KT) -
      4 * (2 * ε * h + (2 * (L + |b|) * h) * pS * KT / (pmin * (1 - KT))) := by
  have hqS1 : 0 < qS + 1 := by linarith
  have hK10 : 0 < K1 := by linarith
  set A1 := pS * KT / pmin with hA1
  have hA1q : A1 ≤ qK / (400 * (qS + 1) * K1) := by
    rw [hA1, div_le_div_iff₀ hpmin0 (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hKTq
    nlinarith
  have hA10 : 0 ≤ A1 := by positivity
  have hρf0 : 0 ≤ 2 * (L + |b|) * h := by positivity
  have hTerm2 : (2 * (L + |b|) * h) * pS * KT / (pmin * (1 - KT)) ≤
      2 * (2 * (L + |b|) * h) * A1 := by
    rw [div_le_iff₀ (mul_pos hpmin0 (by linarith)), hA1]
    have e : 2 * (2 * (L + |b|) * h) * (pS * KT / pmin) * (pmin * (1 - KT)) =
        2 * (1 - KT) * ((2 * (L + |b|) * h) * pS * KT) := by
      field_simp
    rw [e]
    have : 0 ≤ (2 * (L + |b|) * h) * pS * KT := by positivity
    nlinarith
  have h2 : 2 * (2 * (L + |b|) * h) ≤ 4 * K1 * h := by nlinarith
  have hT2a : 2 * (2 * (L + |b|) * h) * A1 ≤ Δ * qK / 100 := by
    have e2 : 4 * K1 * ((qS + 1) * Δ) * (qK / (400 * (qS + 1) * K1)) = Δ * qK / 100 := by
      field_simp; ring
    calc 2 * (2 * (L + |b|) * h) * A1 ≤ 4 * K1 * h * A1 := mul_le_mul_of_nonneg_right h2 hA10
      _ ≤ 4 * K1 * ((qS + 1) * Δ) * A1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hhq (by linarith)) hA10
      _ ≤ 4 * K1 * ((qS + 1) * Δ) * (qK / (400 * (qS + 1) * K1)) :=
          mul_le_mul_of_nonneg_left hA1q (by positivity)
      _ = Δ * qK / 100 := e2
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  have hT1a : 2 * ε * h ≤ Δ * qK / 100 := by
    have : 2 * ε * h ≤ 2 * ε * ((qS + 1) * Δ) := mul_le_mul_of_nonneg_left hhq (by positivity)
    have e : 2 * ε * ((qS + 1) * Δ) = Δ * qK / 100 := by rw [hε]; field_simp; ring
    linarith
  have hε1 : ε ≤ 1 / 200 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  constructor
  · have hA1s : A1 ≤ 1 / 400 := by
      have : qK / (400 * (qS + 1) * K1) ≤ 1 / 400 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : qK ≤ (qS + 1) * K1 := by nlinarith
        nlinarith
      linarith
    have hb1 : 2 * (2 * (L + |b|) * h) * A1 ≤ 1 / 100 := by
      have h3 : 2 * (2 * (L + |b|) * h) ≤ 4 / 10 := by linarith
      have := mul_le_mul h3 hA1s hA10 (by norm_num)
      linarith
    have hb2 : 2 * ε * h ≤ 1 / 100 := by
      have := mul_le_mul hε1 hh1 hh0.le (by norm_num)
      linarith
    linarith
  · have hfirst : Δ * qK / 6 ≤ Δ * pmin * qK / (pmax + pS * KT) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : 0 ≤ Δ * qK := by positivity
      nlinarith
    have : 0 < Δ * qK := by positivity
    linarith

/-- Far-field distortion from a Lipschitz prior: `p(θ)|shiftDist| = |p(θ+h)e^{-bh} - p(θ)|`. -/
lemma far_bound (G : RegimeGame) (hppos : ∀ x, 0 < G.p x) {pS L b h : ℝ}
    (hpS : ∀ x, G.p x ≤ pS) (hpLip : ∀ s t, |G.p s - G.p t| ≤ L * pS * |s - t|) (hh0 : 0 < h)
    (hbh : |b| * h ≤ 1 / 10) (hb0 : 0 ≤ |b|) (hL0 : 0 ≤ L) (θ : ℝ) :
    G.p θ * |shiftDist G h b θ| ≤ 2 * (L + |b|) * h * pS := by
  have hp := hppos θ
  have hpS0 : 0 ≤ pS := hp.le.trans (hpS θ)
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(b * h)) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have e : G.p θ * |shiftDist G h b θ| = |E * (G.p (θ + h) - G.p θ) + (E - 1) * G.p θ| := by
    unfold shiftDist
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]
    congr 1
    rw [hE, Real.exp_neg]
    field_simp
    ring
  rw [e]
  have hx : |-(b * h)| ≤ 1 := by
    rw [abs_neg, abs_mul, abs_of_pos hh0]; linarith
  have hE1 : |E - 1| ≤ 2 * (|b| * h) := by
    rw [hE]
    have := abs_exp_sub_one_le hx
    rwa [abs_neg, abs_mul, abs_of_pos hh0] at this
  have hE2 : E ≤ 2 := by
    have := (abs_le.1 hE1).2; linarith
  have hL1 : |G.p (θ + h) - G.p θ| ≤ L * pS * h := by
    have := hpLip (θ + h) θ
    rwa [show θ + h - θ = h by ring, abs_of_pos hh0] at this
  calc |E * (G.p (θ + h) - G.p θ) + (E - 1) * G.p θ|
      ≤ |E * (G.p (θ + h) - G.p θ)| + |(E - 1) * G.p θ| := abs_add_le _ _
    _ = E * |G.p (θ + h) - G.p θ| + |E - 1| * G.p θ := by
        rw [abs_mul, abs_mul, abs_of_pos hE0, abs_of_pos hp]
    _ ≤ 2 * (L * pS * h) + 2 * (|b| * h) * pS :=
        add_le_add (mul_le_mul hE2 hL1 (abs_nonneg _) (by norm_num))
          (mul_le_mul hE1 (hpS θ) hp.le (by positivity))
    _ = 2 * (L + |b|) * h * pS := by ring

lemma loc_of_ball (G : RegimeGame) {b ε L r r0 θc : ℝ}
    (hball : ∀ s t, |s - θc| < r0 → |t - θc| < r0 →
      |Real.log (G.p s) - Real.log (G.p t) - b * (s - t)| ≤ ε * |s - t|)
    (hr0 : 0 < r0) (hrr0 : r ≤ r0) (hbL : |b| + ε ≤ L) :
    ∀ θ, |θ - θc| ≤ r / 2 → |Real.log (G.p θ) - Real.log (G.p θc)| ≤ L * |θ - θc| := by
  intro θ hθ
  have hr : 0 ≤ r := by have := abs_nonneg (θ - θc); linarith
  have hθ' : |θ - θc| < r0 := by linarith
  have hc' : |θc - θc| < r0 := by rw [sub_self, abs_zero]; exact hr0
  have h1 := hball θ θc hθ' hc'
  have h2 : |Real.log (G.p θ) - Real.log (G.p θc)| ≤ (|b| + ε) * |θ - θc| := by
    calc |Real.log (G.p θ) - Real.log (G.p θc)|
        ≤ |Real.log (G.p θ) - Real.log (G.p θc) - b * (θ - θc)| + |b * (θ - θc)| := by
          have := abs_add_le (Real.log (G.p θ) - Real.log (G.p θc) - b * (θ - θc)) (b * (θ - θc))
          rwa [sub_add_cancel] at this
      _ ≤ ε * |θ - θc| + |b| * |θ - θc| := by rw [abs_mul]; linarith
      _ = (|b| + ε) * |θ - θc| := by ring
  exact h2.trans (mul_le_mul_of_nonneg_right hbL (abs_nonneg _))

lemma lip_scale (G : RegimeGame) {pS Lp L b : ℝ} (hpS0 : 0 < pS)
    (hpL : ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|) (hLdef : L = Lp / pS + |b| + 1) :
    ∀ s t, |G.p s - G.p t| ≤ L * pS * |s - t| := by
  intro s t
  have h1 : Lp ≤ L * pS := by
    rw [hLdef, add_assoc, add_mul, div_mul_cancel₀ _ hpS0.ne']
    have := mul_nonneg (add_nonneg (abs_nonneg b) zero_le_one) hpS0.le
    linarith
  exact (hpL s t).trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))

lemma window_anti (G : RegimeGame) (hqc : Continuous G.q) (hqpos : ∀ x, 0 < G.q x)
    (hppos : ∀ x, 0 < G.p x) (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {qS pS : ℝ} (hqS : ∀ x, G.q x ≤ qS) (hpS : ∀ x, G.p x ≤ pS) (hpS0 : 0 < pS)
    {ς : ℝ} (hςpos : 0 < ς) (hς1' : ς ≤ 1) (θh : ℝ → ℝ) (hTm : StrictMono θh)
    (hTs : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k)
    {θc δ β uL uU u0 ε r0 r L b K1 : ℝ}
    (hTa : θc - 2 * δ < θh (θc - δ)) (hTb : θh (θc + δ) < θc + 2 * δ)
    (huL : Qc G.q uL < θc - β) (huU : θc + β < Qc G.q uU) (hδβ : δ ≤ β / 2)
    (hu0min : IsMinOn G.q (Icc uL uU) u0) (hqK0 : 0 < G.q u0) (hqKS : G.q u0 ≤ qS)
    (hεdef : ε = G.q u0 / (200 * (qS + 1))) (hε1 : ε ≤ 1 / 200)
    (hball : ∀ s t, |s - θc| < r0 → |t - θc| < r0 →
      |Real.log (G.p s) - Real.log (G.p t) - b * (s - t)| ≤ ε * |s - t|)
    (hr0' : 0 < r) (hδ0 : 0 < δ) (hrr0 : r ≤ r0) (hrK : r * K1 ≤ 1) (hδr : δ ≤ r / 20)
    (hL0 : 0 ≤ L)
    (hpLip : ∀ s t, |G.p s - G.p t| ≤ L * pS * |s - t|)
    (hloc : ∀ θ, |θ - θc| ≤ r / 2 → |Real.log (G.p θ) - Real.log (G.p θc)| ≤ L * |θ - θc|)
    (hK1 : K1 = L + |b| + 1)
    (hKT : (∫ u in Ici (r / 4 / ς), G.q u) + (∫ u in Iio (-(r / 4) / ς), G.q u) <
      min (1 / 2) (min (G.p θc * Real.exp (L * (r / 2)) / pS)
        (G.q u0 * (G.p θc * Real.exp (-(L * (r / 2)))) / (400 * (qS + 1) * K1 * pS))))
    (y1 y2 : ℝ) (hy1 : θc - δ ≤ y1) (hy2 : y2 ≤ θc + δ) (hy : y1 < y2) :
    G.condCdfTheta ς y2 (θh y2) < G.condCdfTheta ς y1 (θh y1) := by
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = r / 4 := ⟨_, rfl⟩
  rw [← hsdef] at hKT
  obtain ⟨pmin, hpmin⟩ : ∃ x : ℝ, x = G.p θc * Real.exp (-(L * (r / 2))) := ⟨_, rfl⟩
  obtain ⟨pmax, hpmax⟩ : ∃ x : ℝ, x = G.p θc * Real.exp (L * (r / 2)) := ⟨_, rfl⟩
  rw [← hpmin, ← hpmax] at hKT
  obtain ⟨KT, hKTdef⟩ : ∃ x : ℝ, x = (∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u) :=
    ⟨_, rfl⟩
  rw [← hKTdef] at hKT
  have hp00 := hppos θc
  have hpmin0 : 0 < pmin := by rw [hpmin]; positivity
  have hmono := Qc_strictMono hqi hqpos
  have hs0 : 0 < s := by rw [hsdef]; positivity
  have hK1' : 1 ≤ K1 := by have := abs_nonneg b; rw [hK1]; linarith
  obtain ⟨θ1, hθ1⟩ : ∃ t, t = θh y1 := ⟨_, rfl⟩
  obtain ⟨θ2, hθ2⟩ : ∃ t, t = θh y2 := ⟨_, rfl⟩
  rw [← hθ1, ← hθ2]
  have hf1 : θ1 = Qc G.q ((y1 - θ1) / ς) := by rw [hθ1]; exact thr_fix G hςpos hqi θh hTs y1
  have hf2 : θ2 = Qc G.q ((y2 - θ2) / ς) := by rw [hθ2]; exact thr_fix G hςpos hqi θh hTs y2
  obtain ⟨u1, hu1⟩ : ∃ u, u = (y1 - θ1) / ς := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u, u = (y2 - θ2) / ς := ⟨_, rfl⟩
  rw [← hu1] at hf1
  rw [← hu2] at hf2
  have hςu1 : ς * u1 = y1 - θ1 := by rw [hu1]; field_simp
  have hςu2 : ς * u2 = y2 - θ2 := by rw [hu2]; field_simp
  have hb1l : θc - 2 * δ < θ1 := by rw [hθ1]; exact lt_of_lt_of_le hTa (hTm.monotone hy1)
  have hb1u : θ1 < θc + 2 * δ := by
    rw [hθ1]; exact lt_of_le_of_lt (hTm.monotone (by linarith)) hTb
  have hb2l : θc - 2 * δ < θ2 := by
    rw [hθ2]; exact lt_of_lt_of_le hTa (hTm.monotone (by linarith))
  have hb2u : θ2 < θc + 2 * δ := by rw [hθ2]; exact lt_of_le_of_lt (hTm.monotone hy2) hTb
  have hu12 : u1 < u2 := by
    by_contra hle; push Not at hle
    have h1 : Qc G.q u2 ≤ Qc G.q u1 := hmono.monotone hle
    have h2 : ς * u2 ≤ ς * u1 := mul_le_mul_of_nonneg_left hle hςpos.le
    linarith
  obtain ⟨Δ, hΔdef⟩ : ∃ d, d = u2 - u1 := ⟨_, rfl⟩
  have hΔ : 0 < Δ := by rw [hΔdef]; linarith
  obtain ⟨h, hhdef⟩ : ∃ d, d = y2 - y1 := ⟨_, rfl⟩
  have hh0 : 0 < h := by rw [hhdef]; linarith
  have hQd : Qc G.q u2 - Qc G.q u1 ≤ qS * Δ := by
    rw [Qc_sub hqi u1 u2]
    have := intervalIntegral.integral_mono_on hu12.le (hqi.intervalIntegrable)
      (intervalIntegrable_const (c := qS)) (fun u _ => hqS u)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [hΔdef]; linarith
  have hQd0 : 0 ≤ Qc G.q u2 - Qc G.q u1 := by linarith [hmono hu12]
  have hςΔ' : ς * Δ = ς * u2 - ς * u1 := by rw [hΔdef, mul_sub]
  have hhΔ : h = (θ2 - θ1) + ς * Δ := by rw [hhdef, hςΔ']; linarith
  have hςΔ : ς * Δ ≤ h := by rw [hhΔ]; linarith
  have hhq : h ≤ (qS + 1) * Δ := by
    have : ς * Δ ≤ 1 * Δ := mul_le_mul_of_nonneg_right hς1' hΔ.le
    have e : (qS + 1) * Δ = qS * Δ + 1 * Δ := by ring
    rw [hhΔ, e]; linarith
  have hh2δ : h ≤ 2 * δ := by rw [hhdef]; linarith
  have hθ2e : θ2 = θ1 - ς * Δ + h := by linarith
  have huL1 : uL < u1 := by
    by_contra hle; push Not at hle
    have := hmono.monotone hle; linarith
  have huU2 : u2 < uU := by
    by_contra hle; push Not at hle
    have := hmono.monotone hle; linarith
  have hqKp : ∀ θ ∈ Ioc (θ1 - ς * Δ) θ1, G.q u0 ≤ G.q ((y1 - θ) / ς) := by
    intro θ hθ
    have e1 : u1 * ς = y1 - θ1 := by rw [mul_comm]; exact hςu1
    have e2 : u2 * ς = y1 - θ1 + ς * Δ := by rw [mul_comm, hςΔ'] ; linarith
    have hz1 : u1 ≤ (y1 - θ) / ς := by
      rw [le_div_iff₀ hςpos]; linarith [hθ.2]
    have hz2 : (y1 - θ) / ς ≤ u2 := by
      rw [div_le_iff₀ hςpos]; linarith [hθ.1]
    exact isMinOn_iff.1 hu0min _ ⟨by linarith, by linarith⟩
  have h5 : 5 * δ ≤ s := by rw [hsdef]; linarith
  have hsub : Ioc (θ1 - ς * Δ) θ1 ⊆ Icc (y1 - s) (y1 + s) := by
    intro θ hθ
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hrs : s + δ ≤ r / 2 := by rw [hsdef]; linarith
  have hpN : ∀ θ ∈ Icc (y1 - s) (y1 + s), pmin ≤ G.p θ ∧ G.p θ ≤ pmax := by
    intro θ hθ
    have hd : |θ - θc| ≤ r / 2 := by
      rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
    rw [hpmin, hpmax]
    exact prior_near G hppos hL0 (hloc θ hd) hd
  have hLb : L + |b| ≤ K1 := by rw [hK1]; linarith
  have hLb0 : 0 ≤ L + |b| := by have := abs_nonneg b; linarith
  have hKh : K1 * h ≤ 1 / 10 := by
    have h1 : K1 * h ≤ K1 * (r / 10) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : K1 * (r / 10) = r * K1 / 10 := by ring
    linarith
  have hh1 : h ≤ 1 / 10 := by
    have : 1 * h ≤ K1 * h := mul_le_mul_of_nonneg_right hK1' hh0.le
    linarith
  have hρn : ∀ θ ∈ Icc (y1 - s) (y1 + s), |shiftDist G h b θ| ≤ 2 * (ε * h) := by
    intro θ hθ
    have hd : |θ - θc| < r0 := by
      rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2]
    have hd' : |θ + h - θc| < r0 := by
      rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2]
    have := hball (θ + h) θ hd' hd
    rw [show θ + h - θ = h by ring, abs_of_pos hh0] at this
    apply dist_bound G hppos this
    have : ε * h ≤ (1 / 200) * 1 := mul_le_mul hε1 (by linarith) hh0.le (by norm_num)
    linarith
  have hρf : ∀ θ, G.p θ * |shiftDist G h b θ| ≤ 2 * (L + |b|) * h * pS :=
    far_bound G hppos hpS hpLip hh0 (by
      have : |b| * h ≤ K1 * h := mul_le_mul_of_nonneg_right (by rw [hK1]; linarith) hh0.le
      linarith) (by linarith [abs_nonneg b]) hL0
  have hKT0 : 0 ≤ KT := by
    rw [hKTdef]
    exact add_nonneg (setIntegral_nonneg measurableSet_Ici (fun u _ => (hqpos u).le))
      (setIntegral_nonneg measurableSet_Iio (fun u _ => (hqpos u).le))
  have hKTh : KT ≤ 1 / 2 := hKT.le.trans (min_le_left _ _)
  have hKTp : KT ≤ pmax / pS := hKT.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKTq : KT ≤ G.q u0 * pmin / (400 * (qS + 1) * K1 * pS) :=
    hKT.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hKTp' : pS * KT ≤ pmax := by rw [le_div_iff₀ hpS0] at hKTp; linarith
  have hpm3 : pmax ≤ 3 * pmin := by
    rw [hpmax, hpmin]
    have hLr : L * r ≤ 1 := by
      have : L * r ≤ K1 * r := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg b]) hr0'.le
      linarith [mul_comm r K1]
    have : Real.exp (L * (r / 2)) ≤ 3 * Real.exp (-(L * (r / 2))) := by
      have e : Real.exp (L * (r / 2)) = Real.exp (L * r) * Real.exp (-(L * (r / 2))) := by
        rw [← Real.exp_add]; ring_nf
      rw [e]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      calc Real.exp (L * r) ≤ Real.exp 1 := Real.exp_le_exp.2 hLr
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have := mul_le_mul_of_nonneg_left this hp00.le
    linarith
  obtain ⟨hM, hpos⟩ := arith_bounds (L := L) (b := b) hΔ hqK0 hpmin0 hpS0 hKT0 hKTh hKTp' hKTq
    hpm3 hhq hh0 hh1 hLb hLb0 hK1' hqKS hKh (by rw [hpmax]; positivity) hεdef
  have hρn' : ∀ θ ∈ Icc (y1 - s) (y1 + s), |shiftDist G h b θ| ≤ 2 * ε * h := by
    intro θ hθ; have := hρn θ hθ; linarith
  have hρf' : ∀ θ, G.p θ * |shiftDist G h b θ| ≤ 2 * (L + |b|) * h * pS := hρf
  have hcore := core_compare2 G hςpos hqc hqpos hppos hqi hq1 hpi hqS hpS (y1 := y1) (h := h)
    (θ1 := θ1) (Δ := Δ) (b := b) (s := s) (pmin := pmin) (pmax := pmax) (qK := G.q u0)
    (ρn := 2 * ε * h) (ρf := 2 * (L + |b|) * h) hΔ hs0.le hpmin0 hqK0.le (by positivity)
    hpN hsub hqKp hρn' hρf' (by rw [← hKTdef]; exact hKTh) (by rw [← hKTdef]; exact hM)
  rw [← hKTdef, show y1 + h = y2 by rw [hhdef]; ring, ← hθ2e] at hcore
  linarith

theorem single_crossing_main (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {c : ℝ} (hc : 0 < c) {b Lp : ℝ}
    (hpL : ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hstr : HasStrictDerivAt (fun θ => Real.log (G.p θ)) b (1 / (1 + c))) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς → ∃ xs : ℝ,
      (∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
      (∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0) := by
  set θc : ℝ := 1 / (1 + c) with hθc
  have hθc0 : 0 < θc := by rw [hθc]; positivity
  have hθc1 : θc < 1 := by rw [hθc, div_lt_one (by linarith)]; linarith
  obtain ⟨qS, hqS'⟩ := hqb
  have hqS : ∀ x, G.q x ≤ qS := fun x => hqS' ⟨x, rfl⟩
  obtain ⟨pS, hpS'⟩ := hpb
  have hpS : ∀ x, G.p x ≤ pS := fun x => hpS' ⟨x, rfl⟩
  have hpS0 : 0 < pS := (hppos 0).trans_le (hpS 0)
  have hLp0 : 0 ≤ Lp := by
    have := hpL 1 0
    have h2 : |(1 : ℝ) - 0| = 1 := by norm_num
    rw [h2, mul_one] at this
    exact (abs_nonneg _).trans this
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Lp / pS + |b| + 1 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hLdef]; have := abs_nonneg b; positivity
  have hpLip := lip_scale G hpS0 hpL hLdef
  -- the band of critical states and the compact range of normalized gaps
  set β : ℝ := min θc (1 - θc) / 2 with hβ
  have hβ0 : 0 < β := by rw [hβ]; exact half_pos (lt_min hθc0 (by linarith))
  have hβ1 : β < θc := by
    have : min θc (1 - θc) ≤ θc := min_le_left _ _
    rw [hβ]; linarith
  have hβ2 : β < 1 - θc := by
    have : min θc (1 - θc) ≤ 1 - θc := min_le_right _ _
    rw [hβ]; linarith
  obtain ⟨uL, huL⟩ := (Qc_bot.eventually (gt_mem_nhds (show (0 : ℝ) < θc - β by linarith))).exists
    (f := atBot) (p := fun u => Qc G.q u < θc - β)
  obtain ⟨uU, huU⟩ := ((Qc_top hqi hq1).eventually
    (lt_mem_nhds (show θc + β < 1 by linarith))).exists
  have hmono := Qc_strictMono hqi hqpos
  have huLU : uL < uU := hmono.lt_iff_lt.1 (by linarith)
  obtain ⟨u0, hu0, hu0min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 huLU.le) hqc.continuousOn
  set qK := G.q u0 with hqKdef
  have hqK0 : 0 < qK := hqpos u0
  have hqKS : qK ≤ qS := hqS u0
  have hqS1 : 0 < qS + 1 := by linarith
  set K1 : ℝ := L + |b| + 1 with hK1def
  have hK1 : 1 ≤ K1 := by have := abs_nonneg b; rw [hK1def]; linarith
  set ε : ℝ := qK / (200 * (qS + 1)) with hεdef
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 200 := by
    rw [hεdef, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨r0, hr0, hball⟩ := strict_ball hstr hε0
  set r : ℝ := min r0 (1 / K1) with hr
  have hr0' : 0 < r := lt_min hr0 (by positivity)
  have hrr0 : r ≤ r0 := min_le_left _ _
  have hrK : r * K1 ≤ 1 := by
    have : r ≤ 1 / K1 := min_le_right _ _
    rwa [le_div_iff₀ (by linarith)] at this
  set s : ℝ := r / 4 with hsdef
  have hs0 : 0 < s := by positivity
  set δ : ℝ := min (r / 20) (β / 2) with hδdef
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδr : δ ≤ r / 20 := min_le_left _ _
  have hδβ : δ ≤ β / 2 := min_le_right _ _
  have hloc := loc_of_ball G (L := L) hball hr0 hrr0 (by
    rw [hLdef]; have := div_nonneg hLp0 hpS0.le; linarith)
  set p0 := G.p θc with hp0
  have hp00 : 0 < p0 := hppos θc
  set pmin := p0 * Real.exp (-(L * (r / 2))) with hpmin
  set pmax := p0 * Real.exp (L * (r / 2)) with hpmax
  have hpmin0 : 0 < pmin := by positivity
  have hpmax0 : 0 < pmax := by positivity
  set Tmax : ℝ := min (1 / 2) (min (pmax / pS) (qK * pmin / (400 * (qS + 1) * K1 * pS)))
    with hTmax
  have hTmax0 : 0 < Tmax := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  -- eventual conditions
  obtain ⟨ς1, hς1, Hloc⟩ :=
    ReputationExit.crossing_localization G hqc hpc hqpos hppos ⟨qS, hqS'⟩ ⟨pS, hpS'⟩ hqi hq1 hpi
      hc hδ0
  set T := ThrE G hqpos hqi hq1 with hT
  have hlim : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → Tendsto (fun ς => T ς a) (𝓝[>] 0) (𝓝 a) := by
    intro a ha0 ha1
    have := ReputationExit.threshold_small_noise G hqpos hqi hq1 a (fun ς => T ς a)
      (fun ς hς θ => (ThrE_spec G hqpos hqi hq1 hς).2 a θ)
    rwa [min_eq_left ha1, max_eq_right ha0] at this
  have hA' := hlim (θc - δ) (by linarith) (by linarith)
  have hB' := hlim (θc + δ) (by linarith) (by linarith)
  obtain ⟨ς2, hς2, H2⟩ := evIoo5 (hA'.eventually (Ioi_mem_nhds (show θc - 2 * δ < θc - δ by linarith)))
  obtain ⟨ς3, hς3, H3⟩ := evIoo5 (hB'.eventually (Iio_mem_nhds (show θc + δ < θc + 2 * δ by linarith)))
  obtain ⟨ς4, hς4, H4⟩ := evIoo5 ((tail_small hqi hq1 hs0).eventually (Iio_mem_nhds hTmax0))
  refine ⟨min (min ς1 ς2) (min ς3 (min ς4 1)),
    lt_min (lt_min hς1 hς2) (lt_min hς3 (lt_min hς4 one_pos)), fun ς hς hA3 => ?_⟩
  have hςpos : 0 < ς := hς.1
  have hςlt : ς < min (min ς1 ς2) (min ς3 (min ς4 1)) := hς.2
  have h1 : ς ∈ Ioo 0 ς1 := ⟨hςpos, by
    exact lt_of_lt_of_le hςlt ((min_le_left _ _).trans (min_le_left _ _))⟩
  have h2 : ς ∈ Ioo 0 ς2 := ⟨hςpos, by
    exact lt_of_lt_of_le hςlt ((min_le_left _ _).trans (min_le_right _ _))⟩
  have h3 : ς ∈ Ioo 0 ς3 := ⟨hςpos, by
    exact lt_of_lt_of_le hςlt ((min_le_right _ _).trans (min_le_left _ _))⟩
  have h4 : ς ∈ Ioo 0 ς4 := ⟨hςpos, by
    exact lt_of_lt_of_le hςlt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hς1' : ς ≤ 1 := (lt_of_lt_of_le hςlt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le
  obtain ⟨Hpos, Hneg⟩ := Hloc ς h1 hA3
  obtain ⟨hTm, hTs⟩ := ThrE_spec G hqpos hqi hq1 hςpos
  have hΦ : ∀ y, G.gain ς c (RegimeGame.cutoff y).1 y =
      (1 + c) * G.condCdfTheta ς y (T ς y) - c := fun y =>
    (ReputationExit.gain_cost_difference G hςpos hA3 y y (T ς) hTs).1 c
  have hcont : Continuous (fun y => G.gain ς c (RegimeGame.cutoff y).1 y) :=
    (ReputationExit.cutoff_gain_continuous G hςpos hA3 (T ς) hTs).2.2.2 c
  set KT := (∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u) with hKT
  have hKT : KT < Tmax := H4 ς h4
  have hTa : θc - 2 * δ < T ς (θc - δ) := H2 ς h2
  have hTb : T ς (θc + δ) < θc + 2 * δ := H3 ς h3
  -- strict monotonicity of the posterior probability of regime change on the window
  have hanti : ∀ y1 y2, θc - δ ≤ y1 → y2 ≤ θc + δ → y1 < y2 →
      G.condCdfTheta ς y2 (T ς y2) < G.condCdfTheta ς y1 (T ς y1) := by
    intro y1 y2 hy1 hy2 hy
    exact window_anti G hqc hqpos hppos hqi hq1 hpi hqS hpS hpS0 hςpos hς1' (T ς) hTm hTs hTa hTb
      huL huU hδβ hu0min hqK0 hqKS hεdef hε1 hball hr0' hδ0 hrr0 hrK hδr hL0 hpLip hloc hK1def
      hKT y1 y2 hy1 hy2 hy
  -- conclusion
  have hΦa : 0 < G.gain ς c (RegimeGame.cutoff (θc - δ)).1 (θc - δ) := Hpos _ le_rfl
  have hΦb : G.gain ς c (RegimeGame.cutoff (θc + δ)).1 (θc + δ) < 0 := Hneg _ le_rfl
  obtain ⟨xs, hxs, hxs0⟩ : ∃ xs ∈ Icc (θc - δ) (θc + δ),
      G.gain ς c (RegimeGame.cutoff xs).1 xs = 0 := by
    have := intermediate_value_Icc' (show θc - δ ≤ θc + δ by linarith) hcont.continuousOn
    exact this ⟨hΦb.le, hΦa.le⟩
  have hstrict : ∀ y1 y2, θc - δ ≤ y1 → y2 ≤ θc + δ → y1 < y2 →
      G.gain ς c (RegimeGame.cutoff y2).1 y2 < G.gain ς c (RegimeGame.cutoff y1).1 y1 := by
    intro y1 y2 hy1 hy2 hy
    rw [hΦ, hΦ]
    have := mul_lt_mul_of_pos_left (hanti y1 y2 hy1 hy2 hy) (by linarith : (0 : ℝ) < 1 + c)
    linarith
  refine ⟨xs, fun y hy => ?_, fun y hy => ?_⟩
  · by_cases hyl : y ≤ θc - δ
    · exact Hpos y hyl
    · push Not at hyl
      have := hstrict y xs hyl.le hxs.2 hy
      rwa [hxs0] at this
  · by_cases hyr : θc + δ ≤ y
    · exact Hneg y hyr
    · push Not at hyr
      have := hstrict xs y hxs.1 hyr.le hy
      rwa [hxs0] at this

end

end ReputationExit.T5



namespace ReputationExit.SN

open MeasureTheory Set Filter Topology P5 T5

noncomputable section

lemma deriv_ball {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ θ, |θ - x| < r → |f θ - f x - d * (θ - x)| ≤ ε * |θ - x| := by
  have h1 := (hasDerivAt_iff_isLittleO.1 h).def hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨r, hr, fun θ hθ => ?_⟩
  have := hball (by rwa [Real.dist_eq])
  simp only [Real.norm_eq_abs, smul_eq_mul] at this
  rwa [mul_comm d]

lemma cdf_formula (G : RegimeGame) (ς x t : ℝ) : G.condCdfTheta ς x t =
    (∫ θ in Iic t, G.postWeight ς x θ) / ∫ θ, G.postWeight ς x θ := by
  unfold RegimeGame.condCdfTheta RegimeGame.postDensity; rw [integral_div]

/-- The quantity `Φ(e)`, the shift-comparison bound per unit of shift. -/
def Phi (d ε B2 A K qS pmin Z0 ς e : ℝ) : ℝ :=
  2 * (|d| * ς * (4 * e) + 2 * ((A * (2 + 2 * (2 * K) ^ 2) ^ 2) * Real.pi *
    (ε * ς * (K + 1) + 2 * B2 * ς ^ 2 * (K ^ 2 + 1))) +
    qS * (ε * ((3 * K + Z0) * ς) + B2 * ((3 * K + Z0) * ς) ^ 2)) / (pmin * ς)

/-- **Window monotonicity.** Within `K ς` of `θc`, the posterior probability of regime change at the
critical state strictly decreases in the cutoff. -/
theorem win_mono (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hς1 : ς ≤ 1) (hqc : Continuous G.q)
    (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x) (hqi : Integrable G.q)
    (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p) {qS pS A : ℝ} (hqS : ∀ x, G.q x ≤ qS)
    (hpS : ∀ x, G.p x ≤ pS)
    (hqA : ∀ w, G.q w * (1 + w ^ 2) ^ 2 ≤ A) (q' : ℝ → ℝ) (hqd : ∀ w, HasDerivAt G.q (q' w) w)
    (hq'A : ∀ w, |q' w| * (1 + w ^ 2) ^ 2 ≤ A)
    (θh : ℝ → ℝ) (hTs : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k)
    {θc p0 d ε B2 pmin K Z0 uL uU qK r Y1 : ℝ} (hε : 0 ≤ ε) (hB2 : 0 ≤ B2) (hpmin : 0 < pmin)
    (hK : 0 ≤ K) (hqK0 : 0 < qK) (hqK : ∀ u ∈ Icc uL uU, qK ≤ G.q u) (hZL : |uL| ≤ Z0) (hZU : |uU| ≤ Z0)
    (hD : ∀ θ, |G.p θ - p0 - d * (θ - θc)| ≤ ε * |θ - θc| + B2 * (θ - θc) ^ 2)
    (hpminr : ∀ θ, |θ - θc| < r → pmin ≤ G.p θ)
    (hz : ∀ y, |y - θc| ≤ K * ς → uL ≤ (y - θh y) / ς ∧ (y - θh y) / ς ≤ uU)
    (hwin : (3 * K + Z0) * ς < r)
    (hE : ∀ η, 0 ≤ η → η ≤ K * ς → Err d ε B2 A pmin ς η ≤ ς * Y1) (hY1 : ς * Y1 ≤ 1 / 2)
    (hfin : Phi d ε B2 A K qS pmin Z0 ς (ς * Y1) ≤ pmin * qK / ((qS + 1) * pS) / 2)
    (y1 y2 : ℝ) (hy1 : |y1 - θc| ≤ K * ς) (hy2 : |y2 - θc| ≤ K * ς) (hy : y1 < y2) :
    G.condCdfTheta ς y2 (θh y2) < G.condCdfTheta ς y1 (θh y1) := by
  have hpS0 : 0 < pS := (hppos 0).trans_le (hpS 0)
  have hmono := Qc_strictMono hqi hqpos
  set T1 := θh y1 with hT1
  set T2 := θh y2 with hT2
  set z1 := (y1 - T1) / ς with hz1
  set z2 := (y2 - T2) / ς with hz2
  have hf1 : T1 = Qc G.q z1 := thr_fix G hς hqi θh hTs y1
  have hf2 : T2 = Qc G.q z2 := thr_fix G hς hqi θh hTs y2
  have hςz1 : ς * z1 = y1 - T1 := by rw [hz1]; field_simp
  have hςz2 : ς * z2 = y2 - T2 := by rw [hz2]; field_simp
  have hz12 : z1 < z2 := by
    by_contra hle; push Not at hle
    have h1 : Qc G.q z2 ≤ Qc G.q z1 := hmono.monotone hle
    have h2 : ς * z2 ≤ ς * z1 := mul_le_mul_of_nonneg_left hle hς.le
    linarith
  set h := y2 - y1 with hhdef
  have hh0 : 0 < h := by rw [hhdef]; linarith
  have hy2e : y2 = y1 + h := by rw [hhdef]; ring
  have hh2K : h ≤ 2 * K * ς := by
    rw [hhdef]; have := abs_le.1 hy1; have := abs_le.1 hy2; linarith
  have hQd : Qc G.q z2 - Qc G.q z1 ≤ qS * (z2 - z1) := by
    rw [Qc_sub hqi z1 z2]
    have := intervalIntegral.integral_mono_on hz12.le (hqi.intervalIntegrable)
      (intervalIntegrable_const (c := qS)) (fun u _ => hqS u)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hhz : h = (T2 - T1) + ς * (z2 - z1) := by rw [mul_sub, hςz1, hςz2, hhdef]; ring
  have hhq : h ≤ (qS + 1) * (z2 - z1) := by
    have : ς * (z2 - z1) ≤ 1 * (z2 - z1) := mul_le_mul_of_nonneg_right hς1 (by linarith)
    rw [hhz, hf1, hf2]; linarith
  have hT2lt : T2 < T1 + h := by
    have : ς * z1 < ς * z2 := mul_lt_mul_of_pos_left hz12 hς
    linarith
  -- z-ranges
  obtain ⟨hz1L, hz1U⟩ := hz y1 hy1
  obtain ⟨hz2L, hz2U⟩ := hz y2 hy2
  have hzabs : |z1| ≤ Z0 := by
    rw [abs_le]; have := abs_le.1 hZL; have := abs_le.1 hZU; constructor <;> linarith
  -- the mass of the thin interval
  set Z2 := ∫ θ, G.postWeight ς y2 θ with hZ2
  have hpw2 := pw_integrable G hς hqc hqS hqpos hpi y2
  have hZ2le : Z2 ≤ pS * ς := by
    calc Z2 ≤ ∫ θ, pS * G.q ((y2 - θ) / ς) :=
          integral_mono hpw2 ((ker_int hς hqi y2).const_mul _) (fun θ =>
            mul_le_mul_of_nonneg_right (hpS θ) (hqpos _).le)
      _ = pS * ς := by rw [integral_const_mul, ker_univ hς hq1 y2]
  have hZ2pos : 0 < Z2 := by
    have := integral_pos_iff_support_of_nonneg (f := G.postWeight ς y2)
      (fun θ => (mul_pos (hppos θ) (hqpos _)).le) hpw2
    rw [this]
    have hs : Function.support (G.postWeight ς y2) = univ := by
      ext θ; simp only [Function.mem_support, mem_univ, iff_true]
      exact (mul_pos (hppos θ) (hqpos _)).ne'
    rw [hs]; simp
  have hsplit : ∫ θ in Iic (T1 + h), G.postWeight ς y2 θ =
      (∫ θ in Iic T2, G.postWeight ς y2 θ) + ∫ θ in Ioc T2 (T1 + h), G.postWeight ς y2 θ := by
    rw [← Iic_union_Ioc_eq_Iic hT2lt.le]
    exact setIntegral_union (Set.disjoint_left.2 (fun x hx hx' => by
      simp only [mem_Iic] at hx; simp only [mem_Ioc] at hx'; linarith)) measurableSet_Ioc
      hpw2.integrableOn hpw2.integrableOn
  have hmassN : pmin * qK * (T1 + h - T2) ≤ ∫ θ in Ioc T2 (T1 + h), G.postWeight ς y2 θ := by
    have hc : ∫ θ in Ioc T2 (T1 + h), pmin * qK = pmin * qK * (T1 + h - T2) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hT2lt.le, smul_eq_mul]; ring
    rw [← hc]
    refine setIntegral_mono_on (integrableOn_const (by simp)) hpw2.integrableOn measurableSet_Ioc
      (fun θ hθ => ?_)
    have hθ1 : (y2 - θ) / ς < z2 := by
      rw [div_lt_iff₀ hς]; have := hθ.1; linarith
    have hθ2 : z1 ≤ (y2 - θ) / ς := by
      rw [le_div_iff₀ hς]; have := hθ.2; linarith
    have hqθ : qK ≤ G.q ((y2 - θ) / ς) := hqK _ ⟨by linarith, by linarith⟩
    have hθc : |θ - θc| < r := by
      have hT1c : |T1 - θc| ≤ (K + Z0) * ς := by
        have e : T1 - θc = (y1 - θc) - ς * z1 := by linarith
        rw [e]
        calc |y1 - θc - ς * z1| ≤ |y1 - θc| + |ς * z1| := abs_sub _ _
          _ ≤ K * ς + ς * Z0 := by
              rw [abs_mul, abs_of_pos hς]
              have := mul_le_mul_of_nonneg_left hzabs hς.le; linarith
          _ = (K + Z0) * ς := by ring
      have := abs_le.1 hT1c
      have hz2Z : ς * z2 ≤ ς * Z0 :=
        mul_le_mul_of_nonneg_left (hz2U.trans ((le_abs_self uU).trans hZU)) hς.le
      have hy2l := (abs_le.1 hy2).1
      have hT2l : θc - (K + Z0) * ς ≤ T2 := by linarith
      have hθl := hθ.1
      have hθu := hθ.2
      have hKς := mul_nonneg hK hς.le
      rw [abs_lt]; constructor <;> linarith
    have hpθ := hpminr θ hθc
    unfold RegimeGame.postWeight
    exact mul_le_mul hpθ hqθ hqK0.le (hppos θ).le
  have hmass : pmin * qK / ((qS + 1) * pS) * h ≤
      G.condCdfTheta ς y2 (T1 + h) - G.condCdfTheta ς y2 T2 := by
    rw [cdf_formula, cdf_formula, ← hZ2, hsplit, add_div, add_sub_cancel_left,
      le_div_iff₀ hZ2pos]
    have hzz : ς * h / (qS + 1) ≤ T1 + h - T2 := by
      rw [div_le_iff₀ (by linarith [(hqpos 0).trans_le (hqS 0)])]
      have : ς * (z2 - z1) = T1 + h - T2 := by linarith
      rw [← this]
      have := mul_le_mul_of_nonneg_left hhq hς.le
      linarith
    have hqS0 : 0 < qS + 1 := by linarith [(hqpos 0).trans_le (hqS 0)]
    calc pmin * qK / ((qS + 1) * pS) * h * Z2 ≤ pmin * qK / ((qS + 1) * pS) * h * (pS * ς) :=
          mul_le_mul_of_nonneg_left hZ2le (by positivity)
      _ = pmin * qK * (ς * h / (qS + 1)) := by field_simp
      _ ≤ pmin * qK * (T1 + h - T2) := mul_le_mul_of_nonneg_left hzz (by positivity)
      _ ≤ _ := hmassN
  -- the shift error
  have hρ : ∀ θ ∈ Ioc T1 (T1 + h), |θ - θc| ≤ (3 * K + Z0) * ς := by
    intro θ hθ
    have e : T1 - θc = (y1 - θc) - ς * z1 := by linarith
    have h1 : |T1 - θc| ≤ (K + Z0) * ς := by
      rw [e]
      calc |y1 - θc - ς * z1| ≤ |y1 - θc| + |ς * z1| := abs_sub _ _
        _ ≤ K * ς + ς * Z0 := by
            rw [abs_mul, abs_of_pos hς]
            have := mul_le_mul_of_nonneg_left hzabs hς.le; linarith
        _ = (K + Z0) * ς := by ring
    have := abs_le.1 h1
    have hθl := hθ.1
    have hθu := hθ.2
    have hKς := mul_nonneg hK hς.le
    have hZ0 : 0 ≤ Z0 := (abs_nonneg _).trans hZL
    have hZς := mul_nonneg hZ0 hς.le
    rw [abs_le]; constructor <;> linarith
  have hKr : K * ς < r := by
    have hKς := mul_nonneg hK hς.le
    have hZς := mul_nonneg ((abs_nonneg uL).trans hZL) hς.le
    linarith
  have hpy1 : pmin ≤ G.p y1 := hpminr y1 (lt_of_le_of_lt hy1 hKr)
  have hpy2 : pmin ≤ G.p (y1 + h) := by
    rw [← hy2e]; exact hpminr y2 (lt_of_le_of_lt hy2 hKr)
  have hEr1 := hE _ (abs_nonneg _) hy1
  have hE1 : Err d ε B2 A pmin ς |y1 - θc| ≤ 1 / 2 := hEr1.trans hY1
  have hE2 : Err d ε B2 A pmin ς |y1 + h - θc| ≤ 1 / 2 := by
    rw [← hy2e]; exact (hE _ (abs_nonneg _) hy2).trans hY1
  have hsc := shift_core G hς hqc hqpos hppos hqi hq1 hpi hqS hqA q' hqd hq'A hε hB2 hpmin hK hD
    (S := 2 * K) hh0 (by linarith) hy1 hpy2 hE1 hE2 hpy1 hρ
  rw [← hy2e] at hsc
  have hPhi : 2 * (|d| * h * ς * (4 * Err d ε B2 A pmin ς |y1 - θc|) +
        2 * (h * (A * (2 + 2 * (2 * K) ^ 2) ^ 2) * Real.pi *
          (ε * ς * (K + 1) + 2 * B2 * ς ^ 2 * (K ^ 2 + 1))) +
        h * qS * (ε * ((3 * K + Z0) * ς) + B2 * ((3 * K + Z0) * ς) ^ 2)) / (pmin * ς) ≤
      h * (pmin * qK / ((qS + 1) * pS) / 2) := by
    have e : 2 * (|d| * h * ς * (4 * Err d ε B2 A pmin ς |y1 - θc|) +
        2 * (h * (A * (2 + 2 * (2 * K) ^ 2) ^ 2) * Real.pi *
          (ε * ς * (K + 1) + 2 * B2 * ς ^ 2 * (K ^ 2 + 1))) +
        h * qS * (ε * ((3 * K + Z0) * ς) + B2 * ((3 * K + Z0) * ς) ^ 2)) / (pmin * ς) =
        h * Phi d ε B2 A K qS pmin Z0 ς (Err d ε B2 A pmin ς |y1 - θc|) := by
      unfold Phi; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hfin) hh0.le
    unfold Phi
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := abs_nonneg d
    have : |d| * ς * (4 * Err d ε B2 A pmin ς |y1 - θc|) ≤ |d| * ς * (4 * (ς * Y1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hfinal := (abs_le.1 (hsc.trans hPhi)).2
  have hμ : 0 < pmin * qK / ((qS + 1) * pS) := by
    have : 0 < qS + 1 := by linarith [(hqpos 0).trans_le (hqS 0)]
    positivity
  have := mul_pos hμ hh0
  linarith

end

end ReputationExit.SN



namespace ReputationExit.SN

open MeasureTheory Set Filter Topology P5 T5

noncomputable section

lemma errA {d ε B2 A pmin ς η K δ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε80 : ε ≤ pmin / 80)
    (hB2 : 0 ≤ B2) (hA : 0 ≤ A) (hpmin : 0 < pmin) (hς : 0 < ς) (hK : 0 < K)
    (hKd : 40 * (|d| + 1) * A * Real.pi ≤ K * pmin) (hςB : 80 * B2 * ς * A * Real.pi ≤ K * pmin)
    (hδB : 120 * B2 * δ ≤ pmin) (hη1 : K * ς ≤ η) (hη2 : η ≤ δ) (hδ1 : δ ≤ 1) :
    4 * Err d ε B2 A pmin ς η < η / 2 ∧ Err d ε B2 A pmin ς η ≤ 1 / 2 := by
  have hη0 : 0 < η := lt_of_lt_of_le (mul_pos hK hς) hη1
  have hpi := Real.pi_pos
  have hd := abs_nonneg d
  have t1 : (|d| + ε) * ς * A * Real.pi ≤ pmin * η / 40 := by
    have a1 : (|d| + ε) * ς * A * Real.pi ≤ (|d| + 1) * ς * A * Real.pi := by
      have : (|d| + ε) * ς ≤ (|d| + 1) * ς := mul_le_mul_of_nonneg_right (by linarith) hς.le
      have := mul_le_mul_of_nonneg_right this hA
      exact mul_le_mul_of_nonneg_right this hpi.le
    have a2 : 40 * ((|d| + 1) * ς * A * Real.pi) ≤ K * ς * pmin := by
      have := mul_le_mul_of_nonneg_right hKd hς.le
      linarith [show 40 * ((|d| + 1) * ς * A * Real.pi) = 40 * (|d| + 1) * A * Real.pi * ς by ring,
        show K * ς * pmin = K * pmin * ς by ring]
    have a3 : K * ς * pmin ≤ η * pmin := mul_le_mul_of_nonneg_right hη1 hpmin.le
    linarith
  have t2 : 2 * ε * η ≤ pmin * η / 40 := by
    have := mul_le_mul_of_nonneg_right hε80 hη0.le; linarith
  have t3 : B2 * (2 * ς ^ 2 * A * Real.pi) ≤ pmin * η / 40 := by
    have := mul_le_mul_of_nonneg_right hςB hς.le
    have a3 : K * pmin * ς ≤ η * pmin := by
      have := mul_le_mul_of_nonneg_right hη1 hpmin.le; linarith [show K * pmin * ς = K * ς * pmin by ring]
    nlinarith
  have t4 : B2 * (3 * η ^ 2) ≤ pmin * η / 40 := by
    have := mul_le_mul_of_nonneg_right hδB hη0.le
    have a : B2 * η ≤ B2 * δ := mul_le_mul_of_nonneg_left hη2 hB2
    nlinarith
  have hN : (|d| + ε) * ς * A * Real.pi + 2 * ε * η + B2 * (2 * ς ^ 2 * A * Real.pi + 3 * η ^ 2) ≤
      pmin * η / 10 := by nlinarith
  have hE : Err d ε B2 A pmin ς η ≤ η / 10 := by
    unfold Err; rw [div_le_iff₀ hpmin]; linarith
  constructor <;> linarith

lemma errB {d ε B2 A pmin ς η K : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hB2 : 0 ≤ B2) (hA : 0 ≤ A)
    (hpmin : 0 < pmin) (hς : 0 < ς) (hς1 : ς ≤ 1) (hK : 0 ≤ K) (hη0 : 0 ≤ η) (hηK : η ≤ K * ς) :
    Err d ε B2 A pmin ς η ≤
      ς * (((|d| + 1) * A * Real.pi + 2 * K + B2 * (2 * A * Real.pi + 3 * K ^ 2)) / pmin) := by
  unfold Err
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hpmin]
  have hpi := Real.pi_pos
  have hd := abs_nonneg d
  have a1 : (|d| + ε) * ς * A * Real.pi ≤ (|d| + 1) * ς * A * Real.pi := by
    have : (|d| + ε) * ς ≤ (|d| + 1) * ς := mul_le_mul_of_nonneg_right (by linarith) hς.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hA) hpi.le
  have a2 : 2 * ε * η ≤ 2 * (K * ς) := by
    have : ε * η ≤ 1 * η := mul_le_mul_of_nonneg_right hε1 hη0; linarith
  have hς2 : ς ^ 2 ≤ ς := by nlinarith
  have a3 : ς ^ 2 * A * Real.pi ≤ ς * A * Real.pi :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hς2 hA) hpi.le
  have a4 : η ^ 2 ≤ K ^ 2 * ς := by
    have : η ^ 2 ≤ (K * ς) ^ 2 := pow_le_pow_left₀ hη0 hηK 2
    have : (K * ς) ^ 2 ≤ K ^ 2 * ς := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hς2 (sq_nonneg K)
    linarith
  have a5 : B2 * (2 * ς ^ 2 * A * Real.pi + 3 * η ^ 2) ≤ B2 * (2 * (ς * A * Real.pi) + 3 * (K ^ 2 * ς)) :=
    mul_le_mul_of_nonneg_left (by linarith) hB2
  have e : ς * ((|d| + 1) * A * Real.pi + 2 * K + B2 * (2 * A * Real.pi + 3 * K ^ 2)) =
      (|d| + 1) * ς * A * Real.pi + 2 * (K * ς) + B2 * (2 * (ς * A * Real.pi) + 3 * (K ^ 2 * ς)) := by
    ring
  rw [e]; linarith

/-- **Sign away from the critical state.** At distance between `K ς` and `δ` from `θc`, the posterior
probability of regime change at the critical state is on the correct side of `1 - θc`. -/
theorem far_sign (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hqc : Continuous G.q)
    (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x) (hqi : Integrable G.q)
    (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p) {qS A : ℝ} (hqS : ∀ x, G.q x ≤ qS)
    (hqA : ∀ w, G.q w * (1 + w ^ 2) ^ 2 ≤ A)
    (θh : ℝ → ℝ) (hTs : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k)
    {θc p0 d ε B2 pmin K Z0 uL uU δ r : ℝ} (hε : 0 ≤ ε) (hB2 : 0 ≤ B2) (hpmin : 0 < pmin)
    (hZL : |uL| ≤ Z0) (hZU : |uU| ≤ Z0) (hK2 : 2 * Z0 ≤ K)
    (hD : ∀ θ, |G.p θ - p0 - d * (θ - θc)| ≤ ε * |θ - θc| + B2 * (θ - θc) ^ 2)
    (hpminr : ∀ θ, |θ - θc| < r → pmin ≤ G.p θ) (hδr : δ < r)
    (hz : ∀ y, |y - θc| ≤ δ → uL ≤ (y - θh y) / ς ∧ (y - θh y) / ς ≤ uU)
    (hEf : ∀ η, K * ς ≤ η → η ≤ δ →
      4 * Err d ε B2 A pmin ς η < η / 2 ∧ Err d ε B2 A pmin ς η ≤ 1 / 2)
    (y : ℝ) (hy1 : K * ς ≤ |y - θc|) (hy2 : |y - θc| ≤ δ) :
    (θc < y → G.condCdfTheta ς y (θh y) < 1 - θc) ∧
      (y < θc → 1 - θc < G.condCdfTheta ς y (θh y)) := by
  obtain ⟨h4, hhalf⟩ := hEf _ hy1 hy2
  have hpy := hpminr y (lt_of_le_of_lt hy2 hδr)
  obtain ⟨hPK, -⟩ := post_kernel G hς hqc hqpos hppos hqi hq1 hpi hqS hqA hε hB2 hpmin hpy hD hhalf
  have hP := hPK (θh y)
  have hf : θh y = Qc G.q ((y - θh y) / ς) := thr_fix G hς hqi θh hTs y
  rw [← hf] at hP
  set z := (y - θh y) / ς with hzdef
  have hςz : ς * z = y - θh y := by rw [hzdef]; field_simp
  obtain ⟨hzL, hzU⟩ := hz y hy2
  have hzabs : |z| ≤ Z0 := by
    rw [abs_le]; have := abs_le.1 hZL; have := abs_le.1 hZU; constructor <;> linarith
  have hςzabs : |ς * z| ≤ |y - θc| / 2 := by
    rw [abs_mul, abs_of_pos hς]
    have := mul_le_mul_of_nonneg_left hzabs hς.le
    have : ς * (2 * Z0) ≤ ς * K := mul_le_mul_of_nonneg_left hK2 hς.le
    linarith [show ς * K = K * ς by ring]
  have hb := abs_le.1 hςzabs
  have hP' := abs_le.1 hP
  constructor
  · intro hlt
    have hη := abs_of_pos (by linarith : 0 < y - θc)
    linarith
  · intro hlt
    have hη := abs_of_neg (by linarith : y - θc < 0)
    linarith

end

end ReputationExit.SN



namespace ReputationExit.SN

open MeasureTheory Set Filter Topology P5 T5

noncomputable section

lemma pmin_near {p0 d ε r t v : ℝ} (hp0 : 0 < p0) (hε1 : ε ≤ 1) (hε0 : 0 ≤ ε)
    (hr : r ≤ p0 / (2 * (|d| + 1))) (ht : |t| < r) (hv : |v - p0 - d * t| ≤ ε * |t|) :
    p0 / 2 ≤ v := by
  have hd0 := abs_nonneg d
  have h4 : (|d| + 1) * r ≤ p0 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hr
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have h1 := (abs_le.1 hv).1
  have h2 : |d * t| ≤ |d| * r := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht.le hd0
  have h3 : ε * |t| ≤ 1 * r := mul_le_mul hε1 ht.le (abs_nonneg _) zero_le_one
  have h5 := (abs_le.1 h2).1
  nlinarith

theorem single_crossing_main (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    (q' : ℝ → ℝ) (hqd : ∀ w, HasDerivAt G.q (q' w) w) {A : ℝ}
    (hqA : ∀ w, G.q w * (1 + w ^ 2) ^ 2 ≤ A) (hq'A : ∀ w, |q' w| * (1 + w ^ 2) ^ 2 ≤ A)
    {c : ℝ} (hc : 0 < c) {d : ℝ} (hpd : HasDerivAt G.p d (1 / (1 + c))) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς → ∃ xs : ℝ,
      (∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
      (∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0) := by
  set θc : ℝ := 1 / (1 + c) with hθc
  have hθc0 : 0 < θc := by rw [hθc]; positivity
  have hθc1 : θc < 1 := by rw [hθc, div_lt_one (by linarith)]; linarith
  obtain ⟨qS, hqS'⟩ := hqb
  have hqS : ∀ x, G.q x ≤ qS := fun x => hqS' ⟨x, rfl⟩
  have hqS0 : 0 < qS := (hqpos 0).trans_le (hqS 0)
  obtain ⟨pS, hpS'⟩ := hpb
  have hpS : ∀ x, G.p x ≤ pS := fun x => hpS' ⟨x, rfl⟩
  have hpS0 : 0 < pS := (hppos 0).trans_le (hpS 0)
  have hA0 : 0 ≤ A := (mul_nonneg (hqpos 0).le (by positivity)).trans (hqA 0)
  have hpi0 := Real.pi_pos
  -- the band of critical states and the compact range of normalized gaps
  set β : ℝ := min θc (1 - θc) / 2 with hβ
  have hβ0 : 0 < β := by rw [hβ]; exact half_pos (lt_min hθc0 (by linarith))
  have hβ1 : β < θc := by
    have : min θc (1 - θc) ≤ θc := min_le_left _ _
    rw [hβ]; linarith
  have hβ2 : β < 1 - θc := by
    have : min θc (1 - θc) ≤ 1 - θc := min_le_right _ _
    rw [hβ]; linarith
  obtain ⟨uL, huL⟩ := (Qc_bot.eventually (gt_mem_nhds (show (0 : ℝ) < θc - β by linarith))).exists
    (f := atBot) (p := fun u => Qc G.q u < θc - β)
  obtain ⟨uU, huU⟩ := ((Qc_top hqi hq1).eventually
    (lt_mem_nhds (show θc + β < 1 by linarith))).exists
  have hmono := Qc_strictMono hqi hqpos
  have huLU : uL < uU := hmono.lt_iff_lt.1 (by linarith)
  obtain ⟨u0, hu0, hu0min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 huLU.le) hqc.continuousOn
  set qK := G.q u0 with hqKdef
  have hqK0 : 0 < qK := hqpos u0
  have hqK : ∀ u ∈ Icc uL uU, qK ≤ G.q u := fun u hu => isMinOn_iff.1 hu0min u hu
  set Z0 : ℝ := |uL| + |uU| with hZ0
  have hZL : |uL| ≤ Z0 := by rw [hZ0]; linarith [abs_nonneg uU]
  have hZU : |uU| ≤ Z0 := by rw [hZ0]; linarith [abs_nonneg uL]
  have hZ00 : 0 ≤ Z0 := (abs_nonneg _).trans hZL
  set p0 := G.p θc with hp0
  have hp00 : 0 < p0 := hppos θc
  set pmin := p0 / 2 with hpmin
  have hpmin0 : 0 < pmin := by positivity
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 * Z0 + 40 * (|d| + 1) * A * Real.pi / pmin + 1 := ⟨_, rfl⟩
  have hKa : 0 ≤ 40 * (|d| + 1) * A * Real.pi / pmin := by have := abs_nonneg d; positivity
  have hK0 : 0 < K := by rw [hKdef]; linarith
  have hK2 : 2 * Z0 ≤ K := by rw [hKdef]; linarith
  have hKd : 40 * (|d| + 1) * A * Real.pi ≤ K * pmin := by
    have : 40 * (|d| + 1) * A * Real.pi / pmin ≤ K := by rw [hKdef]; linarith
    rwa [div_le_iff₀ hpmin0] at this
  obtain ⟨A'', hA''⟩ : ∃ A'' : ℝ, A'' = A * (2 + 2 * (2 * K) ^ 2) ^ 2 := ⟨_, rfl⟩
  have hA''0 : 0 ≤ A'' := by rw [hA'']; positivity
  obtain ⟨Cρ, hCρ⟩ : ∃ Cρ : ℝ, Cρ = 3 * K + Z0 := ⟨_, rfl⟩
  have hCρ0 : 0 < Cρ := by rw [hCρ]; linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (4 * A'' * Real.pi * (K + 1) + 2 * qS * Cρ) / pmin := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  obtain ⟨μ0, hμ0⟩ : ∃ μ0 : ℝ, μ0 = pmin * qK / ((qS + 1) * pS) := ⟨_, rfl⟩
  have hμ00 : 0 < μ0 := by rw [hμ0]; positivity
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (min 1 (pmin / 80)) (μ0 / (4 * X)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hεdef ▸ lt_min (lt_min one_pos (by positivity)) (by positivity)
  have hε1 : ε ≤ 1 := hεdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hε80 : ε ≤ pmin / 80 := hεdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hεX : ε * X ≤ μ0 / 4 := by
    have : ε ≤ μ0 / (4 * X) := hεdef ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨r1, hr1, hball⟩ := deriv_ball hpd hε0
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (min r1 1) (p0 / (2 * (|d| + 1))) := ⟨_, rfl⟩
  have hd0 := abs_nonneg d
  have hr0 : 0 < r := hrdef ▸ lt_min (lt_min hr1 one_pos) (by positivity)
  have hrr1 : r ≤ r1 := hrdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hr1' : r ≤ 1 := hrdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hrp : r ≤ p0 / (2 * (|d| + 1)) := hrdef ▸ min_le_right _ _
  have hnear : ∀ θ, |θ - θc| < r → |G.p θ - p0 - d * (θ - θc)| ≤ ε * |θ - θc| :=
    fun θ hθ => hball θ (lt_of_lt_of_le hθ hrr1)
  obtain ⟨B2, hB2def⟩ : ∃ B2 : ℝ, B2 = (pS + p0 + |d| * r) / r ^ 2 := ⟨_, rfl⟩
  have hB20 : 0 ≤ B2 := by rw [hB2def]; positivity
  have hD : ∀ θ, |G.p θ - p0 - d * (θ - θc)| ≤ ε * |θ - θc| + B2 * (θ - θc) ^ 2 :=
    hB2def ▸ dbound hr0 hp00.le hpS (fun x => (hppos x).le) hnear hε0.le
  have hpminr : ∀ θ, |θ - θc| < r → pmin ≤ G.p θ := fun θ hθ =>
    pmin_near hp00 hε1 hε0.le hrp hθ (hnear θ hθ)
  obtain ⟨Y1, hY1⟩ : ∃ Y1 : ℝ, Y1 = ((|d| + 1) * A * Real.pi + 2 * K + B2 * (2 * A * Real.pi + 3 * K ^ 2)) / pmin := ⟨_, rfl⟩
  have hY10 : 0 ≤ Y1 := by rw [hY1]; positivity
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = (8 * |d| * Y1 + 8 * A'' * Real.pi * B2 * (K ^ 2 + 1) + 2 * qS * B2 * Cρ ^ 2) / pmin := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hYdef]; positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (min (r / 4) (β / 2)) (pmin / (120 * B2 + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδdef ▸ lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hδr4 : δ ≤ r / 4 := hδdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hδβ : δ ≤ β / 2 := hδdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hδB : 120 * B2 * δ ≤ pmin := by
    have : δ ≤ pmin / (120 * B2 + 1) := hδdef ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    have e : 120 * B2 * δ = δ * (120 * B2 + 1) - δ := by ring
    linarith
  have hδr : δ < r := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  -- eventual conditions
  obtain ⟨ς1, hς1, Hloc⟩ :=
    ReputationExit.crossing_localization G hqc hpc hqpos hppos ⟨qS, hqS'⟩ ⟨pS, hpS'⟩ hqi hq1 hpi
      hc hδ0
  set T := ThrE G hqpos hqi hq1 with hT
  have hlim : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → Tendsto (fun ς => T ς a) (𝓝[>] 0) (𝓝 a) := by
    intro a ha0 ha1
    have := ReputationExit.threshold_small_noise G hqpos hqi hq1 a (fun ς => T ς a)
      (fun ς hς θ => (ThrE_spec G hqpos hqi hq1 hς).2 a θ)
    rwa [min_eq_left ha1, max_eq_right ha0] at this
  have hA' := hlim (θc - δ) (by linarith) (by linarith)
  have hB' := hlim (θc + δ) (by linarith) (by linarith)
  obtain ⟨ς2, hς2, H2⟩ := evIoo5 (hA'.eventually (Ioi_mem_nhds (show θc - 2 * δ < θc - δ by linarith)))
  obtain ⟨ς3, hς3, H3⟩ := evIoo5 (hB'.eventually (Iio_mem_nhds (show θc + δ < θc + 2 * δ by linarith)))
  obtain ⟨ςc, hςc⟩ : ∃ ςc : ℝ, ςc = min (min (δ / K) (K * pmin / (80 * B2 * A * Real.pi + 1)))
    (min (μ0 / (4 * Y + 1)) (min (1 / (2 * Y1 + 1)) (r / (2 * Cρ)))) := ⟨_, rfl⟩
  have hςc0 : 0 < ςc := hςc ▸ lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨min (min ς1 ς2) (min ς3 (min ςc 1)),
    lt_min (lt_min hς1 hς2) (lt_min hς3 (lt_min hςc0 one_pos)), fun ς hς hA3 => ?_⟩
  have hςpos : 0 < ς := hς.1
  have hςlt : ς < min (min ς1 ς2) (min ς3 (min ςc 1)) := hς.2
  have h1 : ς ∈ Ioo 0 ς1 := ⟨hςpos, lt_of_lt_of_le hςlt ((min_le_left _ _).trans (min_le_left _ _))⟩
  have h2 : ς ∈ Ioo 0 ς2 := ⟨hςpos, lt_of_lt_of_le hςlt ((min_le_left _ _).trans (min_le_right _ _))⟩
  have h3 : ς ∈ Ioo 0 ς3 := ⟨hςpos, lt_of_lt_of_le hςlt ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hςc' : ς ≤ ςc := (lt_of_lt_of_le hςlt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))).le
  have hς1' : ς ≤ 1 := (lt_of_lt_of_le hςlt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le
  have hςa : K * ς ≤ δ := by
    have : ς ≤ δ / K := hςc'.trans (hςc ▸ (min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hK0] at this; linarith
  have hςb : 80 * B2 * ς * A * Real.pi ≤ K * pmin := by
    have : ς ≤ K * pmin / (80 * B2 * A * Real.pi + 1) :=
      hςc'.trans (hςc ▸ (min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    have e : 80 * B2 * ς * A * Real.pi = ς * (80 * B2 * A * Real.pi + 1) - ς := by ring
    linarith
  have hςY : ς * Y ≤ μ0 / 4 := by
    have : ς ≤ μ0 / (4 * Y + 1) := hςc'.trans (hςc ▸ (min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    have e : ς * (4 * Y + 1) = 4 * (ς * Y) + ς := by ring
    linarith
  have hςY1 : ς * Y1 ≤ 1 / 2 := by
    have : ς ≤ 1 / (2 * Y1 + 1) :=
      hςc'.trans (hςc ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at this
    have e : ς * (2 * Y1 + 1) = 2 * (ς * Y1) + ς := by ring
    linarith
  have hςr : Cρ * ς < r := by
    have : ς ≤ r / (2 * Cρ) :=
      hςc'.trans (hςc ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at this
    have e : Cρ * ς = ς * (2 * Cρ) / 2 := by ring
    linarith
  obtain ⟨Hpos, Hneg⟩ := Hloc ς h1 hA3
  obtain ⟨hTm, hTs⟩ := ThrE_spec G hqpos hqi hq1 hςpos
  have hΦ : ∀ y, G.gain ς c (RegimeGame.cutoff y).1 y =
      (1 + c) * G.condCdfTheta ς y (T ς y) - c := fun y =>
    (ReputationExit.gain_cost_difference G hςpos hA3 y y (T ς) hTs).1 c
  have hcont : Continuous (fun y => G.gain ς c (RegimeGame.cutoff y).1 y) :=
    (ReputationExit.cutoff_gain_continuous G hςpos hA3 (T ς) hTs).2.2.2 c
  have hTa : θc - 2 * δ < T ς (θc - δ) := H2 ς h2
  have hTb : T ς (θc + δ) < θc + 2 * δ := H3 ς h3
  -- normalized gaps stay in the compact range
  have hz : ∀ y, |y - θc| ≤ δ → uL ≤ (y - T ς y) / ς ∧ (y - T ς y) / ς ≤ uU := by
    intro y hy
    have hy' := abs_le.1 hy
    have hf : T ς y = Qc G.q ((y - T ς y) / ς) := thr_fix G hςpos hqi (T ς) hTs y
    have l1 : θc - 2 * δ < T ς y := lt_of_lt_of_le hTa (hTm.monotone (by linarith))
    have l2 : T ς y < θc + 2 * δ := lt_of_le_of_lt (hTm.monotone (by linarith)) hTb
    constructor
    · by_contra hlt; push Not at hlt
      have := hmono hlt; rw [← hf] at this; linarith
    · by_contra hlt; push Not at hlt
      have := hmono hlt; rw [← hf] at this; linarith
  have hzK : ∀ y, |y - θc| ≤ K * ς → uL ≤ (y - T ς y) / ς ∧ (y - T ς y) / ς ≤ uU :=
    fun y hy => hz y (hy.trans hςa)
  have hEw : ∀ η, 0 ≤ η → η ≤ K * ς → Err d ε B2 A pmin ς η ≤ ς * Y1 := by
    intro η hη0 hηK
    rw [hY1]
    exact errB hε0.le hε1 hB20 hA0 hpmin0 hςpos hς1' hK0.le hη0 hηK
  have hEf : ∀ η, K * ς ≤ η → η ≤ δ →
      4 * Err d ε B2 A pmin ς η < η / 2 ∧ Err d ε B2 A pmin ς η ≤ 1 / 2 :=
    fun η hη1 hη2 => errA hε0.le hε1 hε80 hB20 hA0 hpmin0 hςpos hK0 hKd hςb hδB hη1 hη2 hδ1
  have hfin : Phi d ε B2 A K qS pmin Z0 ς (ς * Y1) ≤ pmin * qK / ((qS + 1) * pS) / 2 := by
    have e : Phi d ε B2 A K qS pmin Z0 ς (ς * Y1) = ε * X + ς * Y := by
      unfold Phi; rw [hX, hYdef, hA'', hCρ]; field_simp; ring
    rw [e, ← hμ0]; linarith
  have hwin : (3 * K + Z0) * ς < r := by rw [← hCρ]; exact hςr
  -- strict monotonicity on the inner window
  have hanti : ∀ y1 y2, |y1 - θc| ≤ K * ς → |y2 - θc| ≤ K * ς → y1 < y2 →
      G.condCdfTheta ς y2 (T ς y2) < G.condCdfTheta ς y1 (T ς y1) :=
    fun y1 y2 hy1 hy2 hy => win_mono G hςpos hς1' hqc hqpos hppos hqi hq1 hpi hqS hpS hqA q' hqd
      hq'A (T ς) hTs hε0.le hB20 hpmin0 hK0.le hqK0 hqK hZL hZU hD hpminr hzK hwin hEw hςY1 hfin
      y1 y2 hy1 hy2 hy
  -- the sign between the windows
  have hfar := far_sign G hςpos hqc hqpos hppos hqi hq1 hpi hqS hqA (T ς) hTs hε0.le hB20 hpmin0
    hZL hZU hK2 hD hpminr hδr hz hEf
  have hgneg : ∀ y, θc + K * ς ≤ y → G.gain ς c (RegimeGame.cutoff y).1 y < 0 := by
    intro y hy
    by_cases hyd : θc + δ ≤ y
    · exact Hneg y hyd
    · push Not at hyd
      have hKς := mul_pos hK0 hςpos
      have habs : |y - θc| = y - θc := abs_of_pos (by linarith)
      have := (hfar y (by rw [habs]; linarith) (by rw [habs]; linarith)).1 (by linarith)
      rw [hΦ]
      have e : (1 + c) * (1 - θc) = c := by rw [hθc]; field_simp; ring
      have := mul_lt_mul_of_pos_left this (by linarith : (0 : ℝ) < 1 + c)
      linarith
  have hgpos : ∀ y, y ≤ θc - K * ς → 0 < G.gain ς c (RegimeGame.cutoff y).1 y := by
    intro y hy
    by_cases hyd : y ≤ θc - δ
    · exact Hpos y hyd
    · push Not at hyd
      have hKς := mul_pos hK0 hςpos
      have habs : |y - θc| = θc - y := by rw [abs_of_neg (by linarith)]; ring
      have := (hfar y (by rw [habs]; linarith) (by rw [habs]; linarith)).2 (by linarith)
      rw [hΦ]
      have e : (1 + c) * (1 - θc) = c := by rw [hθc]; field_simp; ring
      have := mul_lt_mul_of_pos_left this (by linarith : (0 : ℝ) < 1 + c)
      linarith
  have hKς0 : 0 < K * ς := mul_pos hK0 hςpos
  have hΦa : 0 < G.gain ς c (RegimeGame.cutoff (θc - K * ς)).1 (θc - K * ς) := hgpos _ le_rfl
  have hΦb : G.gain ς c (RegimeGame.cutoff (θc + K * ς)).1 (θc + K * ς) < 0 := hgneg _ le_rfl
  obtain ⟨xs, hxs, hxs0⟩ : ∃ xs ∈ Icc (θc - K * ς) (θc + K * ς),
      G.gain ς c (RegimeGame.cutoff xs).1 xs = 0 := by
    have := intermediate_value_Icc' (show θc - K * ς ≤ θc + K * ς by linarith) hcont.continuousOn
    exact this ⟨hΦb.le, hΦa.le⟩
  have hstrict : ∀ y1 y2, θc - K * ς ≤ y1 → y2 ≤ θc + K * ς → y1 < y2 →
      G.gain ς c (RegimeGame.cutoff y2).1 y2 < G.gain ς c (RegimeGame.cutoff y1).1 y1 := by
    intro y1 y2 hy1 hy2 hy
    have a1 : |y1 - θc| ≤ K * ς := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |y2 - θc| ≤ K * ς := abs_le.2 ⟨by linarith, by linarith⟩
    rw [hΦ, hΦ]
    have := mul_lt_mul_of_pos_left (hanti y1 y2 a1 a2 hy) (by linarith : (0 : ℝ) < 1 + c)
    linarith
  refine ⟨xs, fun y hy => ?_, fun y hy => ?_⟩
  · by_cases hyl : y ≤ θc - K * ς
    · exact hgpos y hyl
    · push Not at hyl
      have := hstrict y xs hyl.le hxs.2 hy
      rwa [hxs0] at this
  · by_cases hyr : θc + K * ς ≤ y
    · exact hgneg y hyr
    · push Not at hyr
      have := hstrict xs y hxs.1 hyr.le hy
      rwa [hxs0] at this

end

end ReputationExit.SN


open MeasureTheory Set Filter Topology ReputationExit in
theorem solution (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    (q' : ℝ → ℝ) (hqd : ∀ w, HasDerivAt G.q (q' w) w) {A : ℝ}
    (hqA : ∀ w, G.q w * (1 + w ^ 2) ^ 2 ≤ A) (hq'A : ∀ w, |q' w| * (1 + w ^ 2) ^ 2 ≤ A)
    {c : ℝ} (hc : 0 < c) {d : ℝ} (hpd : HasDerivAt G.p d (1 / (1 + c))) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς → ∃ xs : ℝ,
      (∀ y < xs, 0 < G.gain ς c (RegimeGame.cutoff y).1 y) ∧
      (∀ y, xs < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0) :=
  ReputationExit.SN.single_crossing_main G hqc hpc hqpos hppos hqb hpb hqi hq1 hpi q' hqd hqA hq'A hc hpd
