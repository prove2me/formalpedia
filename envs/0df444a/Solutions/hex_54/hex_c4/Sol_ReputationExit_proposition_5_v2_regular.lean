-- Prove2me | solution 1 for ReputationExit.proposition_5_v2_regular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:01:25.834885+00:00
-- url     : https://prove2.me/submissions/c32401bb-cae7-478a-a4fe-75f00195f5e3

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Theorems.hex_88.hex_01.Thm_ReputationExit_crossing_localization
import Theorems.hex_7f.hex_d8.Thm_ReputationExit_threshold_small_noise
import Theorems.hex_bb.hex_16.Thm_ReputationExit_cutoff_threshold
import Theorems.hex_87.hex_57.Thm_ReputationExit_gain_cost_difference
import Theorems.hex_26.hex_3c.Thm_ReputationExit_cutoff_gain_continuous
import Theorems.hex_fe.hex_eb.Thm_ReputationExit_idsds_unique_of_crossing
import Theorems.hex_e0.hex_91.Thm_ReputationExit_signal_dominance_small_noise

set_option autoImplicit false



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



namespace ReputationExit.T5

open MeasureTheory Set Filter Topology P5

noncomputable section

/-- Local strict monotonicity of the posterior probability of regime change along cutoff play,
on a window around any critical state `θc ∈ (0,1)` at which `log p` is strictly differentiable. -/
theorem window_main (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    {θc b Lp : ℝ} (hθc0 : 0 < θc) (hθc1 : θc < 1)
    (hpL : ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hstr : HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θc) :
    ∃ δ > 0, ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς →
      ∀ y1 y2, θc - δ ≤ y1 → y2 ≤ θc + δ → y1 < y2 →
        G.condCdfTheta ς y2 (ThrE G hqpos hqi hq1 ς y2) <
          G.condCdfTheta ς y1 (ThrE G hqpos hqi hq1 ς y1) := by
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
  refine ⟨δ, hδ0, min (min 1 ς2) (min ς3 (min ς4 1)),
    lt_min (lt_min one_pos hς2) (lt_min hς3 (lt_min hς4 one_pos)), fun ς hς hA3 => ?_⟩
  have hςpos : 0 < ς := hς.1
  have hςlt : ς < min (min 1 ς2) (min ς3 (min ς4 1)) := hς.2
  have h2 : ς ∈ Ioo 0 ς2 := ⟨hςpos, by
    exact lt_of_lt_of_le hςlt ((min_le_left _ _).trans (min_le_right _ _))⟩
  have h3 : ς ∈ Ioo 0 ς3 := ⟨hςpos, by
    exact lt_of_lt_of_le hςlt ((min_le_right _ _).trans (min_le_left _ _))⟩
  have h4 : ς ∈ Ioo 0 ς4 := ⟨hςpos, by
    exact lt_of_lt_of_le hςlt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hς1' : ς ≤ 1 := (lt_of_lt_of_le hςlt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le
  obtain ⟨hTm, hTs⟩ := ThrE_spec G hqpos hqi hq1 hςpos
  set KT := (∫ u in Ici (s / ς), G.q u) + (∫ u in Iio (-s / ς), G.q u) with hKT
  have hKT : KT < Tmax := H4 ς h4
  have hTa : θc - 2 * δ < T ς (θc - δ) := H2 ς h2
  have hTb : T ς (θc + δ) < θc + 2 * δ := H3 ς h3
  intro y1 y2 hy1 hy2 hy
  exact window_anti G hqc hqpos hppos hqi hq1 hpi hqS hpS hpS0 hςpos hς1' (T ς) hTm hTs hTa hTb
    huL huU hδβ hu0min hqK0 hqKS hεdef hε1 hball hr0' hδ0 hrr0 hrK hδr hL0 hpLip hloc hK1def
    hKT y1 y2 hy1 hy2 hy

/-- Strict monotonicity along cutoff play on a whole compact band `[a, a'] ⊂ (0,1)`, uniformly in
small noise: finitely many windows cover the band (compactness) and overlap (Lebesgue number). -/
theorem band_anti (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p) {Lp : ℝ}
    (hpL : ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ)
    {a a' : ℝ} (ha0 : 0 < a) (ha1 : a' < 1) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς →
      ∀ y1 y2, a ≤ y1 → y2 ≤ a' → y1 < y2 →
        G.condCdfTheta ς y2 (ThrE G hqpos hqi hq1 ς y2) <
          G.condCdfTheta ς y1 (ThrE G hqpos hqi hq1 ς y1) := by
  set R : ℝ → ℝ → ℝ := fun ς y => G.condCdfTheta ς y (ThrE G hqpos hqi hq1 ς y) with hR
  have hW : ∀ θ : Icc a a', ∃ δ > 0, ∃ ς0 > 0, ∀ ς ∈ Ioo (0 : ℝ) ς0, G.Assumption3 ς →
      ∀ y1 y2, (θ : ℝ) - δ ≤ y1 → y2 ≤ θ + δ → y1 < y2 → R ς y2 < R ς y1 := by
    intro θ
    have h0 : 0 < (θ : ℝ) := lt_of_lt_of_le ha0 θ.2.1
    have h1 : (θ : ℝ) < 1 := lt_of_le_of_lt θ.2.2 ha1
    obtain ⟨b, hb⟩ := hdiff θ ⟨h0, h1⟩
    exact window_main G hqc hpc hqpos hppos hqb hpb hqi hq1 hpi h0 h1 hpL hb
  choose δf hδf ςf hςf hWf using hW
  set U : Icc a a' → Set ℝ := fun θ => Ioo ((θ : ℝ) - δf θ) (θ + δf θ) with hU
  have hcover : Icc a a' ⊆ ⋃ θ : Icc a a', U θ := by
    intro x hx
    refine mem_iUnion.2 ⟨⟨x, hx⟩, ?_⟩
    have := hδf ⟨x, hx⟩
    simp only [hU, mem_Ioo]
    constructor <;> linarith
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover U (fun θ => isOpen_Ioo) hcover
  have hmin : ∀ s : Finset (Icc a a'), ∃ ς0 > 0, ∀ θ ∈ s, ς0 ≤ ςf θ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun θ h => by simp at h⟩
    | insert θ s _ ih =>
      obtain ⟨e, he, hle⟩ := ih
      refine ⟨min e (ςf θ), lt_min he (hςf θ), fun θ' h' => ?_⟩
      rcases Finset.mem_insert.1 h' with h' | h'
      · rw [h']; exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle θ' h')
  obtain ⟨ς0, hς0, hς0le⟩ := hmin t
  have hcover' : Icc a a' ⊆ ⋃ i : t, U i.1 := by
    intro x hx
    have := ht hx
    rw [mem_iUnion₂] at this
    obtain ⟨i, hi, hxi⟩ := this
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨lam, hlam, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun i : t => (isOpen_Ioo : IsOpen (U i.1))) hcover'
  refine ⟨ς0, hς0, fun ς hς hA3 => ?_⟩
  have hloc : ∀ y1 y2, a ≤ y1 → y2 ≤ a' → y1 < y2 → y2 - y1 < lam → R ς y2 < R ς y1 := by
    intro y1 y2 hy1 hy2 hy hlt
    obtain ⟨i, hi⟩ := hleb y1 ⟨hy1, by linarith⟩
    have m1 : y1 ∈ U i.1 := hi (Metric.mem_ball_self hlam)
    have m2 : y2 ∈ U i.1 := hi (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; exact hlt)
    exact hWf i.1 ς ⟨hς.1, lt_of_lt_of_le hς.2 (hς0le i.1 i.2)⟩ hA3 y1 y2 m1.1.le m2.2.le hy
  have hind : ∀ n : ℕ, ∀ y1 y2, a ≤ y1 → y2 ≤ a' → y1 < y2 → y2 - y1 ≤ n * (lam / 2) →
      R ς y2 < R ς y1 := by
    intro n
    induction n with
    | zero => intro y1 y2 _ _ hy h; simp at h; linarith
    | succ n ih =>
      intro y1 y2 hy1 hy2 hy h
      by_cases hs : y2 - y1 ≤ lam / 2
      · exact hloc y1 y2 hy1 hy2 hy (by linarith)
      · push Not at hs
        have h1 := ih y1 (y2 - lam / 2) hy1 (by linarith) (by linarith) (by push_cast at h; linarith)
        have h2 := hloc (y2 - lam / 2) y2 (by linarith) hy2 (by linarith) (by linarith)
        exact h2.trans h1
  intro y1 y2 hy1 hy2 hy
  obtain ⟨n, hn⟩ := exists_nat_ge ((y2 - y1) / (lam / 2))
  refine hind n y1 y2 hy1 hy2 hy ?_
  rwa [div_le_iff₀ (by positivity)] at hn

/-- **Proposition 5 for a regular prior.** -/
theorem prop5_main (G : RegimeGame)
    (hLip : ∃ Lp : ℝ, ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c ∈ Set.Icc clo chi, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Icc clo chi) ∧
        ∀ c ∈ Set.Icc clo chi, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c := by
  by_cases hex : ∃ ς', G.Assumption3 ς'
  swap
  · exact ⟨1, one_pos, fun ς _ hA3 => absurd ⟨ς, hA3⟩ hex⟩
  obtain ⟨ς', hA'⟩ := hex
  obtain ⟨hqc, hpc, hqpos, hppos, hqb, hpb, hqi, hq1, hpi, -⟩ := hA'
  obtain ⟨Lp, hpL⟩ := hLip
  set θlo : ℝ := 1 / (1 + chi) with hθlo
  set θhi : ℝ := 1 / (1 + clo) with hθhi
  have hlo0 : 0 < θlo := by rw [hθlo]; exact div_pos one_pos (by linarith)
  have hhi1 : θhi < 1 := by rw [hθhi, div_lt_one (by linarith)]; linarith
  have hlohi : θlo ≤ θhi := one_div_le_one_div_of_le (by linarith) (by linarith)
  set η : ℝ := min θlo (1 - θhi) / 2 with hη
  have hm0 : 0 < min θlo (1 - θhi) := lt_min hlo0 (by linarith)
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : η < θlo := by
    have : min θlo (1 - θhi) ≤ θlo := min_le_left _ _
    rw [hη]; linarith
  have hη2 : η < 1 - θhi := by
    have : min θlo (1 - θhi) ≤ 1 - θhi := min_le_right _ _
    rw [hη]; linarith
  obtain ⟨ςa, hςa, HA⟩ := band_anti G hqc hpc hqpos hppos hqb hpb hqi hq1 hpi hpL hdiff
    (a := θlo - η) (a' := θhi + η) (by linarith) (by linarith)
  obtain ⟨ςb, hςb, HB⟩ := ReputationExit.crossing_localization G hqc hpc hqpos hppos hqb hpb hqi
    hq1 hpi (c := chi) (by linarith) hη0
  obtain ⟨ςc, hςc, HC⟩ := ReputationExit.crossing_localization G hqc hpc hqpos hppos hqb hpb hqi
    hq1 hpi (c := clo) hclo hη0
  obtain ⟨ςd, hςd, HD⟩ := ReputationExit.signal_dominance_small_noise G hqc hpc hqpos hppos hqb
    hpb hqi hq1 hpi hclo hchi
  refine ⟨min (min ςa ςb) (min ςc ςd), lt_min (lt_min hςa hςb) (lt_min hςc hςd),
    fun ς hς hA3 => ?_⟩
  have hςpos : 0 < ς := hς.1
  have hςa' : ς ∈ Ioo 0 ςa := ⟨hςpos, lt_of_lt_of_le hς.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hςb' : ς ∈ Ioo 0 ςb := ⟨hςpos, lt_of_lt_of_le hς.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hςc' : ς ∈ Ioo 0 ςc := ⟨hςpos, lt_of_lt_of_le hς.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hςd' : ς ∈ Ioo 0 ςd := ⟨hςpos, lt_of_lt_of_le hς.2 ((min_le_right _ _).trans (min_le_right _ _))⟩
  set T := ThrE G hqpos hqi hq1 ς with hT
  obtain ⟨hTm, hTs⟩ := ThrE_spec G hqpos hqi hq1 hςpos
  set R : ℝ → ℝ := fun y => G.condCdfTheta ς y (T y) with hR
  have hΦ : ∀ c y, G.gain ς c (RegimeGame.cutoff y).1 y = (1 + c) * R y - c := fun c y =>
    (ReputationExit.gain_cost_difference G hςpos hA3 y y T hTs).1 c
  have hRcont : Continuous R := by
    have h0 := (ReputationExit.cutoff_gain_continuous G hςpos hA3 T hTs).2.2.2 0
    have e : (fun x => G.gain ς 0 (RegimeGame.cutoff x).1 x) = R := by
      funext x; rw [hΦ]; ring
    rwa [e] at h0
  have hsign : ∀ c > 0, ∀ y, G.gain ς c (RegimeGame.cutoff y).1 y =
      (1 + c) * (R y - c / (1 + c)) := by
    intro c hc y
    rw [hΦ]; field_simp
  obtain ⟨HBp, -⟩ := HB ς hςb' hA3
  obtain ⟨-, HCn⟩ := HC ς hςc' hA3
  have HB' : ∀ y, y ≤ θlo - η → chi / (1 + chi) < R y := by
    intro y hy
    have := HBp y hy
    rw [hsign chi (by linarith)] at this
    have h1 : 0 < 1 + chi := by linarith
    have : 0 < R y - chi / (1 + chi) := by
      by_contra hcon; push Not at hcon
      have := mul_nonpos_of_nonneg_of_nonpos h1.le hcon; linarith
    linarith
  have HC' : ∀ y, θhi + η ≤ y → R y < clo / (1 + clo) := by
    intro y hy
    have := HCn y hy
    rw [hsign clo hclo] at this
    have h1 : 0 < 1 + clo := by linarith
    have : R y - clo / (1 + clo) < 0 := by
      by_contra hcon; push Not at hcon
      have := mul_nonneg h1.le hcon; linarith
    linarith
  have hanti : ∀ y1 y2, θlo - η ≤ y1 → y2 ≤ θhi + η → y1 < y2 → R y2 < R y1 :=
    HA ς hςa' hA3
  have hrat : ∀ c1 c2 : ℝ, 0 < c1 → c1 ≤ c2 → c1 / (1 + c1) ≤ c2 / (1 + c2) := by
    intro c1 c2 h1 h2
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hrat' : ∀ c1 c2 : ℝ, 0 < c1 → c1 < c2 → c1 / (1 + c1) < c2 / (1 + c2) := by
    intro c1 c2 h1 h2
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have H : ∀ c ∈ Icc clo chi, ∃ xs, R xs = c / (1 + c) ∧ (∀ y < xs, c / (1 + c) < R y) ∧
      (∀ y, xs < y → R y < c / (1 + c)) := by
    intro c hc
    have hc0 : 0 < c := lt_of_lt_of_le hclo hc.1
    have r1 := hrat clo c hclo hc.1
    have r2 := hrat c chi hc0 hc.2
    have hab : θlo - η ≤ θhi + η := by linarith
    have hfa : c / (1 + c) < R (θlo - η) := lt_of_le_of_lt r2 (HB' _ le_rfl)
    have hfb : R (θhi + η) < c / (1 + c) := lt_of_lt_of_le (HC' _ le_rfl) r1
    obtain ⟨xs, hxs, hxs0⟩ := intermediate_value_Icc' hab hRcont.continuousOn
      (show c / (1 + c) ∈ Icc (R (θhi + η)) (R (θlo - η)) from ⟨hfb.le, hfa.le⟩)
    refine ⟨xs, hxs0, fun y hy => ?_, fun y hy => ?_⟩
    · by_cases hyl : y ≤ θlo - η
      · exact lt_of_le_of_lt r2 (HB' y hyl)
      · push Not at hyl
        have := hanti y xs hyl.le hxs.2 hy
        rwa [hxs0] at this
    · by_cases hyr : θhi + η ≤ y
      · exact lt_of_lt_of_le (HC' y hyr) r1
      · push Not at hyr
        have := hanti xs y hxs.1 hyr.le hy
        rwa [hxs0] at this
  choose! xstar hx using H
  refine ⟨xstar, fun c => T (xstar c), fun c hc => ?_, ?_, fun c _ θ => hTs (xstar c) θ⟩
  · have hc0 : 0 < c := lt_of_lt_of_le hclo hc.1
    obtain ⟨hdL, hdU⟩ := HD ς hςd' hA3 c hc
    obtain ⟨-, hpos, hneg⟩ := hx c hc
    have hpos' : ∀ y < xstar c, 0 < G.gain ς c (RegimeGame.cutoff y).1 y := by
      intro y hy
      rw [hsign c hc0]
      have := hpos y hy
      exact mul_pos (by linarith) (by linarith)
    have hneg' : ∀ y, xstar c < y → G.gain ς c (RegimeGame.cutoff y).1 y < 0 := by
      intro y hy
      rw [hsign c hc0]
      have := hneg y hy
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    obtain ⟨-, h2, h3⟩ := ReputationExit.idsds_unique_of_crossing G hςpos hA3 hc0 (xstar c) (-1) 2
      hdL hdU hpos' hneg'
    exact ⟨h2, h3⟩
  · intro c1 hc1 c2 hc2 h12
    apply hTm
    have hc10 : 0 < c1 := lt_of_lt_of_le hclo hc1.1
    have hr := hrat' c1 c2 hc10 h12
    obtain ⟨e1, -, -⟩ := hx c1 hc1
    obtain ⟨e2, hp2, -⟩ := hx c2 hc2
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · have := hp2 (xstar c1) hlt
      rw [e1] at this; linarith
    · rw [heq] at e1; rw [e1] at e2; linarith

end

end ReputationExit.T5


open MeasureTheory Set ReputationExit in
theorem solution (G : RegimeGame)
    (hLip : ∃ Lp : ℝ, ∀ s t, |G.p s - G.p t| ≤ Lp * |s - t|)
    (hdiff : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ b, HasStrictDerivAt (fun θ => Real.log (G.p θ)) b θ)
    (clo chi : ℝ) (hclo : 0 < clo) (hchi : clo ≤ chi) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c ∈ Set.Icc clo chi, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Icc clo chi) ∧
        ∀ c ∈ Set.Icc clo chi, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c :=
  ReputationExit.T5.prop5_main G hLip hdiff clo chi hclo hchi
