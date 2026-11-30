-- Prove2me | solution 1 for AvramDividend.BailOut.classical_bridge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:31:41.754687+00:00
-- url     : https://prove2.me/submissions/60eda01a-051d-4b9a-b0ac-bacfdb787f10

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_1f.hex_a2.Thm_AvramDividend_Classical_levy_laplace_exponent_continuousOn_nonnegative
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.BridgeAux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

lemma X_meas (Lv : SpectrallyNegativeLevy P 𝓕) (t : ℝ≥0) : Measurable (Lv.X t) :=
  (Lv.adapted t).mono (𝓕.le t) le_rfl

lemma exp_sub_one_sub_le (u : ℝ) (hu : u ≤ 0) : Real.exp u - 1 - u ≤ u ^ 2 / 2 := by
  have hd : ∀ x, HasDerivAt (fun u : ℝ => u ^ 2 / 2 - (Real.exp u - 1 - u))
      (x - (Real.exp x - 1)) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) x x := by
      exact ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp u - 1 - u) (Real.exp x - 1) x := by
      exact ((Real.hasDerivAt_exp x).sub_const (1:ℝ)).sub (hasDerivAt_id x)
    exact h1.sub h2
  have hanti : Antitone (fun u : ℝ => u ^ 2 / 2 - (Real.exp u - 1 - u)) := by
    apply antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt)
    intro x; rw [(hd x).deriv]; linarith [Real.add_one_le_exp x]
  have := hanti hu
  simp only at this
  norm_num at this
  linarith

lemma laplace_le (T : LevyTriplet) (θ : ℝ) (hθ : 0 ≤ θ) :
    T.laplaceExponent θ ≤
      |T.c| * θ + (T.σ ^ 2 / 2 + (∫ y, min 1 (y ^ 2) ∂T.ν) / 2) * θ ^ 2 := by
  unfold LevyTriplet.laplaceExponent
  have hg : Integrable (fun y : ℝ => min 1 (y ^ 2)) T.ν := by
    refine ⟨(Measurable.min measurable_const (measurable_id.pow_const 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact T.ν_levy
    · exact Eventually.of_forall (fun y => le_min zero_le_one (sq_nonneg y))
  have hae : ∀ᵐ y ∂T.ν, y < 0 := by
    rw [ae_iff]; convert T.ν_nonneg_support using 2; ext y; simp
  have hbound : (∫ y, (Real.exp (θ * y) - 1 - (if |y| < 1 then θ * y else 0)) ∂T.ν) ≤
      ∫ y, θ ^ 2 / 2 * min 1 (y ^ 2) ∂T.ν := by
    by_cases hint : Integrable (fun y => Real.exp (θ * y) - 1 - (if |y| < 1 then θ * y else 0)) T.ν
    · apply integral_mono_ae hint (hg.const_mul _)
      filter_upwards [hae] with y hy
      by_cases h1 : |y| < 1
      · rw [if_pos h1]
        have hy1 : y ^ 2 ≤ 1 := by nlinarith [abs_lt.1 h1]
        rw [min_eq_right hy1]
        have := exp_sub_one_sub_le (θ * y) (by nlinarith)
        nlinarith
      · rw [if_neg h1]
        have hy1 : 1 ≤ y ^ 2 := by
          push Not at h1; nlinarith [abs_nonneg y, sq_abs y]
        rw [min_eq_left hy1]
        have : Real.exp (θ * y) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        nlinarith
    · rw [integral_undef hint]
      exact integral_nonneg (fun y => mul_nonneg (by positivity) (le_min zero_le_one (sq_nonneg y)))
  rw [integral_const_mul] at hbound
  have hc : T.c * θ ≤ |T.c| * θ := mul_le_mul_of_nonneg_right (le_abs_self _) hθ
  nlinarith

lemma chernoff [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕) (h : ℝ≥0) (θ ε : ℝ)
    (hθ : 0 ≤ θ) :
    P {ω | ε < Lv.X h ω} ≤
      ENNReal.ofReal (Real.exp (h * Lv.triplet.laplaceExponent θ - θ * ε)) := by
  have hint : Integrable (fun ω => Real.exp (θ * Lv.X h ω)) P := by
    by_contra hni
    have := integral_undef hni
    rw [Lv.laplace h θ hθ] at this
    exact (Real.exp_pos _).ne' this
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun ω => (Real.exp_pos (θ * Lv.X h ω)).le)) hint (Real.exp (θ * ε))
  rw [Lv.laplace h θ hθ] at hmarkov
  calc P {ω | ε < Lv.X h ω} ≤ P {ω | Real.exp (θ * ε) ≤ Real.exp (θ * Lv.X h ω)} := by
        apply measure_mono; intro ω hω; simp only [mem_setOf_eq] at *
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω.le hθ)
    _ ≤ ENNReal.ofReal (Real.exp (h * Lv.triplet.laplaceExponent θ - θ * ε)) := by
        rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le, Real.exp_sub,
          le_div_iff₀ (Real.exp_pos _), mul_comm]
        exact hmarkov

lemma incr_prob (Lv : SpectrallyNegativeLevy P 𝓕) (s t : ℝ≥0) (hst : s ≤ t) (ε : ℝ) :
    P {ω | ε < Lv.X t ω - Lv.X s ω} = P {ω | ε < Lv.X (t - s) ω} := by
  have h := Lv.stationary_increments s t hst
  have m1 : Measurable (fun ω => Lv.X t ω - Lv.X s ω) := (X_meas Lv t).sub (X_meas Lv s)
  have e1 := Measure.map_apply (μ := P) m1 (measurableSet_Ioi (a := ε))
  have e2 := Measure.map_apply (μ := P) (X_meas Lv (t - s)) (measurableSet_Ioi (a := ε))
  rw [h] at e1
  rw [e1] at e2
  show P ((fun ω => Lv.X t ω - Lv.X s ω) ⁻¹' Ioi ε) = P (Lv.X (t - s) ⁻¹' Ioi ε)
  exact e2

/-- The grid event: some increment over a grid cell of mesh `T/n` exceeds `ε`. -/
def gridEvent (Lv : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0) (ε : ℝ) (n : ℕ) : Set Ω :=
  ⋃ k ∈ Finset.range n,
    {ω | ε < Lv.X (((k + 1 : ℕ) : ℝ≥0) * T / n) ω - Lv.X ((k : ℝ≥0) * T / n) ω}

lemma gridEvent_meas (Lv : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0) (ε : ℝ) (n : ℕ) :
    MeasurableSet (gridEvent Lv T ε n) := by
  unfold gridEvent
  refine Finset.measurableSet_biUnion _ (fun k _ => ?_)
  exact measurableSet_lt measurable_const ((X_meas Lv _).sub (X_meas Lv _))

lemma grid_sub (T : ℝ≥0) (n k : ℕ) :
    ((k + 1 : ℕ) : ℝ≥0) * T / n - (k : ℝ≥0) * T / n = T / n := by
  apply tsub_eq_of_eq_add
  push_cast; ring

lemma gridEvent_le [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0) (ε : ℝ)
    (n : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) :
    P (gridEvent Lv T ε n) ≤
      n * ENNReal.ofReal (Real.exp ((T / n : ℝ≥0) * Lv.triplet.laplaceExponent θ - θ * ε)) := by
  unfold gridEvent
  refine (measure_biUnion_finset_le _ _).trans ?_
  have : ∀ k ∈ Finset.range n,
      P {ω | ε < Lv.X (((k + 1 : ℕ) : ℝ≥0) * T / n) ω - Lv.X ((k : ℝ≥0) * T / n) ω} ≤
      ENNReal.ofReal (Real.exp ((T / n : ℝ≥0) * Lv.triplet.laplaceExponent θ - θ * ε)) := by
    intro k _
    rw [incr_prob Lv _ _ (by gcongr; exact_mod_cast Nat.le_succ k), grid_sub]
    exact chernoff Lv _ θ ε hθ
  refine (Finset.sum_le_sum this).trans ?_
  simp

lemma tendsto_n_exp (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(ε * Real.sqrt n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ε * Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h1
  have h3 := h2.const_mul (1 / ε ^ 2)
  rw [mul_zero] at h3
  refine h3.congr (fun n => ?_)
  simp only [Function.comp]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp

lemma gridEvent_tendsto [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => P (gridEvent Lv T ε n)) atTop (𝓝 0) := by
  set A := |Lv.triplet.c| with hAdef
  set B := Lv.triplet.σ ^ 2 / 2 + (∫ y, min 1 (y ^ 2) ∂Lv.triplet.ν) / 2 with hBdef
  have hB : 0 ≤ B := by
    have : 0 ≤ ∫ y, min 1 (y ^ 2) ∂Lv.triplet.ν :=
      integral_nonneg (fun y => le_min zero_le_one (sq_nonneg y))
    positivity
  set K := Real.exp ((T : ℝ) * (A + B))
  have hu : Tendsto (fun n : ℕ => ENNReal.ofReal (K * ((n : ℝ) * Real.exp (-(ε * Real.sqrt n)))))
      atTop (𝓝 0) := by
    have := (tendsto_n_exp ε hε).const_mul K
    rw [mul_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun _ => bot_le)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (gridEvent_le Lv T ε n (Real.sqrt n) (Real.sqrt_nonneg _)).trans ?_
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hψ := laplace_le Lv.triplet (Real.sqrt n) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by linarith), ← hAdef, ← hBdef] at hψ
  have hexp : Real.exp (((T / n : ℝ≥0) : ℝ) * Lv.triplet.laplaceExponent (Real.sqrt n) -
      Real.sqrt n * ε) ≤ K * Real.exp (-(ε * Real.sqrt n)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hTn : ((T / n : ℝ≥0) : ℝ) = (T : ℝ) / n := by push_cast; ring
    rw [hTn]
    have hT : (0 : ℝ) ≤ T := T.2
    have key : (T : ℝ) / n * Lv.triplet.laplaceExponent (Real.sqrt n) ≤ (T : ℝ) * (A + B) := by
      have h1 : (T : ℝ) / n * Lv.triplet.laplaceExponent (Real.sqrt n) ≤
          (T : ℝ) / n * (A * Real.sqrt n + B * n) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      refine h1.trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      have hA : 0 ≤ A := abs_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hsq hA, mul_nonneg hT hA]
    linarith
  calc (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp (((T / n : ℝ≥0) : ℝ) *
        Lv.triplet.laplaceExponent (Real.sqrt n) - Real.sqrt n * ε))
      = ENNReal.ofReal ((n : ℝ) * Real.exp (((T / n : ℝ≥0) : ℝ) *
        Lv.triplet.laplaceExponent (Real.sqrt n) - Real.sqrt n * ε)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc (n : ℝ) * _ ≤ (n : ℝ) * (K * Real.exp (-(ε * Real.sqrt n))) :=
              mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)
          _ = _ := by ring

/-- Pathwise: a jump of size `> ε` at time `s ∈ (0, T]` is seen by the grids eventually. -/
lemma jump_eventually_mem (Lv : SpectrallyNegativeLevy P 𝓕) (ω : Ω) (T : ℝ≥0) (ε : ℝ) (s : ℝ≥0)
    (hs0 : 0 < s) (hsT : s ≤ T) (l : ℝ)
    (hl : Tendsto (fun r => Lv.X r ω) (𝓝[<] s) (𝓝 l)) (hjump : l + ε < Lv.X s ω) :
    ∀ᶠ n : ℕ in atTop, ω ∈ gridEvent Lv T ε n := by
  have hT : (0 : ℝ) < T := lt_of_lt_of_le (by exact_mod_cast hs0) (by exact_mod_cast hsT)
  have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
  let c : ℕ → ℝ := fun n => (s : ℝ) * n / T
  let k : ℕ → ℕ := fun n => ⌈c n⌉₊ - 1
  let tp : ℕ → ℝ≥0 := fun n => ((k n + 1 : ℕ) : ℝ≥0) * T / n
  let tm : ℕ → ℝ≥0 := fun n => ((k n : ℕ) : ℝ≥0) * T / n
  have facts : ∀ n : ℕ, 1 ≤ n →
      k n < n ∧ (s : ℝ) ≤ tp n ∧ (tp n : ℝ) ≤ s + T / n ∧ (tm n : ℝ) < s ∧
        s - T / n ≤ (tm n : ℝ) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : 0 < c n := by positivity
    have hceil : 0 < ⌈c n⌉₊ := Nat.ceil_pos.2 hc
    have hk1 : k n + 1 = ⌈c n⌉₊ := by simp only [k]; omega
    have hle : c n ≤ ⌈c n⌉₊ := Nat.le_ceil _
    have hlt : (⌈c n⌉₊ : ℝ) < c n + 1 := Nat.ceil_lt_add_one hc.le
    have hcn : c n ≤ n := by
      simp only [c]; rw [div_le_iff₀ hT]; nlinarith [show (s : ℝ) ≤ T by exact_mod_cast hsT]
    have hceil_le : ⌈c n⌉₊ ≤ n := Nat.ceil_le.2 hcn
    have hkR : ((k n : ℕ) : ℝ) + 1 = (⌈c n⌉₊ : ℝ) := by exact_mod_cast hk1
    have htp : (tp n : ℝ) = (⌈c n⌉₊ : ℝ) * T / n := by
      simp only [tp]; push_cast; rw [← hkR]
    have htm : (tm n : ℝ) = ((⌈c n⌉₊ : ℝ) - 1) * T / n := by
      simp only [tm]; push_cast; rw [← hkR]; ring
    have hsc : (s : ℝ) = c n * T / n := by simp only [c]; field_simp
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [htp, hsc]; gcongr
    · rw [htp, hsc, ← add_div, ← add_one_mul]; gcongr
    · rw [htm, hsc]; gcongr; linarith
    · rw [htm, hsc, ← sub_div, ← sub_one_mul]; gcongr
  have hTn : Tendsto (fun n : ℕ => (T : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have htp_t : Tendsto tp atTop (𝓝[Ici s] s) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · rw [← NNReal.tendsto_coe]
      have hup : Tendsto (fun n : ℕ => (s : ℝ) + T / n) atTop (𝓝 s) := by
        simpa using hTn.const_add (s : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn; exact (facts n hn).2.1
      · filter_upwards [eventually_ge_atTop 1] with n hn; exact (facts n hn).2.2.1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (show (s : ℝ) ≤ tp n from (facts n hn).2.1)
  have htm_t : Tendsto tm atTop (𝓝[<] s) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · rw [← NNReal.tendsto_coe]
      have hlo : Tendsto (fun n : ℕ => (s : ℝ) - T / n) atTop (𝓝 s) := by
        simpa using hTn.const_sub (s : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn; exact (facts n hn).2.2.2.2
      · filter_upwards [eventually_ge_atTop 1] with n hn; exact (facts n hn).2.2.2.1.le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact (show (tm n : ℝ) < s from (facts n hn).2.2.2.1)
  have h1 : Tendsto (fun n => Lv.X (tp n) ω) atTop (𝓝 (Lv.X s ω)) :=
    (Lv.right_continuous ω s).tendsto.comp htp_t
  have h2 : Tendsto (fun n => Lv.X (tm n) ω) atTop (𝓝 l) := hl.comp htm_t
  have h3 := h1.sub h2
  have hev := h3.eventually (lt_mem_nhds (show ε < Lv.X s ω - l by linarith))
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  unfold gridEvent
  simp only [mem_iUnion, Finset.mem_range, mem_setOf_eq]
  exact ⟨k n, (facts n hn1).1, hn⟩

/-- The null set of paths with a positive jump of size `> ε` in `(0, T]`. -/
def badSet (Lv : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0) (ε : ℝ) : Set Ω :=
  ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), gridEvent Lv T ε n

lemma badSet_meas (Lv : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0) (ε : ℝ) :
    MeasurableSet (badSet Lv T ε) :=
  MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => gridEvent_meas Lv T ε n

lemma badSet_null [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕) (T : ℝ≥0) (ε : ℝ)
    (hε : 0 < ε) : P (badSet Lv T ε) = 0 := by
  unfold badSet
  refine measure_iUnion_null (fun N => ?_)
  refine le_antisymm ?_ bot_le
  refine ge_of_tendsto (gridEvent_tendsto Lv T ε hε) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact measure_mono (iInter₂_subset n hn)

/-- The global null set outside of which the paths have no positive jumps. -/
def jumpSet (Lv : SpectrallyNegativeLevy P 𝓕) : Set Ω :=
  ⋃ m : ℕ, badSet Lv ((m + 1 : ℕ) : ℝ≥0) (1 / ((m : ℝ) + 1))

lemma jumpSet_meas (Lv : SpectrallyNegativeLevy P 𝓕) : MeasurableSet (jumpSet Lv) :=
  MeasurableSet.iUnion fun _ => badSet_meas Lv _ _

lemma jumpSet_null [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕) :
    P (jumpSet Lv) = 0 :=
  measure_iUnion_null fun m => badSet_null Lv _ _ (by positivity)

lemma noPosJump_of_not_mem (Lv : SpectrallyNegativeLevy P 𝓕) (ω : Ω) (hω : ω ∉ jumpSet Lv)
    (t : ℝ≥0) (l : ℝ) (ht : 0 < t) (hl : Tendsto (fun s => Lv.X s ω) (𝓝[<] t) (𝓝 l)) :
    Lv.X t ω ≤ l := by
  by_contra hcon
  push Not at hcon
  have hgap : 0 < Lv.X t ω - l := by linarith
  obtain ⟨m1, hm1⟩ := exists_nat_gt (t : ℝ)
  obtain ⟨m2, hm2⟩ := exists_nat_gt (1 / (Lv.X t ω - l))
  set m := max m1 m2
  have hmT : t ≤ ((m + 1 : ℕ) : ℝ≥0) := by
    rw [← NNReal.coe_le_coe]; push_cast
    have : (m1 : ℝ) ≤ m := by exact_mod_cast le_max_left m1 m2
    linarith
  have hmε : l + 1 / ((m : ℝ) + 1) < Lv.X t ω := by
    have h2 : (m2 : ℝ) ≤ m := by exact_mod_cast le_max_right m1 m2
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have : 1 / ((m : ℝ) + 1) < Lv.X t ω - l := by
      rw [div_lt_iff₀ hpos]
      rw [div_lt_iff₀ hgap] at hm2
      nlinarith
    linarith
  apply hω
  unfold jumpSet badSet
  have hev := jump_eventually_mem Lv ω _ _ t ht hmT l hl hmε
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => hN n hn⟩⟩

lemma laplace_eq (T : LevyTriplet) (θ : ℝ) :
    AvramDividend.Classical.laplaceExponent T.c T.σ T.ν θ = T.laplaceExponent θ := by
  unfold AvramDividend.Classical.laplaceExponent LevyTriplet.laplaceExponent
  have hres : T.ν.restrict (Iio 0) = T.ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]; convert T.ν_nonneg_support using 2; ext y; simp
  rw [hres]
  congr 1
  refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
  by_cases h : |y| < 1
  · have hy : y ∈ Ioo (-1:ℝ) 1 := abs_lt.1 h
    simp [h, Set.indicator_of_mem hy]
  · have hy : y ∉ Ioo (-1:ℝ) 1 := fun hy => h (abs_lt.2 hy)
    simp [h, Set.indicator_of_notMem hy]

end AvramDividend.BailOut.BridgeAux



open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.BridgeAux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

lemma indic_of_not_mem (N : Set Ω) (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) (hω : ω ∉ N) :
    (fun s => Nᶜ.indicator (Y s) ω) = fun s => Y s ω := by
  funext s; exact Set.indicator_of_mem (show ω ∈ Nᶜ from hω) _

lemma indic_of_mem (N : Set Ω) (Y : ℝ≥0 → Ω → ℝ) (ω : Ω) (hω : ω ∈ N) :
    (fun s => Nᶜ.indicator (Y s) ω) = fun _ => 0 := by
  funext s; exact Set.indicator_of_notMem (show ω ∉ Nᶜ from fun h => h hω) _

theorem exists_classical_version [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕) :
    ∃ L : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕,
      L.c = Lv.triplet.c ∧ L.σ = Lv.triplet.σ ∧ L.ν = Lv.triplet.ν ∧
      ∃ N : Set Ω, MeasurableSet N ∧ P N = 0 ∧ ∀ ω, ω ∉ N → ∀ t, L.X t ω = Lv.X t ω := by
  set N := jumpSet Lv with hNdef
  have hNm : MeasurableSet N := jumpSet_meas Lv
  have hN0 : P N = 0 := jumpSet_null Lv
  have hNF : MeasurableSet[𝓕 0] N := Lv.filtration_complete N hN0
  have hae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  let Y : ℝ≥0 → Ω → ℝ := fun t => Nᶜ.indicator (Lv.X t)
  have hY : ∀ ω, ω ∉ N → ∀ t, Y t ω = Lv.X t ω := fun ω hω t =>
    Set.indicator_of_mem (show ω ∈ Nᶜ from hω) _
  have hYmeas : ∀ t, Measurable (Y t) := fun t => (X_meas Lv t).indicator hNm.compl
  have hYae : ∀ t, Y t =ᵐ[P] Lv.X t := fun t => by
    filter_upwards [hae] with ω hω using hY ω hω t
  refine ⟨{
    X := Y
    c := Lv.triplet.c
    σ := Lv.triplet.σ
    ν := Lv.triplet.ν
    isProbability := inferInstance
    σ_nonneg := Lv.triplet.σ_nonneg
    ν_Ici := Lv.triplet.ν_nonneg_support
    ν_integrable := Lv.triplet.ν_levy
    X_zero := fun ω => by simp [Y, Lv.X_zero]
    rightCont := fun ω t => by
      by_cases hω : ω ∈ N
      · show ContinuousWithinAt (fun s => Nᶜ.indicator (Lv.X s) ω) (Ici t) t
        rw [indic_of_mem N Lv.X ω hω]; exact continuousWithinAt_const
      · show ContinuousWithinAt (fun s => Nᶜ.indicator (Lv.X s) ω) (Ici t) t
        rw [indic_of_not_mem N Lv.X ω hω]; exact Lv.right_continuous ω t
    leftLim := fun ω t ht => by
      by_cases hω : ω ∈ N
      · show ∃ l, Tendsto (fun s => Nᶜ.indicator (Lv.X s) ω) (𝓝[<] t) (𝓝 l)
        rw [indic_of_mem N Lv.X ω hω]; exact ⟨0, tendsto_const_nhds⟩
      · show ∃ l, Tendsto (fun s => Nᶜ.indicator (Lv.X s) ω) (𝓝[<] t) (𝓝 l)
        rw [indic_of_not_mem N Lv.X ω hω]; exact Lv.left_limits ω t ht
    noPosJumps := fun ω t l ht hl => by
      by_cases hω : ω ∈ N
      · change Tendsto (fun s => Nᶜ.indicator (Lv.X s) ω) (𝓝[<] t) (𝓝 l) at hl
        rw [indic_of_mem N Lv.X ω hω] at hl
        have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
        have := tendsto_nhds_unique tendsto_const_nhds hl
        show Nᶜ.indicator (Lv.X t) ω ≤ l
        rw [Set.indicator_of_notMem (show ω ∉ Nᶜ from fun h => h hω), ← this]
      · change Tendsto (fun s => Nᶜ.indicator (Lv.X s) ω) (𝓝[<] t) (𝓝 l) at hl
        rw [indic_of_not_mem N Lv.X ω hω] at hl
        show Nᶜ.indicator (Lv.X t) ω ≤ l
        rw [Set.indicator_of_mem (show ω ∈ Nᶜ from hω)]
        exact noPosJump_of_not_mem Lv ω hω t l ht hl
    adapted := fun t => (Lv.adapted t).indicator (MeasurableSet.compl (𝓕.mono (bot_le : (0:ℝ≥0) ≤ t) N hNF))
    indepIncrements := fun s t hst => by
      have hf := Lv.indep_increments s t hst
      rw [Indep_iff] at hf ⊢
      intro t1 t2 ht1 ht2
      obtain ⟨B, hB, rfl⟩ := ht1
      have key := hf ((fun ω => Lv.X t ω - Lv.X s ω) ⁻¹' B) t2 ⟨B, hB, rfl⟩ ht2
      have e1 : P ((fun ω => Y t ω - Y s ω) ⁻¹' B ∩ t2) =
          P ((fun ω => Lv.X t ω - Lv.X s ω) ⁻¹' B ∩ t2) := by
        rw [← measure_diff_null (s := (fun ω => Y t ω - Y s ω) ⁻¹' B ∩ t2) hN0,
          ← measure_diff_null (s := (fun ω => Lv.X t ω - Lv.X s ω) ⁻¹' B ∩ t2) hN0]
        congr 1; ext ω
        simp only [mem_diff, mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by rwa [hY ω h3, hY ω h3] at h1, h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by rwa [hY ω h3, hY ω h3], h2⟩, h3⟩
      have e2 : P ((fun ω => Y t ω - Y s ω) ⁻¹' B) =
          P ((fun ω => Lv.X t ω - Lv.X s ω) ⁻¹' B) := by
        rw [← measure_diff_null (s := (fun ω => Y t ω - Y s ω) ⁻¹' B) hN0,
          ← measure_diff_null (s := (fun ω => Lv.X t ω - Lv.X s ω) ⁻¹' B) hN0]
        congr 1; ext ω
        simp only [mem_diff, mem_preimage]
        constructor
        · rintro ⟨h1, h3⟩; exact ⟨by rwa [hY ω h3, hY ω h3] at h1, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨by rwa [hY ω h3, hY ω h3], h3⟩
      rw [e1, e2, key]
    stationaryIncrements := fun s t hst => by
      refine ⟨((hYmeas t).sub (hYmeas s)).aemeasurable, (hYmeas (t - s)).aemeasurable, ?_⟩
      have h1 : (fun ω => Y t ω - Y s ω) =ᵐ[P] (fun ω => Lv.X t ω - Lv.X s ω) := by
        filter_upwards [hae] with ω hω; rw [hY ω hω, hY ω hω]
      rw [Measure.map_congr h1, Measure.map_congr (hYae (t - s))]
      exact Lv.stationary_increments s t hst
    laplace := fun t θ hθ => by
      have hint : ∫ ω, Real.exp (θ * Y t ω) ∂P = ∫ ω, Real.exp (θ * Lv.X t ω) ∂P := by
        apply integral_congr_ae
        filter_upwards [hae] with ω hω; rw [hY ω hω]
      rw [laplace_eq]
      refine ⟨?_, by rw [hint]; exact Lv.laplace t θ hθ⟩
      by_contra hni
      have := integral_undef hni
      rw [hint, Lv.laplace t θ hθ] at this
      exact (Real.exp_pos _).ne' this
  }, rfl, rfl, rfl, N, hNm, hN0, hY⟩

end AvramDividend.BailOut.BridgeAux



open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.BridgeAux

lemma phi_lt (ψ : ℝ → ℝ) (hconv : ConvexOn ℝ (Ici 0) ψ) (hcont : ContinuousOn ψ (Ici 0))
    (h0 : ψ 0 = 0) (q : ℝ) (hq : 0 ≤ q) (θ : ℝ) (hθ : 0 ≤ θ) (hqθ : q < ψ θ) :
    sSup {t : ℝ | 0 ≤ t ∧ ψ t = q} < θ := by
  set S := {t : ℝ | 0 ≤ t ∧ ψ t = q} with hS
  have hθpos : 0 < θ := by
    rcases hθ.lt_or_eq with h | h
    · exact h
    · rw [← h, h0] at hqθ; linarith
  have hlt : ∀ t ∈ S, t < θ := by
    rintro t ⟨ht0, htq⟩
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · have htpos : 0 < t := hθpos.trans hlt
      have hb0 : 0 ≤ θ / t := by positivity
      have hb1 : θ / t ≤ 1 := (div_le_one htpos).2 hlt.le
      have := hconv.2 (mem_Ici.2 le_rfl) (mem_Ici.2 ht0) (show 0 ≤ 1 - θ / t by linarith) hb0
        (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, h0, htq] at this
      rw [div_mul_cancel₀ θ htpos.ne'] at this
      nlinarith
    · rw [heq, htq] at hqθ; linarith
  by_cases hne : S.Nonempty
  · have hbdd : BddAbove S := ⟨θ, fun t ht => (hlt t ht).le⟩
    have hclosed : IsClosed S :=
      hcont.preimage_isClosed_of_isClosed isClosed_Ici (isClosed_singleton (x := q))
    exact hlt _ (hclosed.csSup_mem hne hbdd)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]; exact hθpos

end AvramDividend.BailOut.BridgeAux

namespace AvramDividend.BailOut

open BridgeAux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- Bridge to the Classical-mission structure: every BailOut spectrally negative Lévy process
has a modification on a null set which is a Classical spectrally negative Lévy process with
the same triplet; the Laplace exponents, the standing assumptions, `ψ'(0+)`, the generator and
the scale functions correspond. -/
theorem classical_bridge_core [IsProbabilityMeasure P] (Lv : SpectrallyNegativeLevy P 𝓕) :
    ∃ L : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕,
      L.c = Lv.triplet.c ∧ L.σ = Lv.triplet.σ ∧ L.ν = Lv.triplet.ν ∧
      (∀ᵐ ω ∂P, ∀ t, L.X t ω = Lv.X t ω) ∧
      L.ψ = Lv.triplet.laplaceExponent ∧
      (L.BoundedVariation ↔ Lv.triplet.BoundedVariation) ∧
      L.drift = Lv.triplet.drift ∧
      (Lv.StandingAssumptions → L.Standing) ∧
      ∫ ω, L.X 1 ω ∂P = Lv.psiDerivZero ∧
      (∀ (f : ℝ → ℝ) (x : ℝ), L.generator f x = generator Lv.triplet f x) ∧
      (∀ (f : ℝ → ℝ) (x : ℝ), L.GeneratorIntegrable f x ↔
        Integrable (fun y => f (x + y) - f x - (if |y| < 1 then deriv f x * y else 0))
          Lv.triplet.ν) ∧
      (∀ (q : ℝ) (W : ℝ → ℝ), 0 ≤ q → Lv.triplet.IsScaleFunction q W →
        AvramDividend.Classical.IsScaleFunction L q W) := by
  obtain ⟨L, hc, hσ, hν, N, _, hN0, hX⟩ := exists_classical_version Lv
  have hae : ∀ᵐ ω ∂P, ∀ t, L.X t ω = Lv.X t ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω using hX ω hω
  have hres : Lv.triplet.ν.restrict (Iio 0) = Lv.triplet.ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]; convert Lv.triplet.ν_nonneg_support using 2; ext y; simp
  have hψ : L.ψ = Lv.triplet.laplaceExponent := by
    funext θ
    show AvramDividend.Classical.laplaceExponent L.c L.σ L.ν θ = _
    rw [hc, hσ, hν, laplace_eq]
  have hBV : L.BoundedVariation ↔ Lv.triplet.BoundedVariation := by
    unfold AvramDividend.Classical.SpectrallyNegativeLevy.BoundedVariation
      LevyTriplet.BoundedVariation
    rw [hσ, hν]
    simp only [Real.enorm_eq_ofReal_abs]
  have hint_integrand : ∀ (f : ℝ → ℝ) (x : ℝ),
      AvramDividend.Classical.SpectrallyNegativeLevy.generatorIntegrand f x =
        fun y => f (x + y) - f x - (if |y| < 1 then deriv f x * y else 0) := by
    intro f x; funext y
    unfold AvramDividend.Classical.SpectrallyNegativeLevy.generatorIntegrand
    by_cases h : |y| < 1
    · have hy : y ∈ Ioo (-1:ℝ) 1 := abs_lt.1 h
      simp [h, Set.indicator_of_mem hy]
    · have hy : y ∉ Ioo (-1:ℝ) 1 := fun hy => h (abs_lt.2 hy)
      simp [h, Set.indicator_of_notMem hy]
  refine ⟨L, hc, hσ, hν, hae, hψ, hBV, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold AvramDividend.Classical.SpectrallyNegativeLevy.drift LevyTriplet.drift
    rw [hc, hν]
  · rintro ⟨hmono, h33, hint⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hbv, hd | hν0⟩
      · exact hmono (Or.inr ⟨hBV.1 hbv, by
          have : L.drift = Lv.triplet.drift := by
            unfold AvramDividend.Classical.SpectrallyNegativeLevy.drift LevyTriplet.drift
            rw [hc, hν]
          rw [← this]; exact hd⟩)
      · exact hmono (Or.inl ⟨(hBV.1 hbv).1, by rw [← hν]; exact hν0⟩)
    · refine hint.congr ?_
      filter_upwards [hae] with ω hω; rw [hω]
    · unfold AvramDividend.Classical.SpectrallyNegativeLevy.Condition33
      unfold LevyTriplet.Condition33 at h33
      rw [hσ, hν]
      simpa only [Real.enorm_eq_ofReal_abs] using h33
  · unfold SpectrallyNegativeLevy.psiDerivZero
    apply integral_congr_ae
    filter_upwards [hae] with ω hω; rw [hω]
  · intro f x
    unfold AvramDividend.Classical.SpectrallyNegativeLevy.generator generator
    rw [hint_integrand, hσ, hc, hν, hres]
  · intro f x
    unfold AvramDividend.Classical.SpectrallyNegativeLevy.GeneratorIntegrable IntegrableOn
    rw [hint_integrand, hν, hres]
  · intro q W hq hW
    obtain ⟨h1, h2, h3, h4, h5⟩ := hW
    have hconv := AvramDividend.Classical.levy_laplace_exponent_convexOn_nonnegative L
    have hcont := AvramDividend.Classical.levy_laplace_exponent_continuousOn_nonnegative L
    rw [hψ] at hconv hcont
    have h0 : Lv.triplet.laplaceExponent 0 = 0 := by
      unfold LevyTriplet.laplaceExponent; simp
    refine ⟨h1, fun y _ => h2 y, h3, h4, fun θ hθ hqθ => ?_⟩
    rw [hψ] at hqθ ⊢
    have hPhi : Lv.triplet.Phi q < θ := phi_lt _ hconv hcont h0 q hq θ hθ hqθ
    have heq := h5 θ hPhi
    have hpos : 0 < 1 / (Lv.triplet.laplaceExponent θ - q) := by
      apply div_pos one_pos; linarith
    have hfun : (fun y => Real.exp (-(θ * y)) * W y) = fun y => Real.exp (-θ * y) * W y := by
      funext y; rw [neg_mul]
    rw [hfun]
    refine ⟨?_, by rw [heq, one_div]⟩
    by_contra hni
    have := integral_undef hni
    rw [heq] at this
    exact hpos.ne' this

end AvramDividend.BailOut


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P]
    {𝓕 : MeasureTheory.Filtration NNReal mΩ} (Lv : AvramDividend.BailOut.SpectrallyNegativeLevy P 𝓕) :
    ∃ L : AvramDividend.Classical.SpectrallyNegativeLevy P 𝓕,
      L.c = Lv.triplet.c ∧ L.σ = Lv.triplet.σ ∧ L.ν = Lv.triplet.ν ∧
      (∀ᵐ ω ∂P, ∀ t, L.X t ω = Lv.X t ω) ∧
      L.ψ = Lv.triplet.laplaceExponent ∧
      (L.BoundedVariation ↔ Lv.triplet.BoundedVariation) ∧
      L.drift = Lv.triplet.drift ∧
      (Lv.StandingAssumptions → L.Standing) ∧
      ∫ ω, L.X 1 ω ∂P = Lv.psiDerivZero ∧
      (∀ (f : ℝ → ℝ) (x : ℝ), L.generator f x = AvramDividend.BailOut.generator Lv.triplet f x) ∧
      (∀ (f : ℝ → ℝ) (x : ℝ), L.GeneratorIntegrable f x ↔
        MeasureTheory.Integrable (fun y => f (x + y) - f x - (if |y| < 1 then deriv f x * y else 0))
          Lv.triplet.ν) ∧
      (∀ (q : ℝ) (W : ℝ → ℝ), 0 ≤ q → Lv.triplet.IsScaleFunction q W →
        AvramDividend.Classical.IsScaleFunction L q W) :=
  AvramDividend.BailOut.classical_bridge_core Lv

