-- Prove2me | solution 1 for UnknownLoads.Refined.proposition_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:48:39.272469+00:00
-- url     : https://prove2.me/submissions/0d7c2a15-a2a8-4a9a-8531-b92fb917b6d4

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction
import Definitions.hex_58.hex_9f.Def_UnknownLoads_Refined_System
import Theorems.hex_80.hex_ef.Thm_UnknownLoads_Refined_arrival_mass_eq
import Theorems.hex_36.hex_77.Thm_UnknownLoads_Refined_cadlag_integrableOn
import Theorems.hex_8d.hex_d7.Thm_UnknownLoads_Refined_fluidU_integral_eq

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace UnknownLoads.Refined.P8Aux

open UnknownLoads.Refined

/-- Grönwall's inequality in integral form. -/
lemma gronwall (g : ℝ → ℝ) (T ε M : ℝ) (_hε : 0 < ε) (hM : 0 < M)
    (hg_int : IntegrableOn g (Set.Icc 0 T))
    (hg : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t ∧ g t ≤ ε + M * ∫ s in (0 : ℝ)..t, g s) :
    ∀ t ∈ Set.Icc 0 T, g t ≤ ε * Real.exp (M * t) := by
  intro t ht
  have hgt_int : Integrable (Set.indicator (Set.Icc 0 T) g) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hg_int
  obtain ⟨Gt, hGt⟩ : ∃ Gt : ℝ → ℝ,
      Gt = fun t => ∫ s in (0 : ℝ)..t, Set.indicator (Set.Icc 0 T) g s := ⟨_, rfl⟩
  have hGc : Continuous Gt := by rw [hGt]; exact hgt_int.continuous_primitive 0
  have hind : ∀ x ∈ Set.Icc 0 T, Set.indicator (Set.Icc 0 T) g x = g x :=
    fun x hx => Set.indicator_of_mem hx g
  have hGeq : ∀ x ∈ Set.Icc 0 T, ∫ s in (0 : ℝ)..x, g s = Gt x := by
    intro x hx
    rw [hGt]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le hx.1] at hy
    exact (hind y ⟨hy.1, hy.2.trans hx.2⟩).symm
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun t => ε * t + M * ∫ s in (0 : ℝ)..t, Gt s := ⟨_, rfl⟩
  have hAd : ∀ x, HasDerivAt A (ε + M * Gt x) x := by
    intro x
    rw [hA]
    have h := ((hasDerivAt_id x).const_mul ε).add
      ((hGc.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul M)
    exact h.congr_deriv (by ring)
  have hGA : ∀ x ∈ Set.Icc 0 T, Gt x ≤ A x := by
    intro x hx
    have hc : Continuous (fun s => ε + M * Gt s) := continuous_const.add (continuous_const.mul hGc)
    have h1 : Gt x ≤ ∫ s in (0 : ℝ)..x, (ε + M * Gt s) := by
      have e : Gt x = ∫ s in (0 : ℝ)..x, Set.indicator (Set.Icc 0 T) g s := by rw [hGt]
      rw [e]
      refine intervalIntegral.integral_mono_on (f := fun s => Set.indicator (Set.Icc 0 T) g s)
        (g := fun s => ε + M * Gt s) hx.1 (hgt_int.intervalIntegrable)
        (hc.intervalIntegrable _ _) ?_
      intro y hy
      have hyT : y ∈ Set.Icc 0 T := ⟨hy.1, hy.2.trans hx.2⟩
      show Set.indicator (Set.Icc 0 T) g y ≤ ε + M * Gt y
      rw [hind y hyT, ← hGeq y hyT]
      exact (hg y hyT).2
    have h2 : ∫ s in (0 : ℝ)..x, (ε + M * Gt s) = A x := by
      have hc0 : Continuous (fun _ : ℝ => ε) := continuous_const
      have hc2 : Continuous (fun s => M * Gt s) := continuous_const.mul hGc
      rw [intervalIntegral.integral_add (hc0.intervalIntegrable 0 x)
        (hc2.intervalIntegrable 0 x), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, smul_eq_mul, sub_zero, hA, mul_comm x ε]
    linarith
  have hgb := le_gronwallBound_of_liminf_deriv_right_le (f := A)
    (f' := fun x => ε + M * Gt x) (δ := 0) (K := M) (ε := ε) (a := 0) (b := T)
    (fun x _ => (hAd x).continuousAt.continuousWithinAt)
    (fun x _ r hr => ((hAd x).hasDerivWithinAt.liminf_right_slope_le hr).mono
      (fun z hz => by simpa only [slope_def_module, smul_eq_mul] using hz))
    (by rw [hA]; simp)
    (fun x hx => by
      have := mul_le_mul_of_nonneg_left (hGA x (Set.Ico_subset_Icc_self hx)) hM.le
      linarith) t ht
  rw [gronwallBound_of_K_ne_0 hM.ne'] at hgb
  simp only [sub_zero, zero_mul, zero_add] at hgb
  have h3 := mul_le_mul_of_nonneg_left hgb hM.le
  have h4 : M * (ε / M * (Real.exp (M * t) - 1)) = ε * Real.exp (M * t) - ε := by
    rw [← mul_assoc, mul_div_cancel₀ ε hM.ne']; ring
  have h5 := (hg t ht).2
  rw [hGeq t ht] at h5
  have h6 := mul_le_mul_of_nonneg_left (hGA t ht) hM.le
  linarith

lemma sum_range_shift (q : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ Finset.range j, q (i + 1) = ∑ i ∈ Finset.Icc 1 j, q i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

lemma abel_sum (x : ℕ → ℝ) (B : ℕ) :
    ∑ i ∈ Finset.Icc 1 B, (i : ℝ) * (x i - x (i + 1)) =
      ∑ i ∈ Finset.Icc 1 B, x i - (B : ℝ) * x (B + 1) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]
    push_cast; ring

lemma tsum_shift_eq {x : ℕ → ℝ} {B : ℕ} (hx : ∀ i, B < i → x i = 0) :
    ∑' i, x (i + 1) = ∑ i ∈ Finset.Icc 1 B, x i := by
  rw [tsum_eq_sum (s := Finset.range B), sum_range_shift]
  intro i hi
  simp only [Finset.mem_range, not_lt] at hi
  exact hx (i + 1) (by omega)

end UnknownLoads.Refined.P8Aux

open UnknownLoads.Refined UnknownLoads.Refined.P8Aux

theorem solution (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α)
    (BT : ℕ) (ω : Ω) (hω : sys.IsNicePath BT ω) :
    TendstoUniformlyOn (fun n t => sys.totalMass n ω t) (D.fluidU sys.q0) atTop
      (Icc 0 D.T) := by
  obtain ⟨-, hsolve, -, -, -, ⟨nT, hnT⟩, h12a, h12b, h12c⟩ := hω
  obtain ⟨hucont, hueq⟩ := fluidU_integral_eq D sys.q0
  have hμ := D.mu_pos
  have h0 : (0 : ℝ) ∈ Icc 0 D.T := ⟨le_rfl, D.T_pos.le⟩
  set N0 := max nT 1 with hN0
  -- the solution and the bound (11) for `n ≥ N0`
  have hsol : ∀ n, N0 ≤ n → sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω) :=
    fun n hn => (hsolve n (le_trans (le_max_right _ _) hn)).1
  have hB : ∀ n, N0 ≤ n → ∀ t ∈ Icc 0 D.T, sys.q n ω t (BT + 1) = 0 ∧ sys.ℓ n ω t ≤ BT :=
    fun n hn => hnT n (le_trans (le_max_left _ _) hn)
  have hzero : ∀ n, N0 ≤ n → ∀ t ∈ Icc 0 D.T, ∀ i, BT < i → sys.q n ω t i = 0 := by
    intro n hn t ht i hi
    have hq := (hsol n hn).2.2.1 t ht
    exact le_antisymm ((hB n hn t ht).1 ▸ antitone_nat_of_succ_le hq.2.2 (by omega))
      (hq.2.1 i).1
  -- `q(0)` vanishes beyond `BT`, and `u(0) = ∑_{i ≤ BT} q(0, i)`
  have hq0z : ∀ i, BT < i → sys.q0 i = 0 := by
    intro i hi
    refine tendsto_nhds_unique (h12a i) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop N0] with n hn
    exact (hzero n hn 0 h0 i hi).symm
  have hu0 : D.fluidU sys.q0 0 = ∑ i ∈ Finset.Icc 1 BT, sys.q0 i := by
    simp only [LoadData.fluidU, mul_zero, Real.exp_zero, mul_one, intervalIntegral.integral_same,
      add_zero]
    exact tsum_shift_eq hq0z
  have hmass : ∀ n, N0 ≤ n → ∀ t ∈ Icc 0 D.T,
      sys.totalMass n ω t = ∑ i ∈ Finset.Icc 1 BT, sys.q n ω t i :=
    fun n hn t ht => tsum_shift_eq (hzero n hn t ht)
  -- integrability of the occupancy coordinates
  have hqint : ∀ n, N0 ≤ n → ∀ i, IntegrableOn (fun s => sys.q n ω s i) (Icc 0 D.T) := by
    intro n hn i
    refine cadlag_integrableOn _ D.T ((hsol n hn).1 i) 1 (fun t ht => ?_)
    have := ((hsol n hn).2.2.1 t ht).2.1 i
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hmint : ∀ n, N0 ≤ n → IntegrableOn (fun s => sys.totalMass n ω s) (Icc 0 D.T) := by
    intro n hn
    have : IntegrableOn (fun s => ∑ i ∈ Finset.Icc 1 BT, sys.q n ω s i) (Icc 0 D.T) :=
      integrable_finsetSum _ (fun i _ => hqint n hn i)
    exact this.congr_fun (fun s hs => (hmass n hn s hs).symm) measurableSet_Icc
  have huint : IntegrableOn (D.fluidU sys.q0) (Icc 0 D.T) := hucont.integrableOn_Icc
  -- the initial condition `qₙ(0) = qInit`
  have hinit : ∀ n, N0 ≤ n → ∀ i, sys.qInit n ω i = sys.q n ω 0 i := by
    intro n hn i
    have harr0 : sys.arrivals n ω 0 = 0 := by
      simp [Primitives.arrivals, LoadData.cumRate, (sys.N 0).zero]
    have hA0 : sys.arrivalProc n ω (sys.q n ω) (sys.ℓ n ω) 0 i = 0 := by
      unfold Primitives.arrivalProc
      split_ifs
      · rfl
      · rw [harr0]; simp
    have hD0 : sys.departureProc n ω (sys.q n ω) 0 i = 0 := by
      unfold Primitives.departureProc
      split_ifs
      · rfl
      · simp [(sys.N i).zero]
    have := (hsol n hn).2.2.2.1 0 h0 i
    rw [hA0, hD0] at this
    linarith
  -- departure clocks
  set f : ℕ → ℕ → ℝ → ℝ := fun n i t =>
    ∫ s in (0 : ℝ)..t, D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) with hf
  have hf_mem : ∀ n, N0 ≤ n → ∀ i : ℕ, ∀ t ∈ Icc 0 D.T, f n i t ∈ Icc 0 (D.mu * i * D.T) := by
    intro n hn i t ht
    have hbd : ∀ s ∈ Icc 0 D.T, 0 ≤ D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ∧
        D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ≤ D.mu * i := by
      intro s hs
      have hQ := (hsol n hn).2.2.1 s hs
      have a1 := hQ.2.2 i
      have a2 := (hQ.2.1 i).2
      have a3 := (hQ.2.1 (i + 1)).1
      have hmi : 0 ≤ D.mu * (i : ℝ) := by positivity
      constructor
      · exact mul_nonneg hmi (by linarith)
      · calc D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ≤ D.mu * i * 1 :=
              mul_le_mul_of_nonneg_left (by linarith) hmi
          _ = D.mu * i := mul_one _
    constructor
    · exact intervalIntegral.integral_nonneg ht.1 (fun s hs => (hbd s ⟨hs.1, hs.2.trans ht.2⟩).1)
    · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (C := D.mu * i) (f := fun s => D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)))
        (fun s hs => by
          rw [uIoc_of_le ht.1] at hs
          have h := hbd s ⟨hs.1.le, hs.2.trans ht.2⟩
          rw [Real.norm_eq_abs, abs_of_nonneg h.1]; exact h.2)
      rw [sub_zero, abs_of_nonneg ht.1, Real.norm_eq_abs] at this
      have hmi : 0 ≤ D.mu * (i : ℝ) := by positivity
      calc f n i t ≤ |f n i t| := le_abs_self _
        _ ≤ D.mu * i * t := this
        _ ≤ D.mu * i * D.T := mul_le_mul_of_nonneg_left ht.2 hmi
  have hdep_eq : ∀ (n i : ℕ), 1 ≤ i → ∀ t, sys.dep n ω t i =
      (1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * f n i t) ω : ℝ) := by
    intro n i hi t
    have hi0 : i ≠ 0 := by omega
    simp [System.dep, Primitives.departureProc, hi0, hf]
  -- Abel summation of the clocks: `∑ fᵢ(t) = µ ∫₀ᵗ uₙ`
  have habel : ∀ n, N0 ≤ n → ∀ t ∈ Icc 0 D.T,
      ∑ i ∈ Finset.Icc 1 BT, f n i t = D.mu * ∫ s in (0 : ℝ)..t, sys.totalMass n ω s := by
    intro n hn t ht
    have hII : ∀ i, IntervalIntegrable (fun s => sys.q n ω s i) volume 0 t := by
      intro i
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      exact (hqint n hn i).mono_set (Icc_subset_Icc le_rfl ht.2)
    simp only [hf]
    rw [← intervalIntegral.integral_finsetSum (fun i _ =>
      (((hII i).sub (hII (i + 1))).const_mul (D.mu * i)))]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    have hsT : s ∈ Icc 0 D.T := ⟨hs.1, hs.2.trans ht.2⟩
    simp only
    rw [hmass n hn s hsT]
    have := abel_sum (fun i => sys.q n ω s i) BT
    rw [hzero n hn s hsT (BT + 1) (by omega), mul_zero, sub_zero] at this
    rw [← this, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring
  -- the main estimate
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε' hε'
  set E := Real.exp (D.mu * D.T) with hE
  have hEpos : 0 < E := Real.exp_pos _
  set ε := ε' / (2 * ((BT : ℝ) + 2) * E) with hε_def
  have hε : 0 < ε := by positivity
  -- (E2) initial mass
  have hE2 : ∀ᶠ n : ℕ in atTop,
      |∑ i ∈ Finset.Icc 1 BT, sys.q n ω 0 i - ∑ i ∈ Finset.Icc 1 BT, sys.q0 i| < ε := by
    have ht := tendsto_finsetSum (Finset.Icc 1 BT) (fun i _ => h12a i)
    have := (Metric.tendsto_nhds.mp ht) ε hε
    simpa [Real.dist_eq] using this
  -- (E3) arrivals
  have hE3 := h12b 0 ⟨le_rfl, by norm_num⟩ ε hε
  -- (E4) departures
  have hE4 : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.Icc 1 BT, ∀ t ∈ Icc 0 (D.mu * i * D.T),
      (n : ℝ) ^ (0 : ℝ) * |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * t) ω : ℝ) - t| ≤ ε := by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact h12c 0 ⟨le_rfl, by norm_num⟩ i (Finset.mem_Icc.mp hi).1 ε hε
  filter_upwards [eventually_ge_atTop N0, hE2, hE3, hE4] with n hn hn2 hn3 hn4 t ht
  simp only [Real.rpow_zero, one_mul] at hn3 hn4
  -- the error `e = uₙ − u`
  set e : ℝ → ℝ := fun s => sys.totalMass n ω s - D.fluidU sys.q0 s with he
  have heint : IntegrableOn e (Icc 0 D.T) := (hmint n hn).sub huint
  set η := ((BT : ℝ) + 2) * ε with hη
  have hηpos : 0 < η := by positivity
  have hkey : ∀ s ∈ Icc 0 D.T, |e s| ≤ η + D.mu * ∫ r in (0 : ℝ)..s, |e r| := by
    intro s hs
    obtain ⟨-, hsumA⟩ := arrival_mass_eq D sys ω n (hsol n hn) BT (hB n hn) s hs
    have heqs : ∀ i, sys.q n ω s i = sys.q n ω 0 i + sys.arr n ω s i - sys.dep n ω s i := by
      intro i
      rw [← hinit n hn i]
      exact (hsol n hn).2.2.2.1 s hs i
    have hU : sys.totalMass n ω s = ∑ i ∈ Finset.Icc 1 BT, sys.q n ω 0 i +
        (1 / (n : ℝ)) * (sys.arrivals n ω s : ℝ) - ∑ i ∈ Finset.Icc 1 BT, sys.dep n ω s i := by
      rw [hmass n hn s hs, ← hsumA, Finset.sum_congr rfl (fun i _ => heqs i),
        Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hDerr : |∑ i ∈ Finset.Icc 1 BT, sys.dep n ω s i -
        ∑ i ∈ Finset.Icc 1 BT, f n i s| ≤ BT * ε := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ i ∈ Finset.Icc 1 BT, (sys.dep n ω s i - f n i s)|
          ≤ ∑ i ∈ Finset.Icc 1 BT, |sys.dep n ω s i - f n i s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.Icc 1 BT, ε := by
            apply Finset.sum_le_sum
            intro i hi
            rw [hdep_eq n i (Finset.mem_Icc.mp hi).1 s]
            exact hn4 i hi (f n i s) (hf_mem n hn i s hs)
        _ = BT * ε := by simp
    have huq := hueq s hs
    have hint_e : (∫ r in (0 : ℝ)..s, e r) =
        (∫ r in (0 : ℝ)..s, sys.totalMass n ω r) - ∫ r in (0 : ℝ)..s, D.fluidU sys.q0 r := by
      have h1 : IntervalIntegrable (fun r => sys.totalMass n ω r) volume 0 s := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1]
        exact (hmint n hn).mono_set (Icc_subset_Icc le_rfl hs.2)
      have h2 : IntervalIntegrable (D.fluidU sys.q0) volume 0 s := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1]
        exact huint.mono_set (Icc_subset_Icc le_rfl hs.2)
      exact intervalIntegral.integral_sub h1 h2
    have habs : |∫ r in (0 : ℝ)..s, e r| ≤ ∫ r in (0 : ℝ)..s, |e r| :=
      intervalIntegral.abs_integral_le_integral_abs hs.1
    have hrep : e s = (∑ i ∈ Finset.Icc 1 BT, sys.q n ω 0 i - ∑ i ∈ Finset.Icc 1 BT, sys.q0 i) +
        ((1 / (n : ℝ)) * (sys.arrivals n ω s : ℝ) - D.cumRate s) -
        (∑ i ∈ Finset.Icc 1 BT, sys.dep n ω s i - ∑ i ∈ Finset.Icc 1 BT, f n i s) -
        D.mu * ∫ r in (0 : ℝ)..s, e r := by
      rw [hint_e, he]; simp only
      rw [hU, habel n hn s hs, ← hu0]
      linarith
    have h3 := hn3 s hs
    have hm := mul_le_mul_of_nonneg_left habs hμ.le
    rw [hrep]
    calc |(∑ i ∈ Finset.Icc 1 BT, sys.q n ω 0 i - ∑ i ∈ Finset.Icc 1 BT, sys.q0 i) +
          ((1 / (n : ℝ)) * (sys.arrivals n ω s : ℝ) - D.cumRate s) -
          (∑ i ∈ Finset.Icc 1 BT, sys.dep n ω s i - ∑ i ∈ Finset.Icc 1 BT, f n i s) -
          D.mu * ∫ r in (0 : ℝ)..s, e r|
        ≤ |∑ i ∈ Finset.Icc 1 BT, sys.q n ω 0 i - ∑ i ∈ Finset.Icc 1 BT, sys.q0 i| +
          |(1 / (n : ℝ)) * (sys.arrivals n ω s : ℝ) - D.cumRate s| +
          |∑ i ∈ Finset.Icc 1 BT, sys.dep n ω s i - ∑ i ∈ Finset.Icc 1 BT, f n i s| +
          |D.mu * ∫ r in (0 : ℝ)..s, e r| := by
          have a := abs_add_le
            ((∑ i ∈ Finset.Icc 1 BT, sys.q n ω 0 i - ∑ i ∈ Finset.Icc 1 BT, sys.q0 i) +
            ((1 / (n : ℝ)) * (sys.arrivals n ω s : ℝ) - D.cumRate s))
            (-(∑ i ∈ Finset.Icc 1 BT, sys.dep n ω s i - ∑ i ∈ Finset.Icc 1 BT, f n i s))
          have b := abs_add_le
            ((∑ i ∈ Finset.Icc 1 BT, sys.q n ω 0 i - ∑ i ∈ Finset.Icc 1 BT, sys.q0 i) +
            ((1 / (n : ℝ)) * (sys.arrivals n ω s : ℝ) - D.cumRate s) -
            (∑ i ∈ Finset.Icc 1 BT, sys.dep n ω s i - ∑ i ∈ Finset.Icc 1 BT, f n i s))
            (-(D.mu * ∫ r in (0 : ℝ)..s, e r))
          have c := abs_add_le
            (∑ i ∈ Finset.Icc 1 BT, sys.q n ω 0 i - ∑ i ∈ Finset.Icc 1 BT, sys.q0 i)
            ((1 / (n : ℝ)) * (sys.arrivals n ω s : ℝ) - D.cumRate s)
          rw [abs_neg] at a b
          rw [sub_eq_add_neg _ (D.mu * ∫ r in (0 : ℝ)..s, e r)]
          rw [sub_eq_add_neg ((∑ i ∈ Finset.Icc 1 BT, sys.q n ω 0 i -
            ∑ i ∈ Finset.Icc 1 BT, sys.q0 i) +
            ((1 / (n : ℝ)) * (sys.arrivals n ω s : ℝ) - D.cumRate s))] at b ⊢
          linarith
      _ ≤ ε + ε + BT * ε + D.mu * ∫ r in (0 : ℝ)..s, |e r| := by
          rw [abs_mul, abs_of_pos hμ]
          linarith [hn2.le]
      _ = η + D.mu * ∫ r in (0 : ℝ)..s, |e r| := by rw [hη]; ring
  have hgr := gronwall (fun s => |e s|) D.T η D.mu hηpos hμ heint.abs
    (fun s hs => ⟨abs_nonneg _, hkey s hs⟩) t ht
  have hfin : |e t| < ε' := by
    calc |e t| ≤ η * Real.exp (D.mu * t) := hgr
      _ ≤ η * E := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ht.2 hμ.le)) hηpos.le
      _ = ε' / 2 := by
          rw [hη, hε_def]; field_simp
      _ < ε' := by linarith
  rw [Real.dist_eq, abs_sub_comm]
  exact hfin
