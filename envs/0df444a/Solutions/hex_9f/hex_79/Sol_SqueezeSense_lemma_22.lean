-- Prove2me | solution 1 for SqueezeSense.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-11T23:37:48.283288+00:00
-- url     : https://prove2.me/submissions/36aa1acc-e159-4af3-a741-324f361e0c48

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Interval

/-!
# The platform statement `SqueezeSense.lemma_22`

Reduction to piecewise-constant signals for Gaussian protocols, proved from scratch:
`ψ t = ⌊t⌋ + Φ (t - ⌊t⌋)` with `Φ t = ∫₀ᵗ φ` is differentiable everywhere with derivative the
folded pulse `jac φ s = φ (s - ⌊s⌋₊)` (one-sided derivatives at the integers, where `φ` vanishes),
hence it is a monotone change of variables, and the sensing time `ψ S` has the same block count.
-/


open MeasureTheory ProbabilityTheory Filter Topology
open scoped Interval

namespace SqueezeSense
namespace L22

/-!
# The straightening map ψ for the pulsed signal

For a pulse shape `φ` (continuous, supported in `[0,1]`, positive inside, integral `1`) we put
`Φ t = ∫₀ᵗ φ` and `ψ t = ⌊t⌋ + Φ (t - ⌊t⌋)`.

`ψ` is an increasing bijection of `[0,∞)` fixing the non-negative integers, and for `0 ≤ a ≤ b`

  `∫_{ψ a}^{ψ b} f_step  =  ∫_a^b f_pulsed`,

because both primitives equal `∑_k m_k (Φ(b-k) - Φ(a-k))`. This is the content of Lemma 22 of
arXiv:2609.38678v1: the piecewise-constant signal is the pulse signal with the time axis
straightened by `ψ`.

This file develops `Φ`, `ψ` and their elementary properties (no tree manipulation yet).
-/

noncomputable section

/-- The clamped value `max 0 (min 1 u)`. -/
noncomputable def clamp (u : ℝ) : ℝ := max 0 (min 1 u)

lemma clamp_of_nonpos {u : ℝ} (h : u ≤ 0) : clamp u = 0 := by
  unfold clamp
  rw [max_eq_left (le_trans (min_le_right _ _) h)]

lemma clamp_of_one_le {u : ℝ} (h : 1 ≤ u) : clamp u = 1 := by
  unfold clamp
  rw [min_eq_left h, max_eq_right zero_le_one]

lemma clamp_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : clamp u = u := by
  unfold clamp
  rw [min_eq_right h1, max_eq_right h0]

lemma clamp_nonneg (u : ℝ) : 0 ≤ clamp u := le_max_left _ _

lemma clamp_le_one (u : ℝ) : clamp u ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- Case split helper (avoids depending on the name of `le_or_lt`). -/
lemma le_or_lt' (a b : ℝ) : a ≤ b ∨ b < a := by
  rcases lt_trichotomy a b with h | h | h
  · exact Or.inl h.le
  · exact Or.inl h.le
  · exact Or.inr h

/-- `Φ t = ∫₀ᵗ φ`. -/
noncomputable def Phi (φ : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, φ s

/-- The straightening map `ψ t = ⌊t⌋ + Φ (t - ⌊t⌋)`. -/
noncomputable def psi (φ : ℝ → ℝ) (t : ℝ) : ℝ := (⌊t⌋₊ : ℝ) + Phi φ (t - ⌊t⌋₊)

section pulse
variable {φ : ℝ → ℝ}

lemma phi_zero_of_lt_zero (hφ : IsPulseShape φ) {t : ℝ} (ht : t < 0) : φ t = 0 :=
  hφ.2.1 t (fun h => absurd h.1 (not_le.mpr ht))

lemma phi_zero_of_one_lt (hφ : IsPulseShape φ) {t : ℝ} (ht : 1 < t) : φ t = 0 :=
  hφ.2.1 t (fun h => absurd h.2 (not_le.mpr ht))

lemma phi_pos (hφ : IsPulseShape φ) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 < φ t :=
  hφ.2.2.1 t ht

lemma phi_at_zero (hφ : IsPulseShape φ) : φ 0 = 0 := by
  have hsub : Tendsto φ (𝓝[Set.Iio (0:ℝ)] 0) (𝓝 (φ 0)) :=
    Filter.Tendsto.mono_left hφ.1.continuousAt nhdsWithin_le_nhds
  have hzero : Tendsto φ (𝓝[Set.Iio (0:ℝ)] 0) (𝓝 0) := by
    have hφ0 : (fun _ => (0:ℝ)) =ᶠ[𝓝[Set.Iio (0:ℝ)] 0] φ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (phi_zero_of_lt_zero hφ ht).symm
    exact Filter.Tendsto.congr' hφ0 tendsto_const_nhds
  exact tendsto_nhds_unique hsub hzero

lemma phi_at_one (hφ : IsPulseShape φ) : φ 1 = 0 := by
  have hsub : Tendsto φ (𝓝[Set.Ioi (1:ℝ)] 1) (𝓝 (φ 1)) :=
    Filter.Tendsto.mono_left hφ.1.continuousAt nhdsWithin_le_nhds
  have hzero : Tendsto φ (𝓝[Set.Ioi (1:ℝ)] 1) (𝓝 0) := by
    have hφ0 : (fun _ => (0:ℝ)) =ᶠ[𝓝[Set.Ioi (1:ℝ)] 1] φ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (phi_zero_of_one_lt hφ ht).symm
    exact Filter.Tendsto.congr' hφ0 tendsto_const_nhds
  exact tendsto_nhds_unique hsub hzero

lemma phi_zero_of_le_zero (hφ : IsPulseShape φ) {s : ℝ} (hs : s ≤ 0) : φ s = 0 := by
  rcases lt_or_eq_of_le hs with h | h
  · exact phi_zero_of_lt_zero hφ h
  · rw [h]; exact phi_at_zero hφ

lemma phi_zero_of_one_le (hφ : IsPulseShape φ) {s : ℝ} (hs : 1 ≤ s) : φ s = 0 := by
  rcases lt_or_eq_of_le hs with h | h
  · exact phi_zero_of_one_lt hφ h
  · rw [← h]; exact phi_at_one hφ

lemma phi_nonneg (hφ : IsPulseShape φ) (t : ℝ) : 0 ≤ φ t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [phi_zero_of_lt_zero hφ h]
  · rw [h, phi_at_zero hφ]
  · rcases lt_trichotomy t 1 with h1 | h1 | h1
    · exact (phi_pos hφ ⟨h, h1⟩).le
    · rw [h1, phi_at_one hφ]
    · rw [phi_zero_of_one_lt hφ h1]

lemma Phi_zero (φ : ℝ → ℝ) : Phi φ 0 = 0 := by simp [Phi]

lemma phi_zero_on_uIcc_of_nonpos (hφ : IsPulseShape φ) {t : ℝ} (ht : t ≤ 0) :
    Set.EqOn φ (fun _ => (0:ℝ)) (Set.uIcc (0:ℝ) t) := by
  intro s hs
  rw [Set.mem_uIcc] at hs
  rcases hs with ⟨-, h2⟩ | ⟨-, h2⟩
  · exact phi_zero_of_le_zero hφ (le_trans h2 ht)
  · exact phi_zero_of_le_zero hφ h2

lemma Phi_eq_zero_of_nonpos (hφ : IsPulseShape φ) {t : ℝ} (ht : t ≤ 0) : Phi φ t = 0 := by
  simp only [Phi]
  rw [intervalIntegral.integral_congr (phi_zero_on_uIcc_of_nonpos hφ ht),
    intervalIntegral.integral_zero]

lemma Phi_eq_one_of_one_le (hφ : IsPulseShape φ) {t : ℝ} (ht : 1 ≤ t) : Phi φ t = 1 := by
  have hint1 : IntervalIntegrable φ volume (0:ℝ) 1 := hφ.1.intervalIntegrable _ _
  have hint2 : IntervalIntegrable φ volume (1:ℝ) t := hφ.1.intervalIntegrable _ _
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have htail : ∫ s in (1:ℝ)..t, φ s = 0 := by
    have h : Set.EqOn φ (fun _ => (0:ℝ)) (Set.uIcc (1:ℝ) t) := by
      intro s hs
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact phi_zero_of_one_le hφ h1
      · exact phi_zero_of_one_le hφ (le_trans ht h1)
    rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero]
  have hpt : ∫ s in (0:ℝ)..1, φ s = 1 := hφ.2.2.2
  simp only [Phi]
  rw [← hadd, htail, add_zero, hpt]

lemma Phi_nonneg (hφ : IsPulseShape φ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Phi φ t :=
  intervalIntegral.integral_nonneg ht (fun u _ => phi_nonneg hφ u)

/-- `Φ` is monotone on `[0,∞)`. -/
lemma Phi_mono (hφ : IsPulseShape φ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Phi φ a ≤ Phi φ b := by
  have hint1 : IntervalIntegrable φ volume (0:ℝ) a := hφ.1.intervalIntegrable _ _
  have hint2 : IntervalIntegrable φ volume a b := hφ.1.intervalIntegrable _ _
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hnn : 0 ≤ ∫ s in a..b, φ s :=
    intervalIntegral.integral_nonneg hab (fun u _ => phi_nonneg hφ u)
  simp only [Phi]
  linarith [hadd]

lemma Phi_strictMonoOn (hφ : IsPulseShape φ) :
    StrictMonoOn (Phi φ) (Set.Icc (0:ℝ) 1) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha.1
  have hb1 : b ≤ 1 := hb.2
  have hint1 : IntervalIntegrable φ volume (0:ℝ) a := hφ.1.intervalIntegrable _ _
  have hint2 : IntervalIntegrable φ volume a b := hφ.1.intervalIntegrable _ _
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hpos : 0 < ∫ s in a..b, φ s := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.uIoc a b)] φ :=
      Filter.Eventually.of_forall (fun s => phi_nonneg hφ s)
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn (hφ.1.intervalIntegrable a b)]
    refine ⟨hab, ?_⟩
    have hsub : Set.Ioo a b ⊆ Function.support φ ∩ Set.Ioc a b := by
      intro x hx
      have hx0 : 0 < x := lt_of_le_of_lt ha0 hx.1
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hb1
      exact ⟨ne_of_gt (phi_pos hφ ⟨hx0, hx1⟩), hx.1, hx.2.le⟩
    have hvol : 0 < volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact lt_of_lt_of_le hvol (measure_mono hsub)
  simp only [Phi]
  linarith [hadd]

lemma Phi_le_one (hφ : IsPulseShape φ) {t : ℝ} (ht : 0 ≤ t) : Phi φ t ≤ 1 := by
  rcases le_or_lt' t 1 with h | h
  · have hPhi1 : Phi φ 1 = 1 := hφ.2.2.2
    have := Phi_mono hφ ht h
    rwa [hPhi1] at this
  · rw [Phi_eq_one_of_one_le hφ h.le]

lemma Phi_lt_one (hφ : IsPulseShape φ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : Phi φ u < 1 := by
  have h1mem : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have hu : u ∈ Set.Icc (0:ℝ) 1 := ⟨h0, h1.le⟩
  have hstrict := Phi_strictMonoOn hφ hu h1mem h1
  have hPhi1 : Phi φ 1 = 1 := hφ.2.2.2
  rwa [hPhi1] at hstrict

/-! ### ψ -/

lemma psi_zero (φ : ℝ → ℝ) : psi φ 0 = 0 := by
  simp [psi, Phi_zero]

lemma psi_nat (φ : ℝ → ℝ) (n : ℕ) : psi φ (n : ℝ) = n := by
  have h : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  simp [psi, h, Phi_zero]

lemma psi_floor_le (hφ : IsPulseShape φ) {t : ℝ} (ht : 0 ≤ t) : (⌊t⌋₊ : ℝ) ≤ psi φ t := by
  have h0 : 0 ≤ t - ⌊t⌋₊ := by have := Nat.floor_le ht; linarith
  simp only [psi]
  linarith [Phi_nonneg hφ h0]

lemma psi_lt_floor_add_one (hφ : IsPulseShape φ) {t : ℝ} (ht : 0 ≤ t) :
    psi φ t < (⌊t⌋₊ : ℝ) + 1 := by
  have h0 : 0 ≤ t - ⌊t⌋₊ := by have := Nat.floor_le ht; linarith
  have h1 : t - ⌊t⌋₊ < 1 := by have := Nat.lt_floor_add_one t; linarith
  simp only [psi]
  linarith [Phi_lt_one hφ h0 h1]

lemma psi_nonneg (hφ : IsPulseShape φ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ psi φ t := by
  have := psi_floor_le hφ ht
  have h0 : (0:ℝ) ≤ ⌊t⌋₊ := Nat.cast_nonneg _
  linarith

lemma psi_frac (hφ : IsPulseShape φ) {t : ℝ} (ht : 0 ≤ t) : psi φ t = (⌊t⌋₊ : ℝ) + Phi φ (t - ⌊t⌋₊) := rfl

lemma floor_psi (hφ : IsPulseShape φ) {t : ℝ} (ht : 0 ≤ t) : ⌊psi φ t⌋₊ = ⌊t⌋₊ := by
  have h0 : 0 ≤ psi φ t := psi_nonneg hφ ht
  rw [Nat.floor_eq_iff h0]
  exact ⟨psi_floor_le hφ ht, psi_lt_floor_add_one hφ ht⟩

/-- The fractional part of `ψ t` is `Φ` of the fractional part of `t`. -/
lemma psi_sub_floor (hφ : IsPulseShape φ) {t : ℝ} (ht : 0 ≤ t) :
    psi φ t - ⌊t⌋₊ = Phi φ (t - ⌊t⌋₊) := by
  rw [psi_frac hφ ht]; ring

lemma psi_lt_of_lt (hφ : IsPulseShape φ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    psi φ a < psi φ b := by
  have hb0 : 0 ≤ b := le_trans ha hab.le
  have hle : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab.le
  rcases lt_or_eq_of_le hle with hlt | heq
  · -- the two floors are different: jump across the integer boundary
    have h1 : psi φ a < (⌊a⌋₊ : ℝ) + 1 := psi_lt_floor_add_one hφ ha
    have h2 : (⌊a⌋₊ : ℝ) + 1 ≤ (⌊b⌋₊ : ℝ) := by
      have : ⌊a⌋₊ + 1 ≤ ⌊b⌋₊ := hlt
      exact_mod_cast this
    have h3 : (⌊b⌋₊ : ℝ) ≤ psi φ b := psi_floor_le hφ hb0
    linarith
  · -- same floor: reduce to strict monotonicity of Φ
    have hfa0 : 0 ≤ a - ⌊a⌋₊ := by have := Nat.floor_le ha; linarith
    have hfa1 : a - ⌊a⌋₊ < 1 := by have := Nat.lt_floor_add_one a; linarith
    have hfb1 : b - ⌊a⌋₊ < 1 := by
      rw [heq]; have := Nat.lt_floor_add_one b; linarith
    have hlt' : a - ⌊a⌋₊ < b - ⌊a⌋₊ := by linarith
    have hst := Phi_strictMonoOn hφ (Set.mem_Icc.mpr ⟨hfa0, hfa1.le⟩)
      (Set.mem_Icc.mpr ⟨by linarith, hfb1.le⟩) hlt'
    have e1 : psi φ a = (⌊a⌋₊ : ℝ) + Phi φ (a - ⌊a⌋₊) := rfl
    have e2 : psi φ b = (⌊a⌋₊ : ℝ) + Phi φ (b - ⌊a⌋₊) := by
      simp only [psi]
      rw [← heq]
    rw [e1, e2]
    linarith

lemma psi_mono (hφ : IsPulseShape φ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    psi φ a ≤ psi φ b := by
  rcases eq_or_lt_of_le hab with h | h
  · rw [h]
  · exact (psi_lt_of_lt hφ ha h).le

lemma Phi_pos (hφ : IsPulseShape φ) {u : ℝ} (h : 0 < u) : 0 < Phi φ u := by
  rcases le_or_lt' u 1 with hu | hu
  · rcases lt_or_eq_of_le hu with h' | h'
    · have hst := Phi_strictMonoOn hφ (Set.mem_Icc.mpr ⟨le_refl 0, zero_le_one⟩)
        (Set.mem_Icc.mpr ⟨h.le, h'.le⟩) h
      rwa [Phi_zero] at hst
    · rw [h', Phi_eq_one_of_one_le hφ le_rfl]; norm_num
  · rw [Phi_eq_one_of_one_le hφ hu.le]; norm_num

/-- The clamped identity: `clamp (ψ t - k) = Φ (t - k)` for `t ≥ 0`. -/
lemma clamp_psi_sub (hφ : IsPulseShape φ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    clamp (psi φ t - k) = Phi φ (t - k) := by
  set n : ℕ := ⌊t⌋₊ with hn
  have hu0 : 0 ≤ t - n := by
    have := Nat.floor_le ht; simp only [hn]; linarith
  have hu1 : t - n < 1 := by
    have := Nat.lt_floor_add_one t; simp only [hn]; linarith
  have hpsi : psi φ t = (n:ℝ) + Phi φ (t - n) := by
    simp only [psi, hn]
  by_cases hk : k ≤ n
  · rcases lt_or_eq_of_le hk with hlt | heq
    · -- k < n: both sides are 1
      have h1 : (1:ℝ) ≤ ((n - k : ℕ) : ℝ) := by
        have : 1 ≤ n - k := Nat.one_le_iff_ne_zero.mpr (by omega)
        exact_mod_cast this
      have hnd : ((n - k : ℕ) : ℝ) = (n:ℝ) - k := by
        rw [Nat.cast_sub hk]
      have hleft : clamp (psi φ t - k) = 1 := by
        rw [hpsi]
        have hge : (1:ℝ) ≤ (n:ℝ) + Phi φ (t - n) - k := by
          have := Phi_nonneg hφ hu0; linarith
        exact clamp_of_one_le hge
      have hright : Phi φ (t - k) = 1 := by
        refine Phi_eq_one_of_one_le hφ ?_
        have ht' : t - k = (t - n) + ((n - k : ℕ) : ℝ) := by rw [hnd]; ring
        rw [ht']; linarith
      rw [hleft, hright]
    · -- k = n
      have hleft : clamp (psi φ t - k) = Phi φ (t - n) := by
        rw [hpsi]
        have : (n:ℝ) + Phi φ (t - n) - k = Phi φ (t - n) := by rw [← heq]; ring
        rw [this]
        exact clamp_of_mem (Phi_nonneg hφ hu0) (Phi_le_one hφ hu0)
      have hright : Phi φ (t - k) = Phi φ (t - n) := by rw [← heq]
      rw [hleft, hright]
  · -- k > n
    have hkn : (n:ℝ) + 1 ≤ k := by
      have hnk : n < k := Nat.lt_of_not_le hk
      have : n + 1 ≤ k := hnk
      exact_mod_cast this
    have hleft : clamp (psi φ t - k) = 0 := by
      rw [hpsi]
      refine clamp_of_nonpos ?_
      have := Phi_lt_one hφ hu0 hu1; linarith
    have hright : Phi φ (t - k) = 0 := by
      refine Phi_eq_zero_of_nonpos hφ ?_
      have := Phi_lt_one hφ hu0 hu1; linarith
    rw [hleft, hright]

/-- `ψ` does not change the block count: `⌈ψ S / T⌉ = ⌈S / T⌉`. -/
lemma ceil_psi_div (hφ : IsPulseShape φ) (T : ℕ) (hT : 1 ≤ T) {S : ℝ} (hS : 0 ≤ S) :
    ⌈psi φ S / T⌉₊ = ⌈S / T⌉₊ := by
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have hTne : (T:ℝ) ≠ 0 := ne_of_gt hTpos
  set k := ⌈S / T⌉₊ with hk
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have hS0 : S = 0 := by
      have hle : S / T ≤ 0 := by
        have := (Nat.ceil_le (a := S / T) (n := 0)).mp (by omega)
        simpa using this
      have hnn : 0 ≤ S / T := div_nonneg hS hTpos.le
      have hzero : S / T = 0 := le_antisymm hle hnn
      rcases div_eq_zero_iff.mp hzero with h | h
      · exact h
      · exact absurd h hTne
    subst hS0
    simp [psi_zero, hk0]
  · have hiff := (Nat.ceil_eq_iff (a := S / T) (n := k) (by omega)).mp hk
    obtain ⟨hlow, hupp⟩ := hiff
    have hkc : ((k - 1 : ℕ) : ℝ) = (k:ℝ) - 1 := by
      rw [Nat.cast_sub hkpos]; norm_num
    have hlow1 : ((k:ℝ) - 1) < S / T := by rw [← hkc]; exact hlow
    have hlow' : ((k : ℝ) - 1) * T < S := by
      have h2 := mul_lt_mul_of_pos_right hlow1 hTpos
      rwa [div_mul_cancel₀ S hTne] at h2
    have hupp' : S ≤ (k:ℝ) * T := by
      have h2 := mul_le_mul_of_nonneg_right hupp hTpos.le
      rwa [div_mul_cancel₀ S hTne] at h2
    have hn_le : (⌊S⌋₊ : ℝ) ≤ (k:ℝ) * T := le_trans (Nat.floor_le hS) hupp'
    have hn_ge : ((k:ℝ) - 1) * T ≤ (⌊S⌋₊ : ℝ) := by
      have hint : (((k - 1 : ℕ) * T : ℕ) : ℝ) ≤ S := by
        rw [Nat.cast_mul, hkc]; exact hlow'.le
      have hnat : (k - 1) * T ≤ ⌊S⌋₊ := Nat.le_floor hint
      calc ((k:ℝ) - 1) * T = (((k - 1 : ℕ) * T : ℕ) : ℝ) := by rw [Nat.cast_mul, hkc]
        _ ≤ (⌊S⌋₊ : ℝ) := by exact_mod_cast hnat
    have hpsi_le : psi φ S ≤ (k:ℝ) * T := by
      have hlt : psi φ S < (⌊S⌋₊ : ℝ) + 1 := psi_lt_floor_add_one hφ hS
      rcases lt_or_eq_of_le hn_le with hcase | hcase
      · have hnat : ⌊S⌋₊ < k * T := by exact_mod_cast hcase
        have hsucc : (⌊S⌋₊ : ℝ) + 1 ≤ (k:ℝ) * T := by
          have h2 : ⌊S⌋₊ + 1 ≤ k * T := Nat.succ_le_of_lt hnat
          exact_mod_cast h2
        linarith
      · have hSe : S = ((k * T : ℕ) : ℝ) := by
          rw [Nat.cast_mul, ← hcase]
          exact le_antisymm (by rw [hcase]; exact hupp') (Nat.floor_le hS)
        rw [hSe, psi_nat, Nat.cast_mul]
    have hfr : 0 ≤ S - ⌊S⌋₊ := by have := Nat.floor_le hS; linarith
    have hpsi_gt : ((k:ℝ) - 1) * T < psi φ S := by
      have h2 : (⌊S⌋₊ : ℝ) ≤ psi φ S := psi_floor_le hφ hS
      rcases lt_or_eq_of_le hn_ge with hcase | hcase
      · linarith
      · have hne : S - (⌊S⌋₊ : ℝ) ≠ 0 := by
          intro hSe
          rw [sub_eq_zero] at hSe
          rw [hSe, ← hcase] at hlow'
          linarith
        have hfrac_pos : 0 < S - ⌊S⌋₊ := lt_of_le_of_ne hfr (Ne.symm hne)
        have hPhi : 0 < Phi φ (S - ⌊S⌋₊) := Phi_pos hφ hfrac_pos
        have hpsi : psi φ S = (⌊S⌋₊ : ℝ) + Phi φ (S - ⌊S⌋₊) := rfl
        have hstep : (⌊S⌋₊ : ℝ) < psi φ S := by rw [hpsi]; linarith
        linarith
    refine (Nat.ceil_eq_iff (a := psi φ S / T) (n := k) (by omega)).mpr ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hTpos, hkc]
      exact hpsi_gt
    · rw [div_le_iff₀ hTpos]
      exact hpsi_le

end pulse

end

end L22
end SqueezeSense


open MeasureTheory ProbabilityTheory Filter Topology
open scoped Interval

namespace SqueezeSense
namespace L22

noncomputable section

variable {φ : ℝ → ℝ}

/-- Adjacent-interval subtraction for integrals. -/
lemma integral_sub_adjacent {f : ℝ → ℝ} {μ : Measure ℝ} {a b c : ℝ}
    (h1 : IntervalIntegrable f μ a b) (h2 : IntervalIntegrable f μ b c) :
    ∫ x in b..c, f x ∂μ = (∫ x in a..c, f x ∂μ) - (∫ x in a..b, f x ∂μ) := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have h' : (∫ x in a..c, f x ∂μ) = (∫ x in b..c, f x ∂μ) + (∫ x in a..b, f x ∂μ) := by
    rw [add_comm]
    exact hadd.symm
  rw [h', add_sub_cancel_right]

/-! ### Integrability of the two signals -/

lemma measurable_stepSig (m : ℕ → ℝ) : Measurable (stepSig m) := by
  unfold stepSig
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact (measurable_of_countable m).comp Nat.measurable_floor

lemma intervalIntegrable_stepSig (m : ℕ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (stepSig m) volume a b := by
  rw [intervalIntegrable_iff]
  have hfin : volume (Set.uIoc a b) < ⊤ := by
    have h1 : volume (Set.uIoc a b) ≤ volume (Set.uIcc a b) := measure_mono Set.uIoc_subset_uIcc
    have h2 : volume (Set.uIcc a b) < ⊤ := by
      rw [Set.uIcc, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt h1 h2
  refine IntegrableOn.of_bound hfin (measurable_stepSig m).aestronglyMeasurable
    (∑ k ∈ Finset.range (⌊b⌋₊ + 1), |m k|) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
  rw [Set.mem_uIoc] at hs
  have hs0 : 0 ≤ s := by
    rcases hs with ⟨h1, -⟩ | ⟨h1, -⟩
    · linarith
    · linarith
  have hsb : ⌊s⌋₊ ≤ ⌊b⌋₊ := by
    refine Nat.floor_mono ?_
    rcases hs with ⟨-, h2⟩ | ⟨-, h2⟩
    · linarith
    · linarith
  have hval : stepSig m s = m ⌊s⌋₊ := by simp [stepSig, hs0]
  rw [hval, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun k => |m k|) (fun i _ => abs_nonneg (m i))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hsb))

/-- On `[a,b] ⊆ [0,∞)` the pulsed signal is a finite sum of shifted pulse shapes. -/
lemma pulsed_ae (hφ : IsPulseShape φ) (m : ℕ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ᵐ x : ℝ, x ∈ Set.uIoc a b →
      pulsedSig φ m x = ∑ k ∈ Finset.range (⌊b⌋₊ + 1), m k * φ (x - k) := by
  have hblt : b < (⌊b⌋₊ : ℝ) + 1 := by have := Nat.lt_floor_add_one b; linarith
  filter_upwards with x hx
  rw [Set.mem_uIoc] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [pulsedSig]
    refine tsum_eq_sum ?_
    intro j hj
    have hjn : ⌊b⌋₊ < j := by simpa using hj
    have hj1 : (⌊b⌋₊ : ℝ) + 1 ≤ (j:ℝ) := by exact_mod_cast hjn
    have hneg : x - (j:ℝ) < 0 := by linarith
    rw [phi_zero_of_lt_zero hφ hneg, mul_zero]
  · exfalso; linarith

lemma intervalIntegrable_pulsed (hφ : IsPulseShape φ) (m : ℕ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (pulsedSig φ m) volume a b := by
  have hsum : Continuous fun x : ℝ => ∑ k ∈ Finset.range (⌊b⌋₊ + 1), m k * φ (x - k) := by
    refine continuous_finset_sum _ ?_
    intro k _
    exact continuous_const.mul (hφ.1.comp (continuous_id.sub continuous_const))
  refine (intervalIntegrable_congr_ae ?_).mpr (hsum.intervalIntegrable a b)
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  exact pulsed_ae hφ m ha hab

/-! ### The primitive of the step signal -/

lemma intStep_range (m : ℕ → ℝ) :
    ∀ (n : ℕ) (t : ℝ), ((n:ℝ) ≤ t) → (t ≤ (n:ℝ) + 1) →
      ∫ x in (0:ℝ)..t, stepSig m x = (∑ k ∈ Finset.range n, m k) + m n * (t - n) := by
  intro n
  induction n with
  | zero =>
    intro t h0 h1
    have hcast : (((0:ℕ)) : ℝ) = (0:ℝ) := by norm_num
    rw [hcast] at h0 h1
    have hne : ∀ᵐ s : ℝ, s ≠ (1:ℝ) := by
      rw [MeasureTheory.ae_iff]
      simp
    have hEq : ∀ᵐ s : ℝ, s ∈ Set.uIoc (0:ℝ) t → stepSig m s = m 0 := by
      filter_upwards [hne] with s hsne hs
      rw [Set.mem_uIoc] at hs
      rcases hs with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · have hs0 : 0 ≤ s := by linarith
        have hs1 : s < 1 := by
          rcases lt_or_eq_of_le (by linarith : s ≤ 1) with h | h
          · exact h
          · exact absurd h hsne
        have hfl : ⌊s⌋₊ = 0 := by
          rw [Nat.floor_eq_iff hs0]
          constructor <;> norm_num <;> linarith
        simp only [stepSig, if_pos hs0, hfl]
      · exfalso; linarith
    rw [intervalIntegral.integral_congr_ae hEq, intervalIntegral.integral_const, smul_eq_mul]
    simp only [Finset.sum_range_zero, Nat.cast_zero]
    ring
  | succ n ih =>
    intro t h0 h1
    have hcast : (((n+1:ℕ)) : ℝ) = (n:ℝ) + 1 := by push_cast; ring
    rw [hcast] at h0 h1
    have hI1 : IntervalIntegrable (stepSig m) volume (0:ℝ) ((n:ℝ)+1) :=
      intervalIntegrable_stepSig m le_rfl (by linarith)
    have hI2 : IntervalIntegrable (stepSig m) volume ((n:ℝ)+1) t :=
      intervalIntegrable_stepSig m (by linarith) (by linarith)
    have hadd := integral_sub_adjacent hI1 hI2
    have hbase := ih ((n:ℝ)+1) (by linarith) le_rfl
    have hne : ∀ᵐ s : ℝ, s ≠ ((n:ℝ) + 2) := by
      rw [MeasureTheory.ae_iff]
      simp
    have hpiece : ∫ x in ((n:ℝ)+1)..t, stepSig m x = m (n+1) * (t - ((n:ℝ)+1)) := by
      have hEq : ∀ᵐ s : ℝ, s ∈ Set.uIoc ((n:ℝ)+1) t → stepSig m s = m (n+1) := by
        filter_upwards [hne] with s hsne hs
        rw [Set.mem_uIoc] at hs
        rcases hs with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · have hs0 : 0 ≤ s := by linarith
          have hsle : s ≤ (n:ℝ) + 2 := by linarith
          have hslt : s < (n:ℝ) + 2 := lt_of_le_of_ne hsle hsne
          have hfl : ⌊s⌋₊ = n + 1 := by
            rw [Nat.floor_eq_iff hs0]
            constructor <;> push_cast <;> linarith
          simp only [stepSig, if_pos hs0, hfl]
        · exfalso; linarith
      rw [intervalIntegral.integral_congr_ae hEq, intervalIntegral.integral_const, smul_eq_mul,
        mul_comm]
    have hsum : (∑ k ∈ Finset.range (n+1), m k) = (∑ k ∈ Finset.range n, m k) + m n :=
      Finset.sum_range_succ m n
    have key : (∫ x in (0:ℝ)..t, stepSig m x)
        = (∫ x in ((n:ℝ)+1)..t, stepSig m x) + (∫ x in (0:ℝ)..((n:ℝ)+1), stepSig m x) := by
      rw [hadd, sub_add_cancel]
    rw [key, hpiece, hbase, hsum]
    push_cast
    ring

/-- The primitive of the step signal at time `t`, in half-open form. -/
lemma intStep (m : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (0:ℝ)..t, stepSig m x = (∑ k ∈ Finset.range ⌊t⌋₊, m k) + m ⌊t⌋₊ * (t - ⌊t⌋₊) :=
  intStep_range m ⌊t⌋₊ t (Nat.floor_le ht) (by have := Nat.lt_floor_add_one t; linarith)

/-- `∫_{-k}^{u} φ = Φ u`. -/
lemma integral_neg_nat_to (hφ : IsPulseShape φ) (k : ℕ) (u : ℝ) :
    ∫ x in (-(k:ℝ))..u, φ x = Phi φ u := by
  have hint1 : IntervalIntegrable φ volume (-(k:ℝ)) 0 := hφ.1.intervalIntegrable _ _
  have hint2 : IntervalIntegrable φ volume (0:ℝ) u := hφ.1.intervalIntegrable _ _
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hz : ∫ x in (-(k:ℝ))..0, φ x = 0 := by
    have hEq : Set.EqOn φ (fun _ => (0:ℝ)) (Set.uIcc (-(k:ℝ)) 0) := by
      intro s hs
      rw [Set.mem_uIcc] at hs
      have hs0 : s ≤ 0 := by
        rcases hs with ⟨-, h2⟩ | ⟨h2, h3⟩
        · exact h2
        · have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
          linarith
      exact phi_zero_of_le_zero hφ hs0
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_zero]
  have hgoal : ∫ x in (-(k:ℝ))..u, φ x = ∫ x in (0:ℝ)..u, φ x := by
    rw [← hadd, hz, zero_add]
  rw [hgoal]
  rfl

/-- The primitive of the pulsed signal. -/
lemma intPulsed (hφ : IsPulseShape φ) (m : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (0:ℝ)..t, pulsedSig φ m x =
      ∑ k ∈ Finset.range (⌊t⌋₊ + 1), m k * Phi φ (t - k) := by
  rw [intervalIntegral.integral_congr_ae (pulsed_ae hφ m le_rfl ht)]
  have hsumint : ∫ x in (0:ℝ)..t, (∑ k ∈ Finset.range (⌊t⌋₊+1), m k * φ (x - k))
      = ∑ k ∈ Finset.range (⌊t⌋₊+1), ∫ x in (0:ℝ)..t, m k * φ (x - k) :=
    intervalIntegral.integral_finsetSum
      (fun k _ => ((hφ.1.comp (continuous_id.sub continuous_const)).const_mul (m k)).intervalIntegrable _ _)
  rw [hsumint]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right]
  have hterm : ∫ x in ((0:ℝ) - (k:ℝ))..(t - (k:ℝ)), φ x = Phi φ (t - (k:ℝ)) := by
    rw [show (0:ℝ) - (k:ℝ) = -(k:ℝ) by ring]
    exact integral_neg_nat_to hφ k (t - (k:ℝ))
  rw [hterm]

/-- The step-signal and pulsed-signal primitives agree after straightening. -/
lemma cum_step_eq_cum_pulsed (hφ : IsPulseShape φ) (m : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (0:ℝ)..psi φ t, stepSig m x = ∫ x in (0:ℝ)..t, pulsedSig φ m x := by
  set n := ⌊t⌋₊ with hn
  have hψ0 : 0 ≤ psi φ t := psi_nonneg hφ ht
  have h1 : (⌊psi φ t⌋₊ : ℝ) ≤ psi φ t := Nat.floor_le hψ0
  have h2 : psi φ t ≤ (⌊psi φ t⌋₊ : ℝ) + 1 := by
    have := Nat.lt_floor_add_one (psi φ t); linarith
  rw [intStep_range m ⌊psi φ t⌋₊ (psi φ t) h1 h2, intPulsed hφ m ht, floor_psi hφ ht,
    psi_sub_floor hφ ht]
  have hsum : (∑ k ∈ Finset.range (n+1), m k * Phi φ (t - k))
      = (∑ k ∈ Finset.range n, m k) + m n * Phi φ (t - n) := by
    rw [Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Finset.mem_range] at hk
    have hkn : (k:ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
    have htn : (n:ℝ) ≤ t := by
      have h := Nat.floor_le ht; simp only [← hn] at h; exact h
    have h1' : (1:ℝ) ≤ t - k := by linarith
    rw [Phi_eq_one_of_one_le hφ h1', mul_one]
  rw [hsum]

/-- **The straightening identity**: for `0 ≤ a ≤ b` the step-signal integral over the
straightened interval equals the pulsed-signal integral over the original interval. -/
theorem integral_step_eq_pulsed (hφ : IsPulseShape φ) (m : ℕ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ x in psi φ a..psi φ b, stepSig m x = ∫ x in a..b, pulsedSig φ m x := by
  have hb0 : 0 ≤ b := le_trans ha hab
  have hpa : 0 ≤ psi φ a := psi_nonneg hφ ha
  have hpab : psi φ a ≤ psi φ b := psi_mono hφ ha hab
  rw [integral_sub_adjacent (intervalIntegrable_stepSig m le_rfl hpa)
      (intervalIntegrable_stepSig m hpa hpab),
    integral_sub_adjacent (intervalIntegrable_pulsed hφ m le_rfl ha)
      (intervalIntegrable_pulsed hφ m ha hab),
    cum_step_eq_cum_pulsed hφ m hb0, cum_step_eq_cum_pulsed hφ m ha]

end

end L22
end SqueezeSense


open MeasureTheory ProbabilityTheory Filter Topology
open scoped Interval

namespace SqueezeSense
namespace L22

noncomputable section

variable {φ : ℝ → ℝ} {α : Type}

/-! ### Reparametrising experiments by `ψ` -/

/-- The reparametrised control: its offset `t` becomes `ψ (t0 + t) - ψ t0`. -/
noncomputable def Ctrl.reparam (φ : ℝ → ℝ) (c : Ctrl) (t0 : ℝ) : Ctrl :=
  ⟨psi φ (t0 + c.time) - psi φ t0, c.angle, c.disp⟩

/-- The reparametrised experiment started at absolute time `t0`. -/
noncomputable def GaussExp.reparam (φ : ℝ → ℝ) (e : GaussExp) (t0 : ℝ) : GaussExp where
  dur := psi φ (t0 + e.dur) - psi φ t0
  mean0 := e.mean0
  nu := e.nu
  theta := e.theta
  sq := e.sq
  ctrls := e.ctrls.map (fun c => Ctrl.reparam φ c t0)
  meas := e.meas

@[simp] lemma GaussExp.reparam_dur (e : GaussExp) (t0 : ℝ) :
    (GaussExp.reparam φ e t0).dur = psi φ (t0 + e.dur) - psi φ t0 := rfl

@[simp] lemma GaussExp.reparam_ctrls (e : GaussExp) (t0 : ℝ) :
    (GaussExp.reparam φ e t0).ctrls = e.ctrls.map (fun c => Ctrl.reparam φ c t0) := rfl

@[simp] lemma GaussExp.reparam_meas (e : GaussExp) (t0 : ℝ) :
    (GaussExp.reparam φ e t0).meas = e.meas := rfl

@[simp] lemma GaussExp.reparam_mean0 (e : GaussExp) (t0 : ℝ) :
    (GaussExp.reparam φ e t0).mean0 = e.mean0 := rfl

@[simp] lemma GaussExp.reparam_theta (e : GaussExp) (t0 : ℝ) :
    (GaussExp.reparam φ e t0).theta = e.theta := rfl

@[simp] lemma GaussExp.reparam_nu (e : GaussExp) (t0 : ℝ) :
    (GaussExp.reparam φ e t0).nu = e.nu := rfl

@[simp] lemma GaussExp.reparam_sq (e : GaussExp) (t0 : ℝ) :
    (GaussExp.reparam φ e t0).sq = e.sq := rfl

@[simp] lemma Ctrl.reparam_time (c : Ctrl) (t0 : ℝ) :
    (Ctrl.reparam φ c t0).time = psi φ (t0 + c.time) - psi φ t0 := rfl

@[simp] lemma Ctrl.reparam_angle (c : Ctrl) (t0 : ℝ) :
    (Ctrl.reparam φ c t0).angle = c.angle := rfl

@[simp] lemma Ctrl.reparam_disp (c : Ctrl) (t0 : ℝ) :
    (Ctrl.reparam φ c t0).disp = c.disp := rfl

/-- The accumulated time of the evolution is non-negative. -/
lemma evolveAux_fst_nonneg {f : ℝ → ℝ} {t0 : ℝ} :
    ∀ (cs : List Ctrl) (prev : ℝ) (μ : Fin 2 → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ c ∈ cs, 0 ≤ c.time) → 0 ≤ prev →
        0 ≤ (GaussExp.evolveAux f t0 cs prev μ R).1 := by
  intro cs
  induction cs with
  | nil => intro prev μ R _ h; exact h
  | cons c cs ih =>
    intro prev μ R hcs hprev
    have hc0 : 0 ≤ c.time := hcs c List.mem_cons_self
    exact ih c.time _ _ (fun d hd => hcs d (List.mem_cons_of_mem c hd)) hc0

/-- The accumulated time never exceeds the total duration. -/
lemma evolveAux_fst_le {f : ℝ → ℝ} {t0 dur : ℝ} :
    ∀ (cs : List Ctrl) (prev : ℝ) (μ : Fin 2 → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ c ∈ cs, c.time ≤ dur) → prev ≤ dur →
        (GaussExp.evolveAux f t0 cs prev μ R).1 ≤ dur := by
  intro cs
  induction cs with
  | nil => intro prev μ R _ h; exact h
  | cons c cs ih =>
    intro prev μ R hcs hprev
    have hcd : c.time ≤ dur := hcs c List.mem_cons_self
    exact ih c.time _ _ (fun d hd => hcs d (List.mem_cons_of_mem c hd)) hcd

/-- Reparametrisation preserves the chronological ordering of controls. -/
lemma pairwise_reparam (hφ : IsPulseShape φ) {t0 : ℝ} (ht0 : 0 ≤ t0) {cs : List Ctrl}
    (hpw : cs.Pairwise (fun a b => a.time ≤ b.time)) (h0 : ∀ c ∈ cs, 0 ≤ c.time) :
    (cs.map (fun c => Ctrl.reparam φ c t0)).Pairwise (fun a b => a.time ≤ b.time) := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    have hc0 : 0 ≤ c.time := h0 c List.mem_cons_self
    have hrest0 : ∀ d ∈ rest, 0 ≤ d.time := fun d hd => h0 d (List.mem_cons_of_mem c hd)
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih htail hrest0⟩
    intro b hb
    simp only [List.mem_map] at hb
    obtain ⟨b0, hb0, rfl⟩ := hb
    have hcb : c.time ≤ b0.time := hhead b0 hb0
    have hb00 : 0 ≤ b0.time := hrest0 b0 hb0
    simp only [Ctrl.reparam_time]
    have h1 : psi φ (t0 + c.time) ≤ psi φ (t0 + b0.time) :=
      psi_mono hφ (by linarith) (by linarith)
    linarith

/-- The evolution of the phase-space state is unchanged by the reparametrisation, because the
straightening identity keeps every displacement integral. -/
lemma evolveAux_reparam (hφ : IsPulseShape φ) (m : ℕ → ℝ) {t0 : ℝ} (ht0 : 0 ≤ t0) :
    ∀ (cs : List Ctrl) (prev : ℝ) (μ : Fin 2 → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ c ∈ cs, 0 ≤ c.time) → (∀ c ∈ cs, prev ≤ c.time) →
      cs.Pairwise (fun a b => a.time ≤ b.time) → 0 ≤ prev →
        ((GaussExp.evolveAux (stepSig m) (psi φ t0)
            (cs.map (fun c => Ctrl.reparam φ c t0)) (psi φ (t0 + prev) - psi φ t0) μ R).1
          = psi φ (t0 + (GaussExp.evolveAux (pulsedSig φ m) t0 cs prev μ R).1) - psi φ t0) ∧
        ((GaussExp.evolveAux (stepSig m) (psi φ t0)
            (cs.map (fun c => Ctrl.reparam φ c t0)) (psi φ (t0 + prev) - psi φ t0) μ R).2
          = (GaussExp.evolveAux (pulsedSig φ m) t0 cs prev μ R).2) := by
  intro cs
  induction cs with
  | nil =>
    intro prev μ R _ _ _ _
    exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    intro prev μ R hcs hle hpw hprev
    have hc0 : 0 ≤ c.time := hcs c List.mem_cons_self
    have hprevle : prev ≤ c.time := hle c List.mem_cons_self
    obtain ⟨hhead, htailpw⟩ := List.pairwise_cons.mp hpw
    have hcs' : ∀ d ∈ cs, 0 ≤ d.time := fun d hd => hcs d (List.mem_cons_of_mem c hd)
    have hprev' : 0 ≤ psi φ (t0 + prev) - psi φ t0 := by
      have h1 : psi φ t0 ≤ psi φ (t0 + prev) := psi_mono hφ ht0 (by linarith)
      linarith
    have hstart : psi φ t0 + (psi φ (t0 + prev) - psi φ t0) = psi φ (t0 + prev) := by ring
    have hend : psi φ t0 + (psi φ (t0 + c.time) - psi φ t0) = psi φ (t0 + c.time) := by ring
    have hint : (∫ x in (psi φ t0 + (psi φ (t0 + prev) - psi φ t0))..
            (psi φ t0 + (psi φ (t0 + c.time) - psi φ t0)), stepSig m x)
          = ∫ x in (t0 + prev)..(t0 + c.time), pulsedSig φ m x := by
      rw [hstart, hend]
      exact integral_step_eq_pulsed hφ m (by linarith) (by linarith)
    have hstate : (rot c.angle).mulVec (μ + ![∫ x in (psi φ t0 + (psi φ (t0 + prev) - psi φ t0))..
            (psi φ t0 + (psi φ (t0 + c.time) - psi φ t0)), stepSig m x, 0]) + c.disp
          = (rot c.angle).mulVec (μ + ![∫ x in (t0 + prev)..(t0 + c.time), pulsedSig φ m x, 0])
            + c.disp := by
      rw [hint]
    rw [List.map_cons, GaussExp.evolveAux, GaussExp.evolveAux]
    simp only [Ctrl.reparam_time, Ctrl.reparam_angle, Ctrl.reparam_disp, GaussExp.reparam_dur]
    rw [hstate]
    exact ih c.time _ _ hcs' hhead htailpw hc0

/-- The final first moment is unchanged. -/
lemma outMean_reparam (hφ : IsPulseShape φ) (m : ℕ → ℝ) {t0 : ℝ} (ht0 : 0 ≤ t0)
    (e : GaussExp) (hd0 : 0 < e.dur) (hctrl : ∀ c ∈ e.ctrls, 0 ≤ c.time)
    (hdur : ∀ c ∈ e.ctrls, c.time ≤ e.dur)
    (hpw : e.ctrls.Pairwise (fun a b => a.time ≤ b.time)) :
    GaussExp.outMean (GaussExp.reparam φ e t0) (psi φ t0) (stepSig m)
      = GaussExp.outMean e t0 (pulsedSig φ m) := by
  obtain ⟨h1, h2⟩ := evolveAux_reparam (φ := φ) hφ m ht0 e.ctrls 0 e.mean0 1
    hctrl hctrl hpw le_rfl
  have hzero : psi φ (t0 + 0) - psi φ t0 = 0 := by ring
  rw [hzero] at h1 h2
  simp only [GaussExp.outMean, GaussExp.reparam_dur, GaussExp.reparam_ctrls,
    GaussExp.reparam_mean0, GaussExp.reparam_nu, GaussExp.reparam_theta,
    GaussExp.reparam_sq]
  rw [h1, h2]
  set r1 := (GaussExp.evolveAux (pulsedSig φ m) t0 e.ctrls 0 e.mean0 1).1 with hr1
  have hr1nn : 0 ≤ r1 := evolveAux_fst_nonneg e.ctrls 0 e.mean0 1 hctrl le_rfl
  have hr1le : r1 ≤ e.dur := evolveAux_fst_le e.ctrls 0 e.mean0 1 hdur (le_of_lt hd0)
  have hstart : psi φ t0 + (psi φ (t0 + r1) - psi φ t0) = psi φ (t0 + r1) := by ring
  have hend : psi φ t0 + (psi φ (t0 + e.dur) - psi φ t0) = psi φ (t0 + e.dur) := by ring
  have hint : (∫ x in (psi φ t0 + (psi φ (t0 + r1) - psi φ t0))..
        (psi φ t0 + (psi φ (t0 + e.dur) - psi φ t0)), stepSig m x)
      = ∫ x in (t0 + r1)..(t0 + e.dur), pulsedSig φ m x := by
    rw [hstart, hend]
    exact integral_step_eq_pulsed hφ m (by linarith) (by linarith)
  rw [hint]

/-- The covariance matrix is unchanged. -/
lemma outCov_reparam (hφ : IsPulseShape φ) (m : ℕ → ℝ) {t0 : ℝ} (ht0 : 0 ≤ t0)
    (e : GaussExp) (hctrl : ∀ c ∈ e.ctrls, 0 ≤ c.time)
    (hpw : e.ctrls.Pairwise (fun a b => a.time ≤ b.time)) :
    GaussExp.outCov (GaussExp.reparam φ e t0) (psi φ t0) (stepSig m)
      = GaussExp.outCov e t0 (pulsedSig φ m) := by
  obtain ⟨-, h2⟩ := evolveAux_reparam (φ := φ) hφ m ht0 e.ctrls 0 e.mean0 1
    hctrl hctrl hpw le_rfl
  have hzero : psi φ (t0 + 0) - psi φ t0 = 0 := by ring
  rw [hzero] at h2
  have h2' : (GaussExp.evolveAux (stepSig m) (psi φ t0) (e.ctrls.map (fun c => Ctrl.reparam φ c t0))
      0 e.mean0 1).2.2
      = (GaussExp.evolveAux (pulsedSig φ m) t0 e.ctrls 0 e.mean0 1).2.2 := by
    rw [h2]
  simp only [GaussExp.outCov, GaussExp.reparam_ctrls, GaussExp.reparam_mean0,
    GaussExp.reparam_nu, GaussExp.reparam_theta, GaussExp.reparam_sq]
  rw [h2']

/-- The outcome law of a reparametrised experiment, under the step signal, equals the outcome law
of the original experiment under the pulsed signal. -/
lemma outcome_reparam (hφ : IsPulseShape φ) (m : ℕ → ℝ) {t0 z : ℝ} (ht0 : 0 ≤ t0)
    (e : GaussExp) (he : e.ValidSq z) :
    GaussExp.outcome (GaussExp.reparam φ e t0) (psi φ t0) (stepSig m)
      = GaussExp.outcome e t0 (pulsedSig φ m) := by
  have hctrl : ∀ c ∈ e.ctrls, 0 ≤ c.time := fun c hc => (he.2.2.2.2.1 c hc).1
  have hpw : e.ctrls.Pairwise (fun a b => a.time ≤ b.time) := he.2.2.2.2.2.1
  have hdur : ∀ c ∈ e.ctrls, c.time ≤ e.dur := fun c hc => (he.2.2.2.2.1 c hc).2
  have hd0 : 0 < e.dur := he.1
  have hm := outMean_reparam (φ := φ) hφ m ht0 e hd0 hctrl hdur hpw
  have hc := outCov_reparam (φ := φ) hφ m ht0 e hctrl hpw
  obtain ⟨dur, mean0, nu, theta, sq, ctrls, meas⟩ := e
  simp only [GaussExp.reparam] at hm hc ⊢
  cases meas with
  | seeded ν θ w =>
    simp only [GaussExp.outcome]
    rw [hm, hc]
  | homodyne θ =>
    simp only [GaussExp.outcome]
    rw [hm, hc]

/-- The tree reparametrisation. -/
noncomputable def mapAux (φ : ℝ → ℝ) : (t0 : ℝ) → GTree α → GTree α
  | _, .stop a => .stop a
  | t0, .coin next => .coin fun y => mapAux φ t0 (next y)
  | t0, .exp e next => .exp (GaussExp.reparam φ e t0) fun y => mapAux φ (t0 + e.dur) (next y)

/-- The success functional is unchanged by the reparametrisation. -/
theorem acc_mapAux (hφ : IsPulseShape φ) (m : ℕ → ℝ) {z S : ℝ} :
    ∀ (G : GTree α) (t0 : ℝ), G.Valid z S t0 → 0 ≤ t0 →
      ∀ (g : α → ENNReal),
        (mapAux φ t0 G).acc (stepSig m) g (psi φ t0) = G.acc (pulsedSig φ m) g t0 := by
  intro G
  induction G with
  | stop a =>
    intro t0 _ _ g
    rfl
  | coin next ih =>
    intro t0 hV ht0 g
    have hcongr : ∀ y, (mapAux φ t0 (next y)).acc (stepSig m) g (psi φ t0)
        = (next y).acc (pulsedSig φ m) g t0 :=
      fun y => ih y t0 (hV y) ht0 g
    simp only [mapAux, GTree.acc]
    exact lintegral_congr hcongr
  | exp e next ih =>
    intro t0 hV ht0 g
    obtain ⟨hvalid, -, hnext⟩ := hV
    have hdur : psi φ t0 + (GaussExp.reparam φ e t0).dur = psi φ (t0 + e.dur) := by
      simp only [GaussExp.reparam]
      ring
    have hcongr : ∀ y, (mapAux φ (t0 + e.dur) (next y)).acc (stepSig m) g
          (psi φ t0 + (GaussExp.reparam φ e t0).dur)
        = (next y).acc (pulsedSig φ m) g (t0 + e.dur) := by
      intro y
      rw [hdur]
      exact ih y (t0 + e.dur) (hnext y) (by linarith [hvalid.1]) g
    simp only [mapAux, GTree.acc]
    rw [outcome_reparam hφ m ht0 e hvalid]
    exact lintegral_congr hcongr

/-- Reparametrised experiments remain admissible. -/
lemma validSq_reparam (hφ : IsPulseShape φ) {z t0 : ℝ} (ht0 : 0 ≤ t0) {e : GaussExp}
    (he : e.ValidSq z) : (GaussExp.reparam φ e t0).ValidSq z := by
  obtain ⟨hdur, hnu, hsq1, hsqz, hctrl, hpw, hmeas⟩ := he
  have ht0d : 0 ≤ t0 + e.dur := by linarith
  have hmono : psi φ t0 < psi φ (t0 + e.dur) := psi_lt_of_lt hφ ht0 (by linarith)
  refine ⟨by simp only [GaussExp.reparam]; linarith, hnu, hsq1, hsqz, ?_, ?_, ?_⟩
  · intro c hc
    simp only [GaussExp.reparam_ctrls, List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    have h1 : 0 ≤ c0.time := (hctrl c0 hc0).1
    have h2 : c0.time ≤ e.dur := (hctrl c0 hc0).2
    have ha : psi φ t0 ≤ psi φ (t0 + c0.time) := psi_mono hφ ht0 (by linarith)
    have hb : psi φ (t0 + c0.time) ≤ psi φ (t0 + e.dur) :=
      psi_mono hφ (by linarith) (by linarith)
    simp only [Ctrl.reparam_time, GaussExp.reparam_dur]
    constructor <;> linarith
  · -- pairwise monotonicity of the control offsets
    have hpw' : (e.ctrls.map (fun c => Ctrl.reparam φ c t0)).Pairwise
        (fun c d => c.time ≤ d.time) :=
      pairwise_reparam hφ ht0 hpw (fun c hc => (hctrl c hc).1)
    simpa using hpw'
  · exact hmeas

/-- The reparametrised tree is admissible with sensing time `ψ S`. -/
theorem valid_mapAux (hφ : IsPulseShape φ) {z S : ℝ} :
    ∀ (G : GTree α) (t0 : ℝ), G.Valid z S t0 → 0 ≤ t0 →
      (mapAux φ t0 G).Valid z (psi φ S) (psi φ t0) := by
  intro G
  induction G with
  | stop a =>
    intro t0 _ _
    exact trivial
  | coin next ih =>
    intro t0 hV ht0
    exact fun y => ih y t0 (hV y) ht0
  | exp e next ih =>
    intro t0 hV ht0
    obtain ⟨hvalid, hend, hnext⟩ := hV
    have ht0d : 0 ≤ t0 + e.dur := by linarith [hvalid.1]
    have h1 : psi φ t0 + (GaussExp.reparam φ e t0).dur = psi φ (t0 + e.dur) := by
      simp only [GaussExp.reparam]; ring
    refine ⟨validSq_reparam hφ ht0 hvalid, ?_, ?_⟩
    · rw [h1]
      exact psi_mono hφ ht0d hend
    · intro y
      rw [h1]
      exact ih y (t0 + e.dur) (hnext y) ht0d

/-- The bounded block count is unchanged for arbitrary sensing time. -/
lemma ceil_psi_div_all (hφ : IsPulseShape φ) (T : ℕ) (hT : 1 ≤ T) (S : ℝ) :
    ⌈psi φ S / T⌉₊ = ⌈S / T⌉₊ := by
  rcases le_or_lt' S 0 with hS | hS
  · have hfloor : ⌊S⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have hpsi0 : psi φ S = 0 := by
      simp only [psi, hfloor, Nat.cast_zero, zero_add, sub_zero]
      exact Phi_eq_zero_of_nonpos hφ hS
    rw [hpsi0]
    have hS0 : ⌈S / (T:ℝ)⌉₊ = 0 := by
      have h : ⌈S / (T:ℝ)⌉₊ ≤ 0 :=
        (Nat.ceil_le).mpr (by rw [Nat.cast_zero]; exact div_nonpos_of_nonpos_of_nonneg hS (Nat.cast_nonneg T))
      omega
    rw [hS0]
    simp
  · exact ceil_psi_div hφ T hT hS.le

/-- **Lemma 22, with the measurability conjunct isolated.**  For every Gaussian protocol `G` with
squeezing bounded by `z` and sensing time `S` for the pulsed signal of a pulse shape `φ`, the
reparametrised tree `mapAux φ 0 G` senses the piecewise-constant signal `f_step`, has sensing time
`ψ S` with `⌈ψ S / T⌉ = ⌈S / T⌉`, is admissible, and has exactly the same answer rewards in every
coefficient sequence.  It is `IsGaussProtocol` except for the measurable-adaptive-choice conjunct
`GTree.Meas`. -/
theorem lemma_22_reduction (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (φ : ℝ → ℝ)
    (hφ : IsPulseShape φ) {α : Type} (S : ℝ) (G : GTree α)
    (hG : IsGaussProtocol z S (pulsedSig φ) G) :
    (mapAux φ 0 G).Valid z (psi φ S) 0 ∧ ⌈psi φ S / T⌉₊ = ⌈S / T⌉₊ ∧
      (∀ (m : ℕ → ℝ) (g : α → ENNReal),
        (mapAux φ 0 G).acc (stepSig m) g 0 = G.acc (pulsedSig φ m) g 0) ∧
      (∀ g : α → ENNReal, Measurable fun m => (mapAux φ 0 G).acc (stepSig m) g 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := valid_mapAux (φ := φ) hφ G 0 hG.1 le_rfl
    rwa [psi_zero] at h
  · exact ceil_psi_div_all hφ T hT S
  · intro m g
    have h := acc_mapAux (φ := φ) hφ m G 0 hG.1 le_rfl g
    rwa [psi_zero] at h
  · intro g
    have hfun : (fun m => (mapAux φ 0 G).acc (stepSig m) g 0)
        = fun m => G.acc (pulsedSig φ m) g 0 := by
      funext m
      have h := acc_mapAux (φ := φ) hφ m G 0 hG.1 le_rfl g
      rwa [psi_zero] at h
    rw [hfun]
    exact hG.2.2 g

end

end L22
end SqueezeSense


open MeasureTheory ProbabilityTheory Filter Topology
open scoped Interval

namespace SqueezeSense
open L22

noncomputable section

/-!
# lemma_22: transport of `GTree.Meas` through the time-straightening reparametrisation

The `GTree.Meas` predicate constrains the acc functional at *every* time `t` and for *every*
signal `F : ℝ → ℝ`.  To transport it across `mapAux φ t0` we prove the **signal-composition
identity**

  `(mapAux φ t0 T).acc F g t = T.acc (fun y => F (ψ y + (t - ψ t0)) * jac y) g t0`

which holds for arbitrary trees, because the reparametrised experiment at time `t` sees the
signal `F` exactly as the original experiment at time `t0` sees the *straightened* signal
`y ↦ F (ψ y + c) · ψ'(y)`.  The analytic input is the change of variables
`∫_{ψ a}^{ψ b} F = ∫_a^b F (ψ y) · jac y` (`SubstId`).
-/

/-- The Jacobian of the straightening map `ψ`: the pulse shape folded into unit bins. -/
noncomputable def jac (φ : ℝ → ℝ) (s : ℝ) : ℝ := φ (s - ⌊s⌋₊)

/-- The straightened (warped) signal: what the original protocol must be fed so that the
reparametrised protocol started at time `t`, fed with `F`, produces the same laws. -/
noncomputable def warp (φ : ℝ → ℝ) (t t0 : ℝ) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  F (psi φ y + (t - psi φ t0)) * jac φ y

lemma jac_nonneg {φ : ℝ → ℝ} (hφ : IsPulseShape φ) (s : ℝ) : 0 ≤ jac φ s :=
  phi_nonneg hφ (s - ⌊s⌋₊)

lemma jac_zero_of_nonpos {φ : ℝ → ℝ} (hφ : IsPulseShape φ) {s : ℝ} (hs : s ≤ 0) :
    jac φ s = 0 := by
  have h : ⌊s⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
  rw [jac, h, Nat.cast_zero, sub_zero]
  exact phi_zero_of_le_zero hφ hs

lemma warp_add (φ : ℝ → ℝ) (F : ℝ → ℝ) {t t0 dur : ℝ} :
    warp φ (t + (psi φ (t0 + dur) - psi φ t0)) (t0 + dur) F = warp φ t t0 F := by
  funext y
  simp only [warp]
  ring_nf

/-- **The change of variables underlying Lemma 22.**  For a pulse shape `φ` and *every* function
`F : ℝ → ℝ`, integrating `F` over the straightened interval `[ψ a, ψ b]` is the same as
integrating the warped function `y ↦ F (ψ y) · jac y` over `[a, b]`. -/
def SubstId (φ : ℝ → ℝ) : Prop :=
  ∀ (F : ℝ → ℝ) (a b : ℝ), ∫ u in psi φ a..psi φ b, F u = ∫ y in a..b, F (psi φ y) * jac φ y

/-- The window identity used at every control and at the final measurement: the integral of `F`
over a reparametrised time window equals the integral of the warped signal over the original
window. -/
lemma window {φ : ℝ → ℝ} (hS : SubstId φ) (F : ℝ → ℝ) (t t0 a b : ℝ) :
    (∫ x in (t + (psi φ (t0 + a) - psi φ t0))..(t + (psi φ (t0 + b) - psi φ t0)), F x)
      = ∫ y in (t0 + a)..(t0 + b), warp φ t t0 F y := by
  have hc : ∀ u : ℝ, t + (psi φ (t0 + u) - psi φ t0) = psi φ (t0 + u) + (t - psi φ t0) := by
    intro u; ring
  simp only [hc]
  rw [← intervalIntegral.integral_comp_add_right (f := F)
    (a := psi φ (t0 + a)) (b := psi φ (t0 + b)) (d := t - psi φ t0)]
  rw [hS (fun u => F (u + (t - psi φ t0))) (t0 + a) (t0 + b)]
  exact intervalIntegral.integral_congr fun y _ => by rw [warp]

/-! ### Composition of the phase-space evolution -/

variable {φ : ℝ → ℝ} {α : Type}

/-- The evolution of the reparametrised experiment fed with `F` follows that of the original
experiment fed with the warped signal, time axis stretched by `ψ`. -/
lemma evolveAux_comp (hS : SubstId φ) (F : ℝ → ℝ) {t0 t : ℝ} :
    ∀ (cs : List Ctrl) (prev : ℝ) (μ : Fin 2 → ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
      ((GaussExp.evolveAux F t (cs.map (fun c => Ctrl.reparam φ c t0))
          (psi φ (t0 + prev) - psi φ t0) μ R).1
        = psi φ (t0 + (GaussExp.evolveAux (warp φ t t0 F) t0 cs prev μ R).1) - psi φ t0) ∧
      ((GaussExp.evolveAux F t (cs.map (fun c => Ctrl.reparam φ c t0))
          (psi φ (t0 + prev) - psi φ t0) μ R).2
        = (GaussExp.evolveAux (warp φ t t0 F) t0 cs prev μ R).2) := by
  intro cs
  induction cs with
  | nil => intro prev μ R; exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    intro prev μ R
    rw [List.map_cons, GaussExp.evolveAux, GaussExp.evolveAux]
    simp only [Ctrl.reparam_time, Ctrl.reparam_angle, Ctrl.reparam_disp]
    have hwin := window (φ := φ) hS F t t0 prev c.time
    have hstate : (rot c.angle).mulVec (μ + ![∫ x in (t + (psi φ (t0 + prev) - psi φ t0))..
            (t + (psi φ (t0 + c.time) - psi φ t0)), F x, 0]) + c.disp
        = (rot c.angle).mulVec (μ + ![∫ x in (t0 + prev)..(t0 + c.time),
            warp φ t t0 F x, 0]) + c.disp := by
      rw [hwin]
    rw [hstate]
    exact ih c.time _ _

/-- The first moment of the reparametrised experiment equals that of the original experiment
under the warped signal. -/
lemma outMean_map (hS : SubstId φ) (F : ℝ → ℝ) {t0 t : ℝ} (e : GaussExp) :
    GaussExp.outMean (GaussExp.reparam φ e t0) t F = GaussExp.outMean e t0 (warp φ t t0 F) := by
  obtain ⟨h1, h2⟩ := evolveAux_comp (φ := φ) hS F (t0 := t0) (t := t) e.ctrls 0 e.mean0 1
  have hzero : psi φ (t0 + 0) - psi φ t0 = 0 := by ring
  rw [hzero] at h1 h2
  simp only [GaussExp.outMean, GaussExp.reparam_dur, GaussExp.reparam_ctrls,
    GaussExp.reparam_mean0, GaussExp.reparam_nu, GaussExp.reparam_theta,
    GaussExp.reparam_sq]
  rw [h1, h2]
  set r1 := (GaussExp.evolveAux (warp φ t t0 F) t0 e.ctrls 0 e.mean0 1).1 with hr1
  have hwin := window (φ := φ) hS F t t0 r1 e.dur
  rw [hwin]

/-- The covariance matrix is signal-independent, so reparametrisation preserves it. -/
lemma outCov_map (hS : SubstId φ) (F : ℝ → ℝ) {t0 t : ℝ} (e : GaussExp) :
    GaussExp.outCov (GaussExp.reparam φ e t0) t F = GaussExp.outCov e t0 (warp φ t t0 F) := by
  obtain ⟨-, h2⟩ := evolveAux_comp (φ := φ) hS F (t0 := t0) (t := t) e.ctrls 0 e.mean0 1
  have hzero : psi φ (t0 + 0) - psi φ t0 = 0 := by ring
  rw [hzero] at h2
  simp only [GaussExp.outCov, GaussExp.reparam_ctrls, GaussExp.reparam_mean0,
    GaussExp.reparam_nu, GaussExp.reparam_theta, GaussExp.reparam_sq]
  rw [h2]

/-- **The outcome law of a reparametrised experiment.**  Started at time `t` under the signal `F`
it is exactly the original experiment started at time `t0` under the warped signal. -/
lemma outcome_map (hS : SubstId φ) (F : ℝ → ℝ) {t0 t : ℝ} (e : GaussExp) :
    GaussExp.outcome (GaussExp.reparam φ e t0) t F = GaussExp.outcome e t0 (warp φ t t0 F) := by
  have hm := outMean_map (φ := φ) (t0 := t0) (t := t) hS F e
  have hc := outCov_map (φ := φ) (t0 := t0) (t := t) hS F e
  obtain ⟨dur, mean0, nu, theta, sq, ctrls, meas⟩ := e
  simp only [GaussExp.reparam] at hm hc ⊢
  cases meas with
  | seeded ν θ w =>
    simp only [GaussExp.outcome]
    rw [hm, hc]
  | homodyne θ =>
    simp only [GaussExp.outcome]
    rw [hm, hc]

/-! ### The signal-composition identity for trees -/

/-- **The signal-composition identity.**  The reparametrised tree started at time `t` under `F`
has the same rewards as the original tree started at time `t0` under the warped signal
`y ↦ F (ψ y + (t - ψ t0)) · jac y`.  In particular the branch field of `GTree.Meas` transfers. -/
theorem acc_mapAux_signal (hS : SubstId φ) (F : ℝ → ℝ) :
    ∀ (G : GTree α) (t0 t : ℝ) (g : α → ENNReal),
      (mapAux φ t0 G).acc F g t = G.acc (warp φ t t0 F) g t0 := by
  intro G
  induction G with
  | stop a => intro t0 t g; rfl
  | coin next ih =>
    intro t0 t g
    exact lintegral_congr fun y => ih y t0 t g
  | exp e next ih =>
    intro t0 t g
    have hout := outcome_map (φ := φ) (t0 := t0) (t := t) hS F e
    simp only [mapAux, GTree.acc, GaussExp.reparam_dur]
    rw [hout]
    refine lintegral_congr fun y => ?_
    rw [← warp_add (φ := φ) (F := F) (t := t) (t0 := t0) (dur := e.dur)]
    exact ih y (t0 + e.dur) (t + (psi φ (t0 + e.dur) - psi φ t0)) g

/-! ### Transport of `GTree.Meas` -/

/-- **`GTree.Meas` is preserved by the time-straightening reparametrisation.**  This closes the
last open conjunct of `lemma_22`. -/
theorem meas_mapAux (hS : SubstId φ) (G : GTree α) :
    ∀ (t0 : ℝ), G.Meas → (mapAux φ t0 G).Meas := by
  induction G with
  | stop a => intro t0 _; exact GTree.Meas.stop a
  | coin next ih =>
    intro t0 hM
    cases hM with
    | coin _ h1 hbr =>
      refine GTree.Meas.coin _ (fun y => ih y t0 (h1 y)) (fun f g t => ?_)
      have hfun : (fun y => (mapAux φ t0 (next y)).acc f g t)
          = fun y => (next y).acc (warp φ t t0 f) g t0 :=
        funext fun y => acc_mapAux_signal hS f (next y) t0 t g
      rw [hfun]
      exact hbr (warp φ t t0 f) g t0
  | exp e next ih =>
    intro t0 hM
    cases hM with
    | exp _ _ h1 hbr =>
      refine GTree.Meas.exp _ _ (fun y => ih y (t0 + e.dur) (h1 y)) (fun f g t => ?_)
      have hfun : (fun y => (mapAux φ (t0 + e.dur) (next y)).acc f g t)
          = fun y => (next y).acc (warp φ t (t0 + e.dur) f) g (t0 + e.dur) :=
        funext fun y => acc_mapAux_signal hS f (next y) (t0 + e.dur) t g
      rw [hfun]
      exact hbr (warp φ t (t0 + e.dur) f) g (t0 + e.dur)

/-- `ψ` is differentiable everywhere with derivative the folded pulse `jac`.  This is the last
analytic input: `ψ` is the primitive of `jac` (a continuous, non-negative, compactly supported
function), so this is the fundamental theorem of calculus. -/
def PsiDeriv (φ : ℝ → ℝ) : Prop := ∀ x : ℝ, HasDerivAt (psi φ) (jac φ x) x

/-- The change of variables `SubstId` is a formal consequence of `ψ` having derivative `jac ≥ 0`
(the monotone change-of-variables formula, valid for *every* integrand). -/
theorem substId_of_psiDeriv {φ : ℝ → ℝ} (hφ : IsPulseShape φ) (hd : PsiDeriv φ) :
    SubstId φ := by
  intro F a b
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (f := psi φ) (f' := jac φ) (g := F)
    (a := a) (b := b)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
    (fun x _ => jac_nonneg hφ x)
  rw [← h]
  exact intervalIntegral.integral_congr fun x _ => by rw [smul_eq_mul, mul_comm, Function.comp_apply]

/-! ### Lemma 22 -/

/-- If the sensing time is already past, no experiment fits: the reward of a valid protocol is
independent of the signal. -/
theorem acc_signal_indep {z S t0 : ℝ} (f f' : ℝ → ℝ) (g : α → ENNReal) :
    ∀ (G : GTree α), G.Valid z S t0 → S ≤ t0 → G.acc f g t0 = G.acc f' g t0 := by
  intro G
  induction G with
  | stop a => intro _ _; rfl
  | coin next ih => intro hV h; exact lintegral_congr fun y => ih y (hV y) h
  | exp e next ih =>
    intro hV h
    obtain ⟨hvalid, hend, -⟩ := hV
    exact absurd hend (not_le.mpr (by linarith [hvalid.1, h]))

/-- Bridge between `Nat.ceil` (used in the proof) and `Int.ceil` (used in the statement). -/
lemma ceil_natCast_int {x : ℝ} (hx : 0 ≤ x) : (⌈x⌉ : ℤ) = (⌈x⌉₊ : ℤ) := by
  have h1 : ⌈x⌉.toNat = ⌈x⌉₊ := Int.ceil_toNat x
  have h2 : (0:ℤ) ≤ ⌈x⌉ := Int.ceil_nonneg hx
  rw [← h1, Int.toNat_of_nonneg h2]

/-- **Lemma 22** (reduction to piecewise-constant signals), with the change of variables
`SubstId` as the single analytic input. -/
theorem lemma_22_of_substId (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z)
    (φ : ℝ → ℝ) (hφ : IsPulseShape φ) (hS : SubstId φ) {α : Type} (S : ℝ) (G : GTree α)
    (hG : IsGaussProtocol z S (pulsedSig φ) G) :
    ∃ (S' : ℝ) (G' : GTree α), IsGaussProtocol z S' stepSig G' ∧
      ⌈S' / T⌉ = ⌈S / T⌉ ∧
      ∀ (m : ℕ → ℝ) (g : α → ENNReal), G'.acc (stepSig m) g 0 = G.acc (pulsedSig φ m) g 0 := by
  have hTpos : (0:ℝ) < (T:ℝ) := by exact_mod_cast hT
  rcases lt_or_ge S 0 with hSneg | hSge
  · refine ⟨S, G, ⟨hG.1, hG.2.1, ?_⟩, rfl, fun m g => ?_⟩
    · intro g
      have hfun : (fun m : ℕ → ℝ => G.acc (stepSig m) g 0)
          = fun _ => G.acc (fun _ => (0:ℝ)) g 0 :=
        funext fun m => acc_signal_indep (stepSig m) (fun _ => 0) g G hG.1 hSneg.le
      rw [hfun]
      exact measurable_const
    · exact acc_signal_indep (stepSig m) (pulsedSig φ m) g G hG.1 hSneg.le
  · obtain ⟨hV, hCeil, hAcc, hMeas⟩ :=
      lemma_22_reduction T hT z hz φ hφ S G hG
    refine ⟨psi φ S, mapAux φ 0 G, ⟨hV, meas_mapAux (φ := φ) hS G 0 hG.2.1, hMeas⟩,
      ?_, hAcc⟩
    have h1 : (0:ℝ) ≤ psi φ S / T :=
      div_nonneg (psi_nonneg hφ hSge) (Nat.cast_nonneg T)
    have h2 : (0:ℝ) ≤ S / T := div_nonneg hSge (Nat.cast_nonneg T)
    rw [ceil_natCast_int h1, ceil_natCast_int h2, hCeil]

/-- **Lemma 22** (reduction to piecewise-constant signals), with `ψ' = jac` as the single
analytic input. -/
theorem lemma_22_of_psiDeriv (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z)
    (φ : ℝ → ℝ) (hφ : IsPulseShape φ) (hd : PsiDeriv φ) {α : Type} (S : ℝ) (G : GTree α)
    (hG : IsGaussProtocol z S (pulsedSig φ) G) :
    ∃ (S' : ℝ) (G' : GTree α), IsGaussProtocol z S' stepSig G' ∧
      ⌈S' / T⌉ = ⌈S / T⌉ ∧
      ∀ (m : ℕ → ℝ) (g : α → ENNReal), G'.acc (stepSig m) g 0 = G.acc (pulsedSig φ m) g 0 :=
  lemma_22_of_substId T hT z hz φ hφ (substId_of_psiDeriv hφ hd) S G hG

end

end SqueezeSense


open MeasureTheory ProbabilityTheory Filter Topology
open scoped Interval

namespace SqueezeSense
open L22

noncomputable section

variable {φ : ℝ → ℝ}

/-- Derivative of the integral (FTC), for the continuous pulse shape. -/
lemma hasDerivAt_Phi (hφ : IsPulseShape φ) (u : ℝ) : HasDerivAt (fun s => Phi φ s) (φ u) u :=
  (hφ.1.integral_hasStrictDerivAt (0:ℝ) u).hasDerivAt

/-- `ψ` on a bin where the floor is known. -/
lemma psi_floor_formula {n : ℕ} {s : ℝ} (h : ⌊s⌋₊ = n) :
    psi φ s = (n:ℝ) + Phi φ (s - n) := by
  rw [psi, h]

/-- The shifted primitive `s ↦ n + Φ (s - n)` has derivative `φ (t - n)` at `t`. -/
lemma hasDerivAt_shifted (hφ : IsPulseShape φ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (n:ℝ) + Phi φ (s - n)) (φ (t - n)) t := by
  have h := (hasDerivAt_Phi hφ (t - n)).comp t ((hasDerivAt_id t).sub_const (n:ℝ))
  simpa using h.const_add ((n:ℝ))

/-- Helper: `Iic t ∪ Ioi t` is everything. -/
lemma Iic_union_Ioi (t : ℝ) : Set.Iic t ∪ Set.Ioi t = Set.univ := by
  ext s
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioi, Set.mem_univ, iff_true]
  exact le_or_lt' s t

/-- On `(-∞,1)` the straightening map is the primitive `Φ`. -/
lemma psi_eq_Phi_of_lt_one {s : ℝ} (hs : s < 1) : psi φ s = Phi φ s := by
  rw [psi_floor_formula (φ := φ) (n := 0) (Nat.floor_eq_zero.mpr hs)]
  simp

/-- If `ψ` agrees with the shifted primitive `y ↦ n + Φ (y - n)` near `t` inside `s`, then it has
the same one-sided derivative there. -/
lemma hasDerivWithinAt_psi_shift (hφ : IsPulseShape φ) {n : ℕ} {t d : ℝ} {s U : Set ℝ}
    (hU : U ∈ 𝓝[s] t) (hagree : ∀ y ∈ U, psi φ y = (n:ℝ) + Phi φ (y - n))
    (hxt : psi φ t = (n:ℝ) + Phi φ (t - n)) (hd : φ (t - n) = d) :
    HasDerivWithinAt (psi φ) d s t := by
  have hg : HasDerivAt (fun y : ℝ => (n:ℝ) + Phi φ (y - n)) d t :=
    (hasDerivAt_shifted (φ := φ) hφ n t).congr_deriv hd
  refine hg.hasDerivWithinAt.congr_of_eventuallyEq ?_ hxt
  filter_upwards [hU] with y hy
  exact hagree y hy

/-- **`ψ` is differentiable everywhere with derivative the folded pulse `jac`.** -/
theorem hasDerivAt_psi (hφ : IsPulseShape φ) (t : ℝ) : HasDerivAt (psi φ) (jac φ t) t := by
  rcases lt_or_ge t 0 with htneg | htge
  · -- t < 0 : ψ coincides with Φ near t and jac = φ there
    have hjac0 : jac φ t = φ t := by
      rw [jac]
      simp only [Nat.floor_eq_zero.mpr (by linarith : t < 1), Nat.cast_zero, sub_zero]
    rw [hjac0]
    refine (hasDerivAt_Phi hφ t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds htneg] with s hs
    exact psi_eq_Phi_of_lt_one (φ := φ) (lt_trans hs zero_lt_one)
  · set n : ℕ := ⌊t⌋₊ with hn
    have hnt : (n:ℝ) ≤ t := by rw [hn]; exact Nat.floor_le htge
    have hnt1 : t < (n:ℝ) + 1 := by rw [hn]; exact Nat.lt_floor_add_one t
    have hjacn : jac φ t = φ (t - n) := by simp only [jac, hn]
    have hfl : ⌊t⌋₊ = n := hn.symm
    -- the right derivative, always with the bin of `t`
    have hright : HasDerivWithinAt (psi φ) (jac φ t) (Set.Ioi t) t := by
      refine hasDerivWithinAt_psi_shift (φ := φ) hφ (n := n) (t := t) (d := jac φ t)
        (s := Set.Ioi t) (U := Set.Iio ((n:ℝ) + 1) ∩ Set.Ioi t) ?_ ?_ ?_ hjacn.symm
      · exact Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds hnt1)) self_mem_nhdsWithin
      · intro y hy
        obtain ⟨hy1, hy2⟩ := hy
        have hy0 : 0 ≤ y := le_trans htge hy2.le
        exact psi_floor_formula (φ := φ)
          ((Nat.floor_eq_iff hy0).mpr ⟨le_trans hnt hy2.le, hy1⟩)
      · exact psi_floor_formula (φ := φ) hfl
    have hleft : HasDerivWithinAt (psi φ) (jac φ t) (Set.Iic t) t := by
      rcases lt_or_eq_of_le hnt with hlt | heq
      · -- t is not an integer: same bin on the left
        refine hasDerivWithinAt_psi_shift (φ := φ) hφ (n := n) (t := t) (d := jac φ t)
          (s := Set.Iic t) (U := Set.Ioi (n:ℝ) ∩ Set.Iic t) ?_ ?_ ?_ hjacn.symm
        · exact Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hlt)) self_mem_nhdsWithin
        · intro y hy
          obtain ⟨hy1, hy2⟩ := hy
          have hy2' : y ≤ t := hy2
          have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg n) hy1.le
          exact psi_floor_formula (φ := φ)
            ((Nat.floor_eq_iff hy0).mpr ⟨hy1.le, lt_of_le_of_lt hy2' hnt1⟩)
        · exact psi_floor_formula (φ := φ) hfl
      · -- t is the integer `n`
        rcases n with _ | m
        · -- t = 0
          have ht0 : t = 0 := by rw [← heq]; simp
          subst ht0
          have hja : jac φ (0:ℝ) = φ ((0:ℝ) - ((0:ℕ):ℝ)) := by
            rw [jac]; simp
          refine hasDerivWithinAt_psi_shift (φ := φ) hφ (n := 0) (t := 0) (d := jac φ (0:ℝ))
            (s := Set.Iic (0:ℝ)) (U := Set.Iio (1:ℝ)) ?_ ?_ ?_ hja.symm
          · exact nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))
          · intro y hy
            exact psi_floor_formula (φ := φ) (n := 0) (Nat.floor_eq_zero.mpr hy)
          · simp [psi_zero, Phi_zero]
        · -- t = m + 1
          have htv : ((m + 1 : ℕ) : ℝ) = (m:ℝ) + 1 := by push_cast; ring
          have heq' : t = (m:ℝ) + 1 := by rw [← heq]; exact htv
          have hdd : φ (t - (m:ℝ)) = jac φ t := by
            rw [jac, hfl, ← heq, htv]
            have h1 : (m:ℝ) + 1 - (m:ℝ) = 1 := by ring
            have h2 : (m:ℝ) + 1 - ((m:ℝ) + 1) = 0 := by ring
            rw [h1, h2, phi_at_one hφ, phi_at_zero hφ]
          refine hasDerivWithinAt_psi_shift (φ := φ) hφ (n := m) (t := t) (d := jac φ t)
            (s := Set.Iic t) (U := Set.Ioi (m:ℝ) ∩ Set.Iic t) ?_ ?_ ?_ hdd
          · exact Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by rw [heq']; linarith)))
              self_mem_nhdsWithin
          · intro y hy
            obtain ⟨hy1, hy2⟩ := hy
            have hy2' : y ≤ t := hy2
            rcases lt_or_eq_of_le hy2' with hylt | hyeq
            · have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg m) hy1.le
              refine psi_floor_formula (φ := φ) ((Nat.floor_eq_iff hy0).mpr ⟨hy1.le, ?_⟩)
              rw [heq'] at hylt
              linarith
            · rw [hyeq, heq', ← htv, psi_nat]
              have h1 : Phi φ (((m+1:ℕ):ℝ) - (m:ℝ)) = 1 := by
                rw [htv]
                have h2 : (m:ℝ) + 1 - (m:ℝ) = 1 := by ring
                rw [h2]
                exact Phi_eq_one_of_one_le hφ le_rfl
              rw [h1, ← htv]
          · rw [heq', ← htv, psi_nat]
            have h1 : Phi φ (((m+1:ℕ):ℝ) - (m:ℝ)) = 1 := by
              rw [htv]
              have h2 : (m:ℝ) + 1 - (m:ℝ) = 1 := by ring
              rw [h2]
              exact Phi_eq_one_of_one_le hφ le_rfl
            rw [h1, ← htv]
    have hall : HasDerivWithinAt (psi φ) (jac φ t) (Set.univ) t := by
      rw [← Iic_union_Ioi t]
      exact hleft.union hright
    exact hall.hasDerivAt (by simp)

/-- **The last analytic input of Lemma 22**: `ψ' = jac`. -/
theorem psiDeriv_of_isPulseShape (hφ : IsPulseShape φ) : PsiDeriv φ :=
  fun t => hasDerivAt_psi hφ t

end

end SqueezeSense

open SqueezeSense in
/-- The platform statement `SqueezeSense.lemma_22`, unconditionally. -/
theorem solution (T : ℕ) (hT : 1 ≤ T) (z : ℝ) (hz : 1 ≤ z) (φ : ℝ → ℝ) (hφ : IsPulseShape φ)
    {α : Type} (S : ℝ) (G : GTree α) (hG : IsGaussProtocol z S (pulsedSig φ) G) :
    ∃ (S' : ℝ) (G' : GTree α), IsGaussProtocol z S' stepSig G' ∧
      ⌈S' / T⌉ = ⌈S / T⌉ ∧
      ∀ (m : ℕ → ℝ) (g : α → ENNReal), G'.acc (stepSig m) g 0 = G.acc (pulsedSig φ m) g 0 :=
  lemma_22_of_psiDeriv T hT z hz φ hφ
    (psiDeriv_of_isPulseShape hφ) S G hG
