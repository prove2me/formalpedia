-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_weightedForcingWindow_holder_data_of_population_H1_trajectories_and_classical_wave
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:02:21.911898+00:00
-- url     : https://prove2.me/submissions/2b793001-8056-4a95-b639-bc48aeabf253

import Mathlib
import Theorems.hex_61.hex_28.Thm_Chemotaxis_Paper1_bounded_solution_unique_of_iteratedDeriv_two_eq
import Theorems.hex_93.hex_31.Thm_Chemotaxis_Paper1_exists_weightedForcingWindow_holder_data_of_population_H1_trajectories_and_coefficient_data

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem HasWaveUpperTailBound.isBddFun
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) :
    IsBddFun U := by
  refine ⟨MChi p, ?_⟩
  intro x
  rw [abs_of_nonneg (h.pos x).le]
  exact h.le_MChi x
theorem HasWaveUpperTailBound.isCUnifBdd_of_continuous
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (hU_cont : Continuous U) :
    IsCUnifBdd U :=
  ⟨hU_cont, h.isBddFun⟩
theorem HasWaveUpperTailBound.inWaveTrapSet
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : HasWaveUpperTailBound p c U) (hU : IsCUnifBdd U) :
    InWaveTrapSet (kappa c) (MChi p) U := by
  refine ⟨hU, ?_⟩
  intro x
  exact ⟨(h.pos x).le, by simpa [upperBarrier] using (h x).2⟩
theorem Lemma_5_1_signal_bound_for_frozenElliptic
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∀ x,
      |frozenElliptic p U x| ≤ (MChi p) ^ p.γ ∧
        |deriv (frozenElliptic p U) x| ≤ (MChi p) ^ p.γ := by
  intro x
  have hM_pos : 0 < MChi p :=
    lt_of_lt_of_le (hbound.pos 0) (hbound.le_MChi 0)
  have htrap : InWaveTrapSet (kappa c) (MChi p) U :=
    hbound.inWaveTrapSet hU
  have hU_nonneg : ∀ y, 0 ≤ U y := fun y => (hbound.pos y).le
  have hV_nonneg : 0 ≤ frozenElliptic p U x :=
    frozenElliptic_nonneg p hU_nonneg x
  have hV_le : frozenElliptic p U x ≤ (MChi p) ^ p.γ :=
    frozenElliptic_le_rpow_of_inWaveTrapSet p hM_pos htrap x
  have hV_abs : |frozenElliptic p U x| ≤ (MChi p) ^ p.γ := by
    simpa [abs_of_nonneg hV_nonneg] using hV_le
  have hV_deriv_abs :
      |deriv (frozenElliptic p U) x| ≤ frozenElliptic p U x :=
    frozenElliptic_deriv_abs_le p hU hU_nonneg x
  exact ⟨hV_abs, le_trans hV_deriv_abs hV_le⟩
theorem remark5ChiSigma_pos {p : CMParams} (sigma : ℝ) (hχ : p.χ ≠ 0) :
    0 < remark5ChiSigma p sigma := by
  exact Real.rpow_pos_of_pos (abs_pos.mpr hχ) sigma
theorem remark5SpeedCondition.gt_second
    {p : CMParams} {c sigma : ℝ}
    (h : remark5SpeedCondition p c sigma) :
    p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) +
        remark5ChiSigma p sigma < c :=
  lt_of_le_of_lt (le_max_right _ _) h
/-- Maximum principle for first-order linear ODE: if v' = -a·v + g with
a ≥ a₀ > 0, |g| ≤ G, and v → 0 at ±∞, then |v| ≤ G/a₀.

Proof: if sup v > 0, the sup is attained at an interior x₀ where
v'(x₀) = 0, giving v(x₀) = g(x₀)/a(x₀) ≤ G/a₀. Similarly for inf. -/
theorem first_order_ode_sup_bound
    {v a g : ℝ → ℝ} {a₀ G : ℝ}
    (ha₀ : 0 < a₀) (hG : 0 ≤ G)
    (ha : ∀ x, a₀ ≤ a x)
    (hg : ∀ x, |g x| ≤ G)
    (hode : ∀ x, deriv v x = -a x * v x + g x)
    (hlim_top : Tendsto v atTop (𝓝 0))
    (hlim_bot : Tendsto v atBot (𝓝 0))
    (hv_cont : Continuous v) (hv_diff : Differentiable ℝ v) :
    ∀ x, |v x| ≤ G / a₀ := by
  have _ := hv_diff
  have hv_cocompact : Tendsto v (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop]; exact hlim_bot.sup hlim_top
  -- Helper: v x ≤ G/a₀ (upper bound via max principle)
  have hupper : ∀ x, v x ≤ G / a₀ := by
    intro x
    by_contra hx; push Not at hx
    have hvx_pos : 0 < v x := lt_of_le_of_lt (div_nonneg hG ha₀.le) hx
    have hcocompact_le : ∀ᶠ y in cocompact ℝ, v y ≤ v x :=
      (hv_cocompact.eventually (Iio_mem_nhds hvx_pos)).mono
        fun y hy => le_of_lt (by simpa using hy)
    rcases hv_cont.exists_forall_ge' x hcocompact_le with ⟨x₀, hmax⟩
    have hLocalMax : IsLocalMax v x₀ :=
      IsMaxOn.isLocalMax (fun y _ => hmax y) Filter.univ_mem
    have hode_at := hode x₀
    rw [hLocalMax.deriv_eq_zero] at hode_at
    have hav : a x₀ * v x₀ = g x₀ := by linarith
    have hvx₀_pos : 0 < v x₀ := lt_of_lt_of_le hvx_pos (hmax x)
    have : v x₀ * a₀ ≤ G := calc
      v x₀ * a₀ ≤ v x₀ * a x₀ :=
        mul_le_mul_of_nonneg_left (ha x₀) hvx₀_pos.le
      _ = g x₀ := by rw [mul_comm]; exact hav
      _ ≤ |g x₀| := le_abs_self _
      _ ≤ G := hg x₀
    linarith [hmax x, le_div_iff₀ ha₀ |>.mpr this]
  -- Lower bound: -v satisfies same ODE with -g
  have hlower : ∀ x, -(G / a₀) ≤ v x := by
    intro x
    have hnv_upper : ∀ y, -v y ≤ G / a₀ := by
      have hnv_ode : ∀ y, deriv (-v) y = -a y * (-v y) + (-g y) := by
        intro y; simp [hode y]; ring
      have hnv_cocompact : Tendsto (-v) (cocompact ℝ) (𝓝 0) := by
        have hsimpa := hv_cocompact.neg
        first
          | exact hsimpa
          | (have hsimpa := hsimpa;
             simp only [cocompact_eq_atBot_atTop, neg_zero, tendsto_sup] at hsimpa ⊢; exact hsimpa)
      intro y
      by_contra hy; push Not at hy
      have hnvy_pos : 0 < (-v) y :=
        lt_of_le_of_lt (div_nonneg hG ha₀.le) hy
      have hcocompact_le : ∀ᶠ z in cocompact ℝ, (-v) z ≤ (-v) y :=
        (hnv_cocompact.eventually (Iio_mem_nhds hnvy_pos)).mono
          fun z hz => le_of_lt (by simpa using hz)
      rcases hv_cont.neg.exists_forall_ge' y hcocompact_le with ⟨y₀, hmax⟩
      have hLocalMax : IsLocalMax (-v) y₀ :=
        IsMaxOn.isLocalMax (fun z _ => hmax z) Filter.univ_mem
      have hode_at := hnv_ode y₀
      rw [hLocalMax.deriv_eq_zero] at hode_at
      have hav : a y₀ * (-v y₀) = -g y₀ := by linarith
      have hnvy₀_pos : 0 < (-v) y₀ := lt_of_lt_of_le hnvy_pos (hmax y)
      have : (-v y₀) * a₀ ≤ G := calc
        (-v y₀) * a₀ ≤ (-v y₀) * a y₀ :=
          mul_le_mul_of_nonneg_left (ha y₀) hnvy₀_pos.le
        _ = -g y₀ := by rw [mul_comm]; exact hav
        _ ≤ |g y₀| := neg_le_abs (g y₀)
        _ ≤ G := hg y₀
      have h3 : -v y₀ ≤ G / a₀ := (le_div_iff₀ ha₀).mpr this
      have h4 : -v y ≤ -v y₀ := hmax y
      linarith
    linarith [hnv_upper x]
  intro x
  exact abs_le.mpr ⟨by linarith [hlower x], hupper x⟩
/-- Chemotaxis derivative expansion via product rule + V'' substitution.
For a traveling wave (U,V), the chemotaxis term `deriv (U^m · V')` admits
a closed-form expansion using `ode_V` (which gives V'' = V - U^γ)
and the product rule, provided U and V' are differentiable at x. -/
theorem wave_chemotaxis_deriv_expand
    (p : CMParams) {U V : ℝ → ℝ} {x : ℝ}
    (hU_diff : DifferentiableAt ℝ U x)
    (hVderiv_diff : DifferentiableAt ℝ (deriv V) x)
    (hU_nonneg : 0 ≤ U x)
    (hode_V : iteratedDeriv 2 V x = V x - (U x) ^ p.γ) :
    deriv (fun y => (U y) ^ p.m * deriv V y) x =
      deriv U x * p.m * (U x) ^ (p.m - 1) * deriv V x +
        (U x) ^ p.m * (V x - (U x) ^ p.γ) := by
  have _ := hU_nonneg
  have hU_pow_deriv : HasDerivAt (fun y => (U y) ^ p.m)
      (deriv U x * p.m * (U x) ^ (p.m - 1)) x :=
    hU_diff.hasDerivAt.rpow_const (Or.inr p.hm)
  have hiD2 : iteratedDeriv 2 V x = deriv (deriv V) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hV_deriv : HasDerivAt (deriv V) (V x - (U x) ^ p.γ) x := by
    have h : deriv (deriv V) x = V x - (U x) ^ p.γ := by
      rw [← hiD2]; exact hode_V
    exact hVderiv_diff.hasDerivAt.congr_deriv h
  have hprod := hU_pow_deriv.mul hV_deriv
  have hfun_eq :
      (fun y => (U y) ^ p.m * deriv V y) =
      (fun y => (U y) ^ p.m) * deriv V := by
    ext y; simp [Pi.mul_apply]
  rw [hfun_eq, hprod.deriv]
/-- MChi ≥ 1 for any traveling wave with tail bound (since U → 1 at -∞). -/
theorem MChi_ge_one_of_travelingWave
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) (hbound : HasWaveUpperTailBound p c U) :
    1 ≤ MChi p := by
  by_contra hcontra
  push Not at hcontra
  have hU_to_one : Tendsto U atBot (𝓝 1) := hTW.lim_neg_inf.1
  have hev : ∀ᶠ N in atBot, MChi p < U N :=
    hU_to_one (Ioi_mem_nhds hcontra)
  obtain ⟨N, hN⟩ := hev.exists
  exact absurd (hbound.le_MChi N) (not_le.mpr hN)
/-- Drift lower bound: c - χ·m·U^{m-1}·V' ≥ |χ|·σ
under the speed condition and bounded V'. -/
theorem wave_drift_lower_bound
    {p : CMParams} {c sigma : ℝ}
    (hsigma : 0 < sigma)
    (hspeed : remark5SpeedCondition p c sigma)
    {U V : ℝ → ℝ}
    (hU_nn : ∀ x, 0 ≤ U x) (hU_le : ∀ x, U x ≤ MChi p)
    (hMChi_pos : 0 < MChi p)
    (hV'_abs : ∀ x, |deriv V x| ≤ (MChi p) ^ p.γ) (x : ℝ) :
    remark5ChiSigma p sigma ≤
      c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x := by
  have _ := hsigma
  have hm_pos : 0 < p.m := lt_of_lt_of_le zero_lt_one p.hm
  have hUm_nn : 0 ≤ (U x) ^ (p.m - 1) := Real.rpow_nonneg (hU_nn x) _
  have hUm_le : (U x) ^ (p.m - 1) ≤ (MChi p) ^ (p.m - 1) :=
    Real.rpow_le_rpow (hU_nn x) (hU_le x) (by linarith [p.hm])
  have hMpow_nn : 0 ≤ (MChi p) ^ p.γ := Real.rpow_nonneg hMChi_pos.le _
  have hMpow_nn2 : 0 ≤ (MChi p) ^ (p.m - 1) := Real.rpow_nonneg hMChi_pos.le _
  -- |χ * m * U^{m-1} * V'| ≤ m * |χ| * MChi^{m+γ-1}
  have hbound_prod : |p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x| ≤
      p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) := by
    have hkey : (U x) ^ (p.m - 1) * |deriv V x| ≤
        (MChi p) ^ (p.m + p.γ - 1) := by
      have hprod_le : (U x) ^ (p.m - 1) * |deriv V x| ≤
          (MChi p) ^ (p.m - 1) * (MChi p) ^ p.γ :=
        mul_le_mul hUm_le (hV'_abs x) (abs_nonneg _) hMpow_nn2
      have hM_eq : (MChi p) ^ (p.m - 1) * (MChi p) ^ p.γ =
          (MChi p) ^ (p.m + p.γ - 1) := by
        rw [← Real.rpow_add hMChi_pos]; ring_nf
      linarith
    calc |p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x|
        = |p.χ| * p.m * ((U x) ^ (p.m - 1) * |deriv V x|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hm_pos,
              abs_of_nonneg hUm_nn]; ring
      _ ≤ |p.χ| * p.m * ((MChi p) ^ (p.m + p.γ - 1)) :=
            mul_le_mul_of_nonneg_left hkey
              (mul_nonneg (abs_nonneg _) hm_pos.le)
      _ = p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) := by ring
  have hspeed2 : p.m * |p.χ| * (MChi p) ^ (p.m + p.γ - 1) + remark5ChiSigma p sigma < c :=
    hspeed.gt_second
  have hX_le_abs : p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x ≤
      |p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x| := le_abs_self _
  linarith [hX_le_abs, hbound_prod, hspeed2]
/-- Source upper bound: |χU^m(V-U^γ) - U(1-U^α)| ≤ M'. -/
theorem wave_source_upper_bound
    {p : CMParams} {U V : ℝ → ℝ}
    (hU_nn : ∀ x, 0 ≤ U x) (hU_le : ∀ x, U x ≤ MChi p)
    (hMChi_pos : 0 < MChi p) (hMChi_ge_one : 1 ≤ MChi p)
    (hV_nn : ∀ x, 0 ≤ V x)
    (hV_abs : ∀ x, |V x| ≤ (MChi p) ^ p.γ) (x : ℝ) :
    |p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
        U x * (1 - (U x) ^ p.α)| ≤ remark51MPrime p := by
  have hm_pos : 0 < p.m := lt_of_lt_of_le zero_lt_one p.hm
  have hα_pos : 0 < p.α := lt_of_lt_of_le zero_lt_one p.hα
  have hγ_pos : 0 < p.γ := lt_of_lt_of_le zero_lt_one p.hγ
  have hMChi_pow_nn : ∀ r : ℝ, 0 ≤ (MChi p) ^ r := fun r =>
    Real.rpow_nonneg hMChi_pos.le _
  have hUγ_nn : 0 ≤ (U x) ^ p.γ := Real.rpow_nonneg (hU_nn x) _
  have hUγ_le : (U x) ^ p.γ ≤ (MChi p) ^ p.γ :=
    Real.rpow_le_rpow (hU_nn x) (hU_le x) hγ_pos.le
  have hUm_nn : 0 ≤ (U x) ^ p.m := Real.rpow_nonneg (hU_nn x) _
  have hUm_le : (U x) ^ p.m ≤ (MChi p) ^ p.m :=
    Real.rpow_le_rpow (hU_nn x) (hU_le x) hm_pos.le
  have hUα_nn : 0 ≤ (U x) ^ p.α := Real.rpow_nonneg (hU_nn x) _
  have hUα_le : (U x) ^ p.α ≤ (MChi p) ^ p.α :=
    Real.rpow_le_rpow (hU_nn x) (hU_le x) hα_pos.le
  have hMα_ge_one : 1 ≤ (MChi p) ^ p.α :=
    Real.one_le_rpow hMChi_ge_one hα_pos.le
  -- |V - U^γ| ≤ MChi^γ (using V ≥ 0 and V ≤ MChi^γ, similarly for U^γ)
  have hV_le : V x ≤ (MChi p) ^ p.γ := by
    have := (abs_le.mp (hV_abs x)).2; linarith
  have hVUγ_abs : |V x - (U x) ^ p.γ| ≤ (MChi p) ^ p.γ := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [hV_nn x, hUγ_le]
    · linarith [hV_le, hUγ_nn]
  -- |χ * U^m * (V - U^γ)| ≤ |χ| * MChi^{m+γ}
  have hchem : |p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ)| ≤
      |p.χ| * (MChi p) ^ (p.m + p.γ) := by
    have hUm_VUγ : (U x) ^ p.m * |V x - (U x) ^ p.γ| ≤
        (MChi p) ^ (p.m + p.γ) := by
      have hprod : (U x) ^ p.m * |V x - (U x) ^ p.γ| ≤
          (MChi p) ^ p.m * (MChi p) ^ p.γ :=
        mul_le_mul hUm_le hVUγ_abs (abs_nonneg _) (hMChi_pow_nn _)
      have hM_eq : (MChi p) ^ p.m * (MChi p) ^ p.γ =
          (MChi p) ^ (p.m + p.γ) := (Real.rpow_add hMChi_pos _ _).symm
      linarith
    calc |p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ)|
        = |p.χ| * ((U x) ^ p.m * |V x - (U x) ^ p.γ|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hUm_nn]; ring
      _ ≤ |p.χ| * (MChi p) ^ (p.m + p.γ) :=
          mul_le_mul_of_nonneg_left hUm_VUγ (abs_nonneg _)
  -- |U(1-U^α)| ≤ MChi^{1+α}
  have hreact : |U x * (1 - (U x) ^ p.α)| ≤ (MChi p) ^ (1 + p.α) := by
    have h1Uα_abs : |1 - (U x) ^ p.α| ≤ (MChi p) ^ p.α := by
      rw [abs_le]; constructor <;> linarith
    have hU_h : U x * |1 - (U x) ^ p.α| ≤ (MChi p) ^ (1 + p.α) := by
      have : U x * |1 - (U x) ^ p.α| ≤ MChi p * (MChi p) ^ p.α :=
        mul_le_mul (hU_le x) h1Uα_abs (abs_nonneg _) hMChi_pos.le
      have hM_eq : MChi p * (MChi p) ^ p.α = (MChi p) ^ (1 + p.α) := by
        rw [Real.rpow_add hMChi_pos, Real.rpow_one]
      linarith
    rw [abs_mul, abs_of_nonneg (hU_nn x)]; exact hU_h
  unfold remark51MPrime
  calc |p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
          U x * (1 - (U x) ^ p.α)|
      ≤ |p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ)| +
          |U x * (1 - (U x) ^ p.α)| := abs_sub _ _
    _ ≤ |p.χ| * (MChi p) ^ (p.m + p.γ) + (MChi p) ^ (1 + p.α) := by linarith
/-- Smooth version of Remark 5.1 Part 1: bound |U'| globally.
The smoothness assumptions are typically derivable from the existence
construction (Schauder), but `IsTravelingWave` alone does not include
them. -/
theorem remark_5_1_smooth_part1
    (p : CMParams) (c sigma : ℝ)
    (hsigma : 0 < sigma) (hχ : p.χ ≠ 0)
    (hspeed : remark5SpeedCondition p c sigma)
    (U V : ℝ → ℝ)
    (hTW : IsTravelingWave p c U V) (hbound : HasWaveUpperTailBound p c U)
    (hU_diff : ∀ x, DifferentiableAt ℝ U x)
    (hVderiv_diff : ∀ x, DifferentiableAt ℝ (deriv V) x)
    (hderiv_U_cont : Continuous (deriv U))
    (hderiv_U_diff : Differentiable ℝ (deriv U))
    (hderiv_U_tendszero :
      Tendsto (deriv U) atTop (𝓝 0) ∧ Tendsto (deriv U) atBot (𝓝 0))
    (hV_nn : ∀ x, 0 ≤ V x)
    (hV_bound : ∀ x, |V x| ≤ (MChi p) ^ p.γ ∧
        |deriv V x| ≤ (MChi p) ^ p.γ) :
    ∀ x, |deriv U x| ≤ remark51MPrime p / (remark5ChiSigma p sigma) := by
  have hMChi_pos : 0 < MChi p :=
    lt_of_lt_of_le (hbound.pos 0) (hbound.le_MChi 0)
  have hχσ_pos : 0 < remark5ChiSigma p sigma := remark5ChiSigma_pos sigma hχ
  have hMChi_ge_one : 1 ≤ MChi p := MChi_ge_one_of_travelingWave hTW hbound
  have hU_nn : ∀ x, 0 ≤ U x := fun x => (hbound.pos x).le
  have hU_le : ∀ x, U x ≤ MChi p := fun x => hbound.le_MChi x
  set a : ℝ → ℝ := fun x => c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x
    with ha_def
  set g : ℝ → ℝ := fun x =>
    p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) - U x * (1 - (U x) ^ p.α)
    with hg_def
  have ha_lb : ∀ x, remark5ChiSigma p sigma ≤ a x := fun x =>
    wave_drift_lower_bound hsigma hspeed hU_nn hU_le hMChi_pos
      (fun y => (hV_bound y).2) x
  have hg_ub : ∀ x, |g x| ≤ remark51MPrime p := fun x =>
    wave_source_upper_bound hU_nn hU_le hMChi_pos hMChi_ge_one hV_nn
      (fun y => (hV_bound y).1) x
  have hM'_nn : 0 ≤ remark51MPrime p := by
    unfold remark51MPrime
    exact add_nonneg (mul_nonneg (abs_nonneg _)
      (Real.rpow_nonneg hMChi_pos.le _))
      (Real.rpow_nonneg hMChi_pos.le _)
  -- ODE identity: (deriv U)' = -a · deriv U + g
  have hode : ∀ x, deriv (deriv U) x = -a x * deriv U x + g x := by
    intro x
    have hchem := wave_chemotaxis_deriv_expand p (hU_diff x)
      (hVderiv_diff x) (hU_nn x)
      (by have := hTW.ode_V x; linarith)
    have hode_U_x := hTW.ode_U x
    rw [hchem] at hode_U_x
    have hiD2 : iteratedDeriv 2 U x = deriv (deriv U) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one]
    rw [hiD2] at hode_U_x
    simp only [ha_def, hg_def]
    linarith
  -- Apply first_order_ode_sup_bound
  exact first_order_ode_sup_bound hχσ_pos hM'_nn ha_lb hg_ub hode
    hderiv_U_tendszero.1 hderiv_U_tendszero.2
    hderiv_U_cont hderiv_U_diff
/-- W = V - FE is C² globally if V and FE both are. -/
theorem W_C2_globally_of_V_C2_globally
    {V FE : ℝ → ℝ}
    (hV_diff : Differentiable ℝ V)
    (hV_deriv_diff : Differentiable ℝ (deriv V))
    (hFE_diff : Differentiable ℝ FE)
    (hFE_deriv_diff : Differentiable ℝ (deriv FE)) :
    Differentiable ℝ (fun y => V y - FE y) ∧
    Differentiable ℝ (deriv (fun y => V y - FE y)) := by
  refine ⟨hV_diff.sub hFE_diff, ?_⟩
  have h_deriv_eq : deriv (fun y => V y - FE y) = fun y => deriv V y - deriv FE y := by
    funext y
    exact deriv_sub (hV_diff y) (hFE_diff y)
  rw [h_deriv_eq]
  exact hV_deriv_diff.sub hFE_deriv_diff
/-- frozenElliptic is bounded (signal bound from Lemma 5.1). -/
theorem frozenElliptic_bounded
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∃ M : ℝ, ∀ x, |frozenElliptic p U x| ≤ M := by
  refine ⟨(MChi p) ^ p.γ, fun x => ?_⟩
  exact (Lemma_5_1_signal_bound_for_frozenElliptic p hU hbound x).1
/-- deriv frozenElliptic is bounded. -/
theorem frozenElliptic_deriv_bounded
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hbound : HasWaveUpperTailBound p c U) :
    ∃ M : ℝ, ∀ x, |deriv (frozenElliptic p U) x| ≤ M := by
  refine ⟨(MChi p) ^ p.γ, fun x => ?_⟩
  exact (Lemma_5_1_signal_bound_for_frozenElliptic p hU hbound x).2
/-- KEY APPLICATION: Under V's C² regularity (Differentiable + deriv V Differentiable)
+ V bounded + deriv V bounded + V satisfies the iteratedDeriv ODE + frozenElliptic
satisfies its ODE: V = frozenElliptic p U.

This uses bounded_solution_unique_of_iteratedDeriv_two_eq.
Currently this requires V C² as input — the regularity bootstrap from continuous to
C² is the missing piece (requires Picard-Lindelöf application). -/
theorem V_eq_frozenElliptic_strong
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hbound : HasWaveUpperTailBound p c U)
    (hU_cont : Continuous U)
    (hode_V : ∀ x, iteratedDeriv 2 V x - V x + (U x) ^ p.γ = 0)
    (hV_diff : Differentiable ℝ V)
    (hV_deriv_diff : Differentiable ℝ (deriv V))
    (hV_bdd : ∃ M : ℝ, ∀ x, |V x| ≤ M)
    (hV_deriv_bdd : ∃ M : ℝ, ∀ x, |deriv V x| ≤ M) :
    V = frozenElliptic p U := by
  have hU_bdd : IsCUnifBdd U := hbound.isCUnifBdd_of_continuous hU_cont
  have hU_nn : ∀ x, 0 ≤ U x := fun x => (hbound.pos x).le
  -- W = V - frozenElliptic
  set W : ℝ → ℝ := fun x => V x - frozenElliptic p U x with hW_def
  -- W is C² globally
  have hW_C2 : Differentiable ℝ W ∧ Differentiable ℝ (deriv W) :=
    W_C2_globally_of_V_C2_globally hV_diff hV_deriv_diff
      (frozenElliptic_differentiable p hU_bdd hU_nn)
      (fun x => frozenElliptic_deriv_differentiableAt p hU_bdd hU_nn x)
  -- W satisfies W'' = W
  have hW_ode : ∀ x, deriv (deriv W) x = W x := by
    intro x
    have hV_eq : deriv (deriv V) x = V x - (U x) ^ p.γ := by
      have h := hode_V x
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
      linarith
    have hFE_eq : deriv (deriv (frozenElliptic p U)) x =
        frozenElliptic p U x - (U x) ^ p.γ :=
      frozenElliptic_deriv_deriv_eq p hU_bdd hU_nn x
    have h_deriv_W_eq : deriv W = fun y => deriv V y - deriv (frozenElliptic p U) y := by
      funext y
      exact deriv_sub (hV_diff y) (frozenElliptic_differentiable p hU_bdd hU_nn y)
    have h_dd_W : deriv (deriv W) x = deriv (deriv V) x - deriv (deriv (frozenElliptic p U)) x := by
      rw [h_deriv_W_eq]
      exact deriv_sub (hV_deriv_diff x) (frozenElliptic_deriv_differentiableAt p hU_bdd hU_nn x)
    rw [h_dd_W, hV_eq, hFE_eq]
    change V x - (U x) ^ p.γ - (frozenElliptic p U x - (U x) ^ p.γ) = W x
    rw [hW_def]; ring
  -- W bounded
  have hW_bdd : ∃ M : ℝ, ∀ x, |W x| ≤ M := by
    obtain ⟨MV, hMV⟩ := hV_bdd
    have hFE := frozenElliptic_bounded p hU_bdd hbound
    obtain ⟨MFE, hMFE⟩ := hFE
    refine ⟨MV + MFE, fun x => ?_⟩
    have h1 : |W x| ≤ |V x| + |frozenElliptic p U x| := by
      rw [hW_def]; exact abs_sub _ _
    linarith [hMV x, hMFE x]
  -- deriv W bounded
  have hW_deriv_bdd : ∃ M : ℝ, ∀ x, |deriv W x| ≤ M := by
    obtain ⟨MV', hMV'⟩ := hV_deriv_bdd
    have hFE := frozenElliptic_deriv_bounded p hU_bdd hbound
    obtain ⟨MFE', hMFE'⟩ := hFE
    refine ⟨MV' + MFE', fun x => ?_⟩
    have h_deriv_W_eq : deriv W x = deriv V x - deriv (frozenElliptic p U) x :=
      deriv_sub (hV_diff x) (frozenElliptic_differentiable p hU_bdd hU_nn x)
    rw [h_deriv_W_eq]
    have h1 : |deriv V x - deriv (frozenElliptic p U) x| ≤
        |deriv V x| + |deriv (frozenElliptic p U) x| := abs_sub _ _
    linarith [hMV' x, hMFE' x]
  -- iteratedDeriv 2 W x = W x (using deriv (deriv W) form)
  have hW_iD2 : ∀ x, deriv (deriv W) x = W x := hW_ode
  -- Apply bounded_solution_unique
  have h_W_zero : ∀ x, W x = 0 :=
    bounded_solution_unique_of_iteratedDeriv_two_eq hW_C2.1 hW_C2.2 hW_iD2
      hW_bdd hW_deriv_bdd
  funext x
  have := h_W_zero x
  change V x = frozenElliptic p U x
  rw [hW_def] at this
  linarith
/-- TravelingWaveRegularity directly gives V bounded. -/
theorem V_bdd_of_TravelingWaveRegularity
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V) :
    ∃ M : ℝ, ∀ x, |V x| ≤ M :=
  ⟨(MChi p) ^ p.γ, fun x => (hreg.V_bound x).1⟩
/-- TravelingWaveRegularity directly gives deriv V bounded. -/
theorem V_deriv_bdd_of_TravelingWaveRegularity
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V) :
    ∃ M : ℝ, ∀ x, |deriv V x| ≤ M :=
  ⟨(MChi p) ^ p.γ, fun x => (hreg.V_bound x).2⟩
/-- Cleanest bridge IsTravelingWave + Regularity → V = frozenElliptic. -/
theorem IsTravelingWave.V_eq_frozenElliptic_full
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V) :
    V = frozenElliptic p U :=
  V_eq_frozenElliptic_strong hbound hreg.U_cont hTW.ode_V
    (fun x => hreg.V_diff x) (fun x => hreg.V_deriv_diff x)
    (V_bdd_of_TravelingWaveRegularity hreg)
    (V_deriv_bdd_of_TravelingWaveRegularity hreg)
/-- IsTravelingWave + HasWaveUpperTailBound: U bounded continuous, so IsCUnifBdd. -/
theorem U_isCUnifBdd_of_continuous
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (hbound : HasWaveUpperTailBound p c U)
    (hU_cont : Continuous U) :
    IsCUnifBdd U :=
  hbound.isCUnifBdd_of_continuous hU_cont
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- A scalar trajectory converging to zero at the left end cannot cross a
strict inward-pointing lower barrier.  This is the native right-derivative
fencing theorem, so no bespoke Dini-derivative object is introduced. -/
theorem lower_barrier_of_tendsto_atBot
    {w : ℝ → ℝ} {K : ℝ}
    (hK : 0 < K)
    (hw_cont : Continuous w)
    (hw_diff : Differentiable ℝ w)
    (hw_bot : Tendsto w atBot (𝓝 0))
    (hlevel : ∀ x, w x = -K → 0 < deriv w x) :
    ∀ x, -K ≤ w x := by
  intro x
  have hstart_event : ∀ᶠ y in atBot, -K < w y :=
    hw_bot.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨L, hL⟩ := eventually_atBot.1 hstart_event
  by_cases hxL : x ≤ L
  · exact (hL x hxL).le
  · have hLx : L < x := lt_of_not_ge hxL
    have hf := image_le_of_deriv_right_lt_deriv_boundary
      (f := fun y => -w y) (f' := fun y => -deriv w y)
      (B := fun _ => K) (B' := fun _ => 0)
      (a := L) (b := x)
      hw_cont.neg.continuousOn
      (fun y _ => (hw_diff y).hasDerivAt.neg.hasDerivWithinAt)
      (by linarith [hL L (le_refl L)])
      (fun y => hasDerivAt_const y K)
      (by
        intro y _ hy
        have hwy : w y = -K := by linarith
        linarith [hlevel y hwy])
      (show x ∈ Icc L x from ⟨hLx.le, le_refl x⟩)
    linarith
theorem waveLogDerivative_riccati
    (p : CMParams) (c : ℝ) (U V : ℝ → ℝ)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V) (x : ℝ) :
    deriv (waveLogDerivative U) x + waveLogDerivative U x ^ 2 +
      waveLogRiccatiA p c U V x * waveLogDerivative U x +
      waveLogRiccatiB p U V x = 0 := by
  have hU_pos : 0 < U x := hTW.U_pos x
  have hU_ne : U x ≠ 0 := ne_of_gt hU_pos
  have hquot :=
    (hreg.deriv_U_diff x).hasDerivAt.div (hreg.U_diff x).hasDerivAt hU_ne
  have hquot_deriv :
      deriv (waveLogDerivative U) x =
        (deriv (deriv U) x * U x - deriv U x * deriv U x) / U x ^ 2 := by
    simpa [waveLogDerivative] using hquot.deriv
  have hchem := wave_chemotaxis_deriv_expand p (hreg.U_diff x)
    (hreg.V_deriv_diff x) hU_pos.le
    (by have := hTW.ode_V x; linarith)
  have hiD2 : iteratedDeriv 2 U x = deriv (deriv U) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hode_U := hTW.ode_U x
  rw [hchem, hiD2] at hode_U
  have hdd : deriv (deriv U) x =
      -(c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) * deriv U x +
        (p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
          U x * (1 - (U x) ^ p.α)) := by
    linarith
  have hpow : U x * (U x) ^ (p.m - 1) = (U x) ^ p.m :=
    mul_rpow_sub_one p.m p.hm hU_pos.le
  have hpow2 : U x ^ 2 * (U x) ^ (p.m - 1) = U x * (U x) ^ p.m := by
    calc
      U x ^ 2 * (U x) ^ (p.m - 1) =
          U x * (U x * (U x) ^ (p.m - 1)) := by ring
      _ = U x * (U x) ^ p.m := by rw [hpow]
  rw [hquot_deriv, hdd]
  unfold waveLogDerivative waveLogRiccatiA waveLogRiccatiB
  simp only [Pi.div_apply]
  field_simp [hU_ne]
  ring_nf
  rw [show -1 + p.m = p.m - 1 by ring]
  linear_combination -p.χ * (V x - (U x) ^ p.γ) * hpow2
/-- Lower, rather than absolute, control of the Riccati drift.  This is the
estimate needed by the monotone-wave invariant interval. -/
theorem waveLogRiccatiA_ge_speed_sub
    (p : CMParams) {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U) (x : ℝ) :
    c - |p.χ| * p.m * (MChi p) ^ (p.m + p.γ - 1) ≤
      waveLogRiccatiA p c U V x := by
  have hM_pos : 0 < MChi p :=
    lt_of_lt_of_le (hbound.pos 0) (hbound.le_MChi 0)
  have hm0 : 0 ≤ p.m := le_trans zero_le_one p.hm
  have hpow0 : 0 ≤ (U x) ^ (p.m - 1) :=
    Real.rpow_nonneg (hbound.pos x).le _
  have hpow_le : (U x) ^ (p.m - 1) ≤ (MChi p) ^ (p.m - 1) :=
    Real.rpow_le_rpow (hbound.pos x).le (hbound.le_MChi x)
      (sub_nonneg.mpr p.hm)
  have htail :
      (U x) ^ (p.m - 1) * |deriv V x| ≤
        (MChi p) ^ (p.m + p.γ - 1) := by
    calc
      (U x) ^ (p.m - 1) * |deriv V x| ≤
          (MChi p) ^ (p.m - 1) * (MChi p) ^ p.γ :=
        mul_le_mul hpow_le (hreg.V_bound x).2 (abs_nonneg _)
          (Real.rpow_nonneg hM_pos.le _)
      _ = (MChi p) ^ (p.m + p.γ - 1) := by
        rw [← Real.rpow_add hM_pos]
        congr 1
        ring
  have hchem :
      p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x ≤
        |p.χ| * p.m * (MChi p) ^ (p.m + p.γ - 1) := by
    calc
      p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x
          ≤ |p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x| :=
        le_abs_self _
      _ = |p.χ| * p.m *
          ((U x) ^ (p.m - 1) * |deriv V x|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm0,
          abs_of_nonneg hpow0]
        ring
      _ ≤ |p.χ| * p.m * (MChi p) ^ (p.m + p.γ - 1) :=
        mul_le_mul_of_nonneg_left htail
          (mul_nonneg (abs_nonneg _) hm0)
  unfold waveLogRiccatiA
  linarith
theorem abs_waveLogRiccatiB_le
    (p : CMParams) {c : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U) (x : ℝ) :
    |waveLogRiccatiB p U V x| ≤ waveRiccatiB p := by
  have hM_pos : 0 < MChi p :=
    lt_of_lt_of_le (hbound.pos 0) (hbound.le_MChi 0)
  have hM_one : 1 ≤ MChi p := MChi_ge_one_of_travelingWave hTW hbound
  have hU0 : 0 ≤ U x := (hbound.pos x).le
  have hUm0 : 0 ≤ (U x) ^ (p.m - 1) := Real.rpow_nonneg hU0 _
  have hUm_le : (U x) ^ (p.m - 1) ≤ (MChi p) ^ (p.m - 1) :=
    Real.rpow_le_rpow hU0 (hbound.le_MChi x) (sub_nonneg.mpr p.hm)
  have hUg0 : 0 ≤ (U x) ^ p.γ := Real.rpow_nonneg hU0 _
  have hUg_le : (U x) ^ p.γ ≤ (MChi p) ^ p.γ :=
    Real.rpow_le_rpow hU0 (hbound.le_MChi x) (le_trans zero_le_one p.hγ)
  have hV_le : V x ≤ (MChi p) ^ p.γ :=
    le_trans (le_abs_self _) (hreg.V_bound x).1
  have hdiff : |V x - (U x) ^ p.γ| ≤ (MChi p) ^ p.γ := by
    rw [abs_le]
    constructor <;> linarith [hreg.V_nn x]
  have hMpow0 : 0 ≤ (MChi p) ^ (p.m - 1) := Real.rpow_nonneg hM_pos.le _
  have hmul :
      (U x) ^ (p.m - 1) * |V x - (U x) ^ p.γ| ≤
        (MChi p) ^ (p.m + p.γ - 1) := by
    calc
      (U x) ^ (p.m - 1) * |V x - (U x) ^ p.γ| ≤
          (MChi p) ^ (p.m - 1) * (MChi p) ^ p.γ :=
        mul_le_mul hUm_le hdiff (abs_nonneg _) hMpow0
      _ = (MChi p) ^ (p.m + p.γ - 1) := by
        rw [← Real.rpow_add hM_pos]
        congr 1
        ring
  have hchem :
      |-p.χ * (U x) ^ (p.m - 1) * (V x - (U x) ^ p.γ)| ≤
        |p.χ| * (MChi p) ^ (p.m + p.γ - 1) := by
    calc
      |-p.χ * (U x) ^ (p.m - 1) * (V x - (U x) ^ p.γ)| =
          |p.χ| * ((U x) ^ (p.m - 1) * |V x - (U x) ^ p.γ|) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hUm0]
        ring
      _ ≤ |p.χ| * (MChi p) ^ (p.m + p.γ - 1) :=
        mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
  have hUa0 : 0 ≤ (U x) ^ p.α := Real.rpow_nonneg hU0 _
  have hUa_le : (U x) ^ p.α ≤ (MChi p) ^ p.α :=
    Real.rpow_le_rpow hU0 (hbound.le_MChi x) (le_trans zero_le_one p.hα)
  have hMa_one : 1 ≤ (MChi p) ^ p.α :=
    Real.one_le_rpow hM_one (le_trans zero_le_one p.hα)
  have hreact : |1 - (U x) ^ p.α| ≤ (MChi p) ^ p.α := by
    rw [abs_le]
    constructor <;> linarith
  unfold waveLogRiccatiB waveRiccatiB
  exact le_trans (abs_add_le _ _) (add_le_add hchem hreact)
/-- Corrected speed-independent absolute logarithmic-derivative bound at the
stronger explicit speed threshold.  The Riccati vector field points inward
at both endpoints of `[-1,1]`, and the logarithmic derivative tends to zero
at the left end.  No wave monotonicity is needed. -/
theorem abs_waveLogDerivative_le_one_of_barrier_speed
    (p : CMParams) {c : ℝ} {U V : ℝ → ℝ}
    (hspeed : waveMonotoneBarrierSpeed p < c)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U) :
    ∀ x, |deriv U x / U x| ≤ 1 := by
  have hwcont : Continuous (waveLogDerivative U) := by
    unfold waveLogDerivative
    exact hreg.deriv_U_cont.div hreg.U_cont
      (fun x => ne_of_gt (hTW.U_pos x))
  have hwdiff : Differentiable ℝ (waveLogDerivative U) := by
    intro x
    unfold waveLogDerivative
    exact (hreg.deriv_U_diff x).div (hreg.U_diff x)
      (ne_of_gt (hTW.U_pos x))
  have hwbot : Tendsto (waveLogDerivative U) atBot (𝓝 0) := by
    unfold waveLogDerivative
    simpa using hreg.deriv_U_tendszero.2.div hTW.lim_neg_inf.1
      (by norm_num : (1 : ℝ) ≠ 0)
  have hlevel : ∀ x, waveLogDerivative U x = -(1 : ℝ) →
      0 < deriv (waveLogDerivative U) x := by
    intro x hx
    have hA := waveLogRiccatiA_ge_speed_sub p hreg hbound x
    have hb := abs_waveLogRiccatiB_le p hTW hreg hbound x
    have hode := waveLogDerivative_riccati p c U V hTW hreg x
    have hstrict :
        1 + waveRiccatiB p <
          c - |p.χ| * p.m * (MChi p) ^ (p.m + p.γ - 1) := by
      unfold waveMonotoneBarrierSpeed at hspeed
      linarith
    rw [hx] at hode
    have hb_upper : waveLogRiccatiB p U V x ≤ waveRiccatiB p :=
      (abs_le.mp hb).2
    nlinarith
  have hlower : ∀ x, -(1 : ℝ) ≤ waveLogDerivative U x :=
    lower_barrier_of_tendsto_atBot one_pos hwcont hwdiff hwbot hlevel
  have hlevel_upper : ∀ x, -waveLogDerivative U x = -(1 : ℝ) →
      0 < deriv (fun y => -waveLogDerivative U y) x := by
    intro x hx
    have hwx : waveLogDerivative U x = 1 := by linarith
    have hA := waveLogRiccatiA_ge_speed_sub p hreg hbound x
    have hb := abs_waveLogRiccatiB_le p hTW hreg hbound x
    have hode := waveLogDerivative_riccati p c U V hTW hreg x
    have hstrict :
        1 + waveRiccatiB p <
          c - |p.χ| * p.m * (MChi p) ^ (p.m + p.γ - 1) := by
      unfold waveMonotoneBarrierSpeed at hspeed
      linarith
    rw [hwx] at hode
    have hb_lower : -waveRiccatiB p ≤ waveLogRiccatiB p U V x :=
      (abs_le.mp hb).1
    have hneg_deriv :
        deriv (fun y => -waveLogDerivative U y) x =
          -deriv (waveLogDerivative U) x :=
      (hwdiff x).hasDerivAt.neg.deriv
    rw [hneg_deriv]
    nlinarith
  have hupper_neg : ∀ x, -(1 : ℝ) ≤ -waveLogDerivative U x := by
    apply lower_barrier_of_tendsto_atBot one_pos hwcont.neg hwdiff.neg
    · have hsimpa := hwbot.neg
      simp only [neg_zero] at hsimpa ⊢; exact hsimpa
    · exact hlevel_upper
  intro x
  change |waveLogDerivative U x| ≤ 1
  exact abs_le.2 ⟨hlower x, by linarith [hupper_neg x]⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
theorem meanCoefficient_abs_le
    {beta M s r : ℝ} (hbeta : 1 ≤ beta) (hM : 0 ≤ M)
    (hs : s ∈ Set.Icc (0 : ℝ) M) (hr : r ∈ Set.Icc (0 : ℝ) M) :
    |meanCoefficient beta s r| ≤ beta * M ^ (beta - 1) := by
  have hLip := rpow_m_lipschitz_on_Icc hbeta hM
  have hL0 : 0 ≤ rpowLip beta M := rpowLip_nonneg hbeta hM
  have hdist := hLip hs hr
  rw [edist_dist, edist_dist] at hdist
  have hpow : |s ^ beta - r ^ beta| ≤ rpowLip beta M * |s - r| := by
    have hdist' : dist (s ^ beta) (r ^ beta) ≤
        (Real.toNNReal (rpowLip beta M) : ℝ) * dist s r := by
      rw [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hdist
      exact hdist
    rw [Real.coe_toNNReal _ hL0] at hdist'
    simpa [Real.dist_eq] using hdist'
  by_cases hsr : s = r
  · rw [meanCoefficient, if_pos hsr, abs_of_nonneg
        (mul_nonneg (le_trans zero_le_one hbeta)
          (Real.rpow_nonneg hs.1 _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs.1 hs.2 (by linarith))
      (le_trans zero_le_one hbeta)
  · rw [meanCoefficient, if_neg hsr, abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hsr))).2
    simpa [rpowLip] using hpow
theorem meanCoefficient_zero (s r : ℝ) :
    meanCoefficient 0 s r = 0 := by
  by_cases hsr : s = r
  · simp [meanCoefficient, hsr]
  · simp [meanCoefficient, hsr]
/-- For a sublinear positive power, the singular secant coefficient becomes
bounded after multiplication by its positive reference point.  This is the
algebraic cancellation used in Paper 1 (5.23). -/
theorem meanCoefficient_abs_mul_right_le_rpow
    {beta s r : ℝ} (hbeta0 : 0 < beta) (hbeta1 : beta ≤ 1)
    (hs : 0 ≤ s) (hr : 0 < r) :
    |meanCoefficient beta s r| * r ≤ r ^ beta := by
  have hr0 : 0 ≤ r := hr.le
  have hrpow_pos : 0 < r ^ beta := Real.rpow_pos_of_pos hr _
  by_cases hsr : s = r
  · subst s
    rw [meanCoefficient, if_pos rfl, abs_of_nonneg
      (mul_nonneg hbeta0.le (Real.rpow_nonneg hr0 _))]
    have hmul : r * r ^ (beta - 1) = r ^ beta := by
      calc
        r * r ^ (beta - 1) = r ^ (1 : ℝ) * r ^ (beta - 1) := by
          rw [Real.rpow_one]
        _ = r ^ ((1 : ℝ) + (beta - 1)) :=
          (Real.rpow_add hr 1 (beta - 1)).symm
        _ = r ^ beta := by ring_nf
    rw [mul_assoc, mul_comm (r ^ (beta - 1)) r, hmul]
    simpa using
      (mul_le_mul_of_nonneg_right hbeta1 (Real.rpow_nonneg hr0 beta))
  · rw [meanCoefficient, if_neg hsr]
    rcases lt_or_gt_of_ne hsr with hlt | hgt
    · have hpow_le : s ^ beta ≤ r ^ beta :=
        Real.rpow_le_rpow hs hlt.le hbeta0.le
      have hrewrite : (s ^ beta - r ^ beta) / (s - r) =
          (r ^ beta - s ^ beta) / (r - s) := by
        field_simp [sub_ne_zero.mpr hsr, sub_ne_zero.mpr (Ne.symm hsr)]
        ring
      rw [hrewrite]
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hpow_le)
        (sub_nonneg.mpr hlt.le)), div_mul_eq_mul_div]
      apply (div_le_iff₀ (sub_pos.mpr hlt)).2
      have hq0 : 0 ≤ s / r := div_nonneg hs hr0
      have hq1 : s / r ≤ 1 := (div_le_one hr).2 hlt.le
      have hqpow : s / r ≤ (s / r) ^ beta :=
        Real.self_le_rpow_of_le_one hq0 hq1 hbeta1
      rw [Real.div_rpow hs hr0] at hqpow
      have hcross : s * r ^ beta ≤ s ^ beta * r :=
        (div_le_div_iff₀ hr hrpow_pos).1 hqpow
      nlinarith
    · have hpow_le : r ^ beta ≤ s ^ beta :=
        Real.rpow_le_rpow hr0 hgt.le hbeta0.le
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hpow_le)
        (sub_nonneg.mpr hgt.le))]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (sub_pos.mpr hgt)).2
      have hq1 : 1 ≤ s / r := by
        apply (le_div_iff₀ hr).2
        simpa using hgt.le
      have hqpow : (s / r) ^ beta ≤ s / r :=
        Real.rpow_le_self_of_one_le hq1 hbeta1
      rw [Real.div_rpow hs hr0] at hqpow
      have hcross : s ^ beta * r ≤ s * r ^ beta :=
        (div_le_div_iff₀ hrpow_pos hr).1 hqpow
      nlinarith
/-- The sign-corrected replacement for the case-dependent estimate used
before (5.28).  Unlike the printed one-sided claim, this absolute estimate
is valid for both signs of `χ`; it has exactly the conservative
`(2m+γ) M^(m+γ-1)` size already retained in the final budget (5.33). -/
theorem correctedChemZeroCoefficient_abs_le
    (p : CMParams) {M t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hM : 0 ≤ M)
    (hu : u t x ∈ Set.Icc (0 : ℝ) M)
    (hU : U x ∈ Set.Icc (0 : ℝ) M)
    (hv : v t x ∈ Set.Icc (0 : ℝ) (M ^ p.γ)) :
    |correctedChemZeroCoefficient p u v U t x| ≤
      (2 * p.m + p.γ) * M ^ (p.m + p.γ - 1) := by
  have ham :
      |meanA p.m u U t x| ≤ p.m * M ^ (p.m - 1) := by
    exact meanCoefficient_abs_le p.hm hM hu hU
  have hamg :
      |meanA (p.m + p.γ) u U t x| ≤
        (p.m + p.γ) * M ^ (p.m + p.γ - 1) := by
    exact meanCoefficient_abs_le (by linarith [p.hm, p.hγ]) hM hu hU
  have hvabs : |v t x| ≤ M ^ p.γ := by
    rw [abs_of_nonneg hv.1]
    exact hv.2
  have hfirst :
      |v t x| * |meanA p.m u U t x| ≤
        M ^ p.γ * (p.m * M ^ (p.m - 1)) := by
    exact mul_le_mul hvabs ham (abs_nonneg _)
      (Real.rpow_nonneg hM _)
  unfold correctedChemZeroCoefficient
  calc
    |v t x * meanA p.m u U t x -
          meanA (p.m + p.γ) u U t x|
        ≤ |v t x| * |meanA p.m u U t x| +
            |meanA (p.m + p.γ) u U t x| := by
          simpa [abs_mul] using
            (abs_sub (v t x * meanA p.m u U t x)
              (meanA (p.m + p.γ) u U t x))
    _ ≤ M ^ p.γ * (p.m * M ^ (p.m - 1)) +
          (p.m + p.γ) * M ^ (p.m + p.γ - 1) :=
      add_le_add hfirst hamg
    _ = (2 * p.m + p.γ) * M ^ (p.m + p.γ - 1) := by
      rw [show p.m + p.γ - 1 = p.γ + (p.m - 1) by ring,
        Real.rpow_add_of_nonneg hM
          (le_trans zero_le_one p.hγ) (by linarith [p.hm])]
      ring
theorem fluxB2_eq_zero_of_m_eq_one
    (p : CMParams) {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ} {t x : ℝ}
    (hm : p.m = 1) :
    fluxB2 p u v U t x = 0 := by
  simp [fluxB2, meanA, hm, meanCoefficient_zero]
theorem fluxB2_abs_le_raw
    (p : CMParams) {Lu Lv La t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hLu : 0 ≤ Lu) (hLv : 0 ≤ Lv)
    (hUx : |deriv U x| ≤ Lu) (hv : |deriv (v t) x| ≤ Lv)
    (ha : |meanA (p.m - 1) u U t x| ≤ La) :
    |fluxB2 p u v U t x| ≤ p.m * Lu * Lv * La := by
  unfold fluxB2
  rw [abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (le_trans zero_le_one p.hm)]
  have hm0 : 0 ≤ p.m := le_trans zero_le_one p.hm
  calc
    p.m * |deriv U x| * |deriv (v t) x| *
        |meanA (p.m - 1) u U t x|
        ≤ p.m * Lu * |deriv (v t) x| *
            |meanA (p.m - 1) u U t x| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hUx hm0) (abs_nonneg _))
            (abs_nonneg _)
    _ ≤ p.m * Lu * Lv * |meanA (p.m - 1) u U t x| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hv (mul_nonneg hm0 hLu))
            (abs_nonneg _)
    _ ≤ p.m * Lu * Lv * La :=
      mul_le_mul_of_nonneg_left ha
        (mul_nonneg (mul_nonneg hm0 hLu) hLv)
theorem fluxB2_abs_le_of_two_le_m
    (p : CMParams) {M Lu t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hm : 2 ≤ p.m) (hM : 0 ≤ M)
    (hu : u t x ∈ Set.Icc (0 : ℝ) M)
    (hU : U x ∈ Set.Icc (0 : ℝ) M)
    (hLu : 0 ≤ Lu) (hUx : |deriv U x| ≤ Lu)
    (hv : |deriv (v t) x| ≤ M ^ p.γ) :
    |fluxB2 p u v U t x| ≤
      p.m * Lu * (M ^ p.γ) * ((p.m - 1) * M ^ (p.m - 2)) := by
  apply fluxB2_abs_le_raw p
    (Lu := Lu) (Lv := M ^ p.γ)
    (La := (p.m - 1) * M ^ (p.m - 2))
    hLu (Real.rpow_nonneg hM _) hUx hv
  have ha :=
    meanCoefficient_abs_le (beta := p.m - 1)
      (M := M) (s := u t x) (r := U x)
      (hbeta := by linarith [hm]) hM hu hU
  change |meanCoefficient (p.m - 1) (u t x) (U x)| ≤ _
  convert ha using 1; ring_nf
/-- The `1 < m < 2` branch of Paper 1 (5.23).  The apparently singular
coefficient `a_{m-1}` is paired with `U'`; its singularity cancels against
the positive wave value and leaves only the absolute logarithmic derivative.
-/
theorem fluxB2_abs_le_of_one_lt_m_of_m_lt_two
    (p : CMParams) {M B t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hm1 : 1 < p.m) (hm2 : p.m < 2)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hu : 0 ≤ u t x) (hUpos : 0 < U x) (hUle : U x ≤ M)
    (hv : |deriv (v t) x| ≤ M ^ p.γ)
    (hlog : |deriv U x / U x| ≤ B) :
    |fluxB2 p u v U t x| ≤
      p.m * M ^ (p.m + p.γ - 1) * B := by
  have hm0 : 0 ≤ p.m := le_trans zero_le_one p.hm
  have hMg0 : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM _
  have hU0 : 0 ≤ U x := hUpos.le
  have hcoef := meanCoefficient_abs_mul_right_le_rpow
    (beta := p.m - 1) (s := u t x) (r := U x)
    (by linarith) (by linarith) hu hUpos
  have hderiv_eq : |deriv U x| = |deriv U x / U x| * U x := by
    rw [abs_div, abs_of_pos hUpos]
    field_simp [ne_of_gt hUpos]
  have hpaired :
      |deriv U x| * |meanA (p.m - 1) u U t x| ≤
        B * (U x) ^ (p.m - 1) := by
    change |deriv U x| *
        |meanCoefficient (p.m - 1) (u t x) (U x)| ≤ _
    rw [hderiv_eq]
    calc
      (|deriv U x / U x| * U x) *
          |meanCoefficient (p.m - 1) (u t x) (U x)| =
          |deriv U x / U x| *
            (|meanCoefficient (p.m - 1) (u t x) (U x)| * U x) := by
              ring
      _ ≤ B * (U x) ^ (p.m - 1) :=
        mul_le_mul hlog hcoef
          (mul_nonneg (abs_nonneg _) hU0) hB
  have hUpow_le : (U x) ^ (p.m - 1) ≤ M ^ (p.m - 1) :=
    Real.rpow_le_rpow hU0 hUle (by linarith)
  unfold fluxB2
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm0]
  calc
    p.m * |deriv U x| * |deriv (v t) x| *
        |meanA (p.m - 1) u U t x| =
        p.m * |deriv (v t) x| *
          (|deriv U x| * |meanA (p.m - 1) u U t x|) := by ring
    _ ≤ p.m * (M ^ p.γ) * (B * (U x) ^ (p.m - 1)) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hv hm0) hpaired
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg hm0 hMg0)
    _ ≤ p.m * (M ^ p.γ) * (B * M ^ (p.m - 1)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hUpow_le hB)
        (mul_nonneg hm0 hMg0)
    _ = p.m * M ^ (p.m + p.γ - 1) * B := by
      rw [show p.m + p.γ - 1 = p.γ + (p.m - 1) by ring,
        Real.rpow_add_of_nonneg hM (le_trans zero_le_one p.hγ)
          (by linarith)]
      ring
theorem fluxB1_abs_le
    (p : CMParams) {M t x : ℝ} {u v : ℝ → ℝ → ℝ}
    (hM : 0 ≤ M) (hu : u t x ∈ Set.Icc (0 : ℝ) M)
    (hv : |deriv (v t) x| ≤ M ^ p.γ) :
    |fluxB1 p u v t x| ≤ fluxB1Cap p M := by
  unfold fluxB1 fluxB1Cap
  rw [abs_mul, abs_mul, abs_of_nonneg (le_trans zero_le_one p.hm)]
  have hupow : (u t x) ^ (p.m - 1) ≤ M ^ (p.m - 1) :=
    Real.rpow_le_rpow hu.1 hu.2 (by linarith [p.hm])
  have hm0 : 0 ≤ p.m := le_trans zero_le_one p.hm
  have huPow0 : 0 ≤ (u t x) ^ (p.m - 1) :=
    Real.rpow_nonneg hu.1 _
  have hMg0 : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM _
  rw [abs_of_nonneg (Real.rpow_nonneg hu.1 _)]
  calc
    p.m * |deriv (v t) x| * (u t x) ^ (p.m - 1)
        ≤ p.m * (M ^ p.γ) * (u t x) ^ (p.m - 1) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hv hm0) huPow0
    _ ≤ p.m * (M ^ p.γ) * M ^ (p.m - 1) := by
          exact mul_le_mul_of_nonneg_left hupow (mul_nonneg hm0 hMg0)
    _ = p.m * M ^ (p.m + p.γ - 1) := by
      calc
        p.m * M ^ p.γ * M ^ (p.m - 1)
            = p.m * (M ^ p.γ * M ^ (p.m - 1)) := by ring
        _ = p.m * M ^ (p.γ + (p.m - 1)) := by
          rw [Real.rpow_add_of_nonneg hM
            (le_trans zero_le_one p.hγ) (by linarith [p.hm])]
        _ = p.m * M ^ (p.m + p.γ - 1) := by ring_nf
theorem fluxB3_abs_le_raw
    (p : CMParams) {M L x : ℝ} {U : ℝ → ℝ}
    (hM : 0 ≤ M) (hU : U x ∈ Set.Icc (0 : ℝ) M)
    (hUx : |deriv U x| ≤ L) :
    |fluxB3 p U x| ≤ p.m * M ^ (p.m - 1) * L := by
  unfold fluxB3
  rw [abs_mul, abs_mul, abs_of_nonneg (le_trans zero_le_one p.hm),
    abs_of_nonneg (Real.rpow_nonneg hU.1 _)]
  have hinner :
      (U x) ^ (p.m - 1) * |deriv U x| ≤ M ^ (p.m - 1) * L :=
    mul_le_mul hupow hUx (abs_nonneg _) (Real.rpow_nonneg hM _)
  calc
    p.m * (U x) ^ (p.m - 1) * |deriv U x|
        = p.m * ((U x) ^ (p.m - 1) * |deriv U x|) := by ring
    _ ≤ p.m * (M ^ (p.m - 1) * L) :=
      mul_le_mul_of_nonneg_left hinner (le_trans zero_le_one p.hm)
    _ = p.m * M ^ (p.m - 1) * L := by ring
  where
    hupow : (U x) ^ (p.m - 1) ≤ M ^ (p.m - 1) :=
      Real.rpow_le_rpow hU.1 hU.2 (by linarith [p.hm])
theorem fluxB4_abs_le
    (p : CMParams) {M x : ℝ} {U : ℝ → ℝ}
    (_hM : 0 ≤ M) (hU : U x ∈ Set.Icc (0 : ℝ) M) :
    |fluxB4 p U x| ≤ M ^ p.m := by
  unfold fluxB4
  rw [abs_of_nonneg (Real.rpow_nonneg hU.1 _)]
  exact Real.rpow_le_rpow hU.1 hU.2 (le_trans zero_le_one p.hm)
/-- The three-case estimate (5.21)--(5.24), stated with its actual analytic
inputs.  In particular the singular `1 < m < 2` branch explicitly consumes
an *absolute* logarithmic derivative bound. -/
theorem fluxB2_abs_le_of_derivative_data
    (p : CMParams) {M Lu Blog t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hM : 0 ≤ M) (hLu : 0 ≤ Lu) (hBlog : 0 ≤ Blog)
    (hu : u t x ∈ Set.Icc (0 : ℝ) M)
    (hU : U x ∈ Set.Icc (0 : ℝ) M)
    (hUpos : 0 < U x)
    (hUx : |deriv U x| ≤ Lu)
    (hv : |deriv (v t) x| ≤ M ^ p.γ)
    (hlog : 1 < p.m → p.m < 2 → |deriv U x / U x| ≤ Blog) :
    |fluxB2 p u v U t x| ≤
      fluxB2BoundFromDerivativeData p M Lu Blog := by
  by_cases hm1 : p.m = 1
  · rw [fluxB2_eq_zero_of_m_eq_one p hm1]
    simpa using fluxB2BoundFromDerivativeData_nonneg p M Lu Blog
  · have hm1' : 1 < p.m := lt_of_le_of_ne p.hm (Ne.symm hm1)
    by_cases hm2 : 2 ≤ p.m
    · have hlarge := fluxB2_abs_le_of_two_le_m p hm2 hM hu hU
          hLu hUx hv
      exact hlarge.trans <|
        le_trans (le_max_left _ _) (le_max_right _ _)
    · have hm2' : p.m < 2 := lt_of_not_ge hm2
      have hintermediate := fluxB2_abs_le_of_one_lt_m_of_m_lt_two
        p hm1' hm2' hM hBlog hu.1 hUpos hU.2 hv (hlog hm1' hm2')
      exact hintermediate.trans <|
        le_trans (le_max_right _ _) (le_max_right _ _)
/-- All four coefficient bounds required by the corrected Section 5 energy
estimate.  This theorem is deliberately chi-agnostic; the only nonlinear
profile inputs are the two derivative bounds displayed in its hypotheses. -/
theorem coefficientBounds_of_derivative_data
    (p : CMParams) {M Lu Blog t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U : ℝ → ℝ}
    (hM : 0 ≤ M) (hLu : 0 ≤ Lu) (hBlog : 0 ≤ Blog)
    (hu : u t x ∈ Set.Icc (0 : ℝ) M)
    (hU : U x ∈ Set.Icc (0 : ℝ) M)
    (hUpos : 0 < U x)
    (hv : |deriv (v t) x| ≤ M ^ p.γ)
    (hUx : |deriv U x| ≤ Lu)
    (hlog : 1 < p.m → p.m < 2 → |deriv U x / U x| ≤ Blog) :
    |fluxB1 p u v t x| ≤ fluxB1Cap p M ∧
      |fluxB2 p u v U t x| ≤
        fluxB2BoundFromDerivativeData p M Lu Blog ∧
      |fluxB3 p U x| ≤ p.m * M ^ (p.m - 1) * Lu ∧
      |fluxB4 p U x| ≤ M ^ p.m := by
  exact ⟨fluxB1_abs_le p hM hu hv,
    fluxB2_abs_le_of_derivative_data p hM hLu hBlog hu hU hUpos hUx hv hlog,
    fluxB3_abs_le_raw p hM hU hUx,
    fluxB4_abs_le p hM hU⟩
/-- The speed-independent coefficient producer with the common population
bound left explicit.  This is the form used in the paper after choosing
`M > MChi` from the eventual limsup estimate. -/
theorem coefficientBounds_of_barrier_speed_common_bound
    (p : CMParams) {M c sigma t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsigma : 0 < sigma) (hχ : p.χ ≠ 0)
    (hspeed : remark5SpeedCondition p c sigma)
    (hbarrierSpeed : waveMonotoneBarrierSpeed p < c)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hMChiM : MChi p ≤ M)
    (hu : u t x ∈ Set.Icc (0 : ℝ) M)
    (hv : |deriv (v t) x| ≤ M ^ p.γ) :
    let Lu := remark51MPrime p / remark5ChiSigma p sigma
    |fluxB1 p u v t x| ≤ fluxB1Cap p M ∧
      |fluxB2 p u v U t x| ≤
        fluxB2BoundFromDerivativeData p M Lu 1 ∧
      |fluxB3 p U x| ≤ p.m * M ^ (p.m - 1) * Lu ∧
      |fluxB4 p U x| ≤ M ^ p.m := by
  let Lu := remark51MPrime p / remark5ChiSigma p sigma
  have hMChiPos : 0 < MChi p :=
    lt_of_lt_of_le (hbound.pos 0) (hbound.le_MChi 0)
  have hM : 0 ≤ M := hMChiPos.le.trans hMChiM
  have hLu : 0 ≤ Lu := by
    dsimp [Lu]
    exact div_nonneg (remark51MPrime_nonneg_of_MChi_pos p hMChiPos)
      (remark5ChiSigma_nonneg p sigma)
  have hU : U x ∈ Set.Icc (0 : ℝ) M :=
    ⟨(hTW.U_pos x).le, (hbound.le_MChi x).trans hMChiM⟩
  have hUx : |deriv U x| ≤ Lu := by
    dsimp [Lu]
    exact remark_5_1_smooth_part1 p c sigma hsigma hχ hspeed U V
      hTW hbound hreg.U_diff hreg.V_deriv_diff hreg.deriv_U_cont
      hreg.deriv_U_diff hreg.deriv_U_tendszero hreg.V_nn hreg.V_bound x
  have hlog : 1 < p.m → p.m < 2 →
      |deriv U x / U x| ≤ (1 : ℝ) := by
    intro _ _
    exact abs_waveLogDerivative_le_one_of_barrier_speed p hbarrierSpeed
      hTW hreg hbound x
  exact coefficientBounds_of_derivative_data p hM hLu
    zero_le_one hu hU (hTW.U_pos x) hv hUx hlog
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
theorem commonBounds_nonneg
    (p : CMParams) {M : ℝ} (hM : 0 ≤ M) (hMChi : 0 < MChi p) :
    0 ≤ commonB1 p M ∧ 0 ≤ commonB2 p M ∧
      0 ≤ commonB3 p M ∧ 0 ≤ commonB4 p M ∧
      0 ≤ commonResolverK p M := by
  have hLu := concreteLu_nonneg p hMChi
  have hB1 : 0 ≤ commonB1 p M :=
    fluxB1Cap_nonneg p hM
  have hB2 : 0 ≤ commonB2 p M :=
    fluxB2BoundFromDerivativeData_nonneg p M (concreteLu p) 1
  have hB3 : 0 ≤ commonB3 p M := by
    unfold commonB3
    exact mul_nonneg
      (mul_nonneg (le_trans zero_le_one p.hm)
        (Real.rpow_nonneg hM _)) hLu
  have hB4 : 0 ≤ commonB4 p M := by
    exact Real.rpow_nonneg hM _
  have hK : 0 ≤ commonResolverK p M := by
    unfold commonResolverK correctedResolverCapFactor
    positivity
  exact ⟨hB1, hB2, hB3, hB4, hK⟩
theorem correctedCStarStar_remark_le (p : CMParams) :
    remarkSpeedThreshold p ≤ correctedCStarStar p p.χ := by
  rw [correctedCStarStar_value]
  exact (le_max_left _ _).trans (le_max_right _ _)
theorem correctedCStarStar_barrier_le (p : CMParams) :
    waveMonotoneBarrierSpeed p ≤ correctedCStarStar p p.χ := by
  rw [correctedCStarStar_value]
  exact (le_max_left _ _).trans <|
    (le_max_right _ _).trans (le_max_right _ _)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
theorem remark5SpeedCondition_of_correctedCStarStar_lt
    (p : CMParams) {c : ℝ}
    (hc : correctedCStarStar p p.χ < c) :
    remark5SpeedCondition p c waveSigma := by
  unfold remark5SpeedCondition
  exact (correctedCStarStar_remark_le p).trans_lt hc
theorem barrierSpeed_lt_of_correctedCStarStar_lt
    (p : CMParams) {c : ℝ}
    (hc : correctedCStarStar p p.χ < c) :
    waveMonotoneBarrierSpeed p < c :=
  (correctedCStarStar_barrier_le p).trans_lt hc
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A nonnegative continuous scalar field has a measurable arbitrary real
power.  This auxiliary statement also covers the negative exponent occurring
in the secant derivative when `1 < m < 2`. -/
theorem measurable_rpow_const_of_continuous_nonneg
    {f : ℝ → ℝ} (hf : Continuous f) (hfnn : ∀ x, 0 ≤ f x)
    (q : ℝ) : Measurable (fun x => f x ^ q) := by
  by_cases hq : q = 0
  · subst q
    simpa only [Real.rpow_zero] using measurable_const
  · have hpoint : (fun x => f x ^ q) = fun x =>
        if f x = 0 then 0 else Real.exp (Real.log (f x) * q) := by
      funext x
      by_cases hx : f x = 0
      · rw [hx, Real.zero_rpow hq, if_pos rfl]
      · rw [if_neg hx, Real.rpow_def_of_pos (lt_of_le_of_ne
          (hfnn x) (Ne.symm hx))]
    rw [hpoint]
    exact Measurable.ite
      (measurableSet_eq_fun hf.measurable measurable_const)
      measurable_const
      (Real.measurable_exp.comp
        ((Real.measurable_log.comp hf.measurable).mul_const q))
/-- Spatial measurability of the paper's secant coefficient follows from
continuity and nonnegativity of its two profiles. -/
theorem meanA_measurable_of_continuous_nonneg
    (beta : ℝ) {u : ℝ → ℝ → ℝ} {U : ℝ → ℝ} {t : ℝ}
    (hu : Continuous (u t)) (hU : Continuous U)
    (hu0 : ∀ x, 0 ≤ u t x) (hU0 : ∀ x, 0 ≤ U x) :
    Measurable (meanA beta u U t) := by
  unfold meanA meanCoefficient
  exact Measurable.ite
    (measurableSet_eq_fun hu.measurable hU.measurable)
    (measurable_const.mul
      (measurable_rpow_const_of_continuous_nonneg hu hu0 (beta - 1)))
    (((measurable_rpow_const_of_continuous_nonneg hu hu0 beta).sub
      (measurable_rpow_const_of_continuous_nonneg hU hU0 beta)).div
        (hu.measurable.sub hU.measurable))
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
open Chemotaxis

theorem solution
    (p : CMParams) {M T eta c a b Hu Blog : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    {EW EWx HW HWx : ℝ}
    {W X : ℝ → WholeLineRealL2}
    (hab : a ≤ b) (hdiam : b - a ≤ 1)
    (ha : 0 < a) (hbT : b < T)
    (hM : 1 ≤ M) (heta : 0 < eta) (heta1 : eta < 1)
    (hsol : IsClassicalSolution p T u v)
    (hchi : p.χ ≠ 0)
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hMChi : MChi p ≤ M)
    (hu2 : ∀ q ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c u q))
    (hv2 : ∀ q ∈ Set.Icc a b, ContDiff ℝ 2 (coMovingPath c v q))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huM : ∀ q ∈ Set.Icc a b, ∀ x,
      coMovingPath c u q x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : ∀ q ∈ Set.Icc a b,
      coMovingPath c v q = frozenElliptic p (coMovingPath c u q))
    (hHu : 0 ≤ Hu)
    (huHolder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ x,
      |coMovingPath c u s x - coMovingPath c u t x| ≤
        Hu * |s - t| ^ (1 / 2 : ℝ))
    (hBlog : 0 ≤ Blog)
    (hlog : ∀ x, |deriv U x / U x| ≤ Blog)
    (hF_sq_phys : ∀ q ∈ Set.Icc a b, Integrable (fun x =>
      weightedGeneratorForcing p eta
        (coMovingPath c u) (coMovingPath c v) U V q x ^ 2) volume)
    (hEW : 0 ≤ EW) (hEWx : 0 ≤ EWx)
    (hHW : 0 ≤ HW) (hHWx : 0 ≤ HWx)
    (hWrep : ∀ q ∈ Set.Icc a b,
      (((W q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulation eta (coMovingPath c u) U q))
    (hXrep : ∀ q ∈ Set.Icc a b,
      (((X q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
        weightedPopulationX eta (coMovingPath c u) U q))
    (hWnorm : ∀ q ∈ Set.Icc a b, ‖W q‖ ≤ EW)
    (hXnorm : ∀ q ∈ Set.Icc a b, ‖X q‖ ≤ EWx)
    (hWmod : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖W s - W t‖ ≤ HW * |s - t| ^ forcingTimeExponent p)
    (hXmod : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖X s - X t‖ ≤ HWx * |s - t| ^ forcingTimeExponent p) :
    ∃ H : ℝ, 0 ≤ H ∧
      (∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
        ‖weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab s -
            weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab t‖ ≤
          H * |s - t| ^ forcingTimeExponent p) ∧
      Continuous
        (weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
          p eta c u v U V hab) ∧
      ∀ q ∈ Set.Icc a b,
        (((weightedGeneratorForcingNaturalPositiveWindowL2Trajectory
              p eta c u v U V hab q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume]
          weightedGeneratorForcing p eta
            (coMovingPath c u) (coMovingPath c v) U V q) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hMChiPos : 0 < MChi p :=
    lt_of_lt_of_le (hbound.pos 0) (hbound.le_MChi 0)
  have hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M := fun x =>
    ⟨(hTW.U_pos x).le, (hbound.le_MChi x).trans hMChi⟩
  have hUpos : ∀ x, 0 < U x := hTW.U_pos
  have hVEq : V = frozenElliptic p U :=
    IsTravelingWave.V_eq_frozenElliptic_full hTW hbound hreg
  have huC : ∀ q ∈ Set.Icc a b, IsCUnifBdd (coMovingPath c u q) := by
    intro q hq
    refine ⟨(hu2 q hq).continuous, ⟨M, fun x => ?_⟩⟩
    rw [abs_of_nonneg (huM q hq x).1]
    exact (huM q hq x).2
  have hUC : IsCUnifBdd U :=
    U_isCUnifBdd_of_continuous hbound hreg.U_cont
  have hgamma0 : 0 ≤ p.γ := zero_le_one.trans p.hγ
  have hvUpper : ∀ q ∈ Set.Icc a b, ∀ x,
      coMovingPath c v q x ≤ M ^ p.γ := by
    intro q hq x
    rw [hvEq q hq]
    exact frozenElliptic_le_of_rpow_le p (Real.rpow_nonneg hM0 _)
      (hu2 q hq).continuous (fun y => (huM q hq y).1)
      (fun y => Real.rpow_le_rpow (huM q hq y).1 (huM q hq y).2 hgamma0) x
  have hvM : ∀ q ∈ Set.Icc a b, ∀ x,
      coMovingPath c v q x ∈ Set.Icc (0 : ℝ) (M ^ p.γ) := by
    intro q hq x
    constructor
    · rw [hvEq q hq]
      exact frozenElliptic_nonneg p (fun y => (huM q hq y).1) x
    · exact hvUpper q hq x
  have hvDeriv : ∀ q ∈ Set.Icc a b, ∀ x,
      |deriv (coMovingPath c v q) x| ≤ M ^ p.γ := by
    intro q hq x
    have hx := hvUpper q hq x
    rw [hvEq q hq] at hx ⊢
    exact (frozenElliptic_deriv_abs_le p (huC q hq)
      (fun y => (huM q hq y).1) x).trans hx
  have hspeed := remark5SpeedCondition_of_correctedCStarStar_lt p hc
  have hbarrier := barrierSpeed_lt_of_correctedCStarStar_lt p hc
  have hcoeff : ∀ q ∈ Set.Icc a b, ∀ x,
      |fluxB1 p (coMovingPath c u) (coMovingPath c v) q x| ≤
          commonB1 p M ∧
        |fluxB2 p (coMovingPath c u) (coMovingPath c v) U q x| ≤
          commonB2 p M ∧
        |fluxB3 p U x| ≤ commonB3 p M ∧
        |fluxB4 p U x| ≤ commonB4 p M := by
    intro q hq x
    have hx := coefficientBounds_of_barrier_speed_common_bound p
      (sigma := waveSigma) (t := q) (x := x)
      (by norm_num [waveSigma]) hchi hspeed hbarrier hTW hreg hbound
      hMChi (huM q hq x) (hvDeriv q hq x)
    simpa only [commonB1, commonB2, commonB3,
      commonB4, concreteLu] using hx
  let K₁ : ℝ := commonB1 p M
  let K₂ : ℝ := commonB2 p M +
    (2 * p.m + p.γ) * M ^ (p.m + p.γ - 1) +
      |eta| * commonB1 p M
  let K₃ : ℝ := commonB3 p M
  let K₄ : ℝ := commonB4 p M + |eta| * commonB3 p M
  let KR : ℝ := 1 + (1 + p.α) * M ^ p.α
  obtain ⟨hCommon1, hCommon2, hCommon3, hCommon4, _hResolver⟩ :=
    commonBounds_nonneg p hM0 hMChiPos
  have hzeroBudget :
      0 ≤ (2 * p.m + p.γ) * M ^ (p.m + p.γ - 1) := by
    exact mul_nonneg (by linarith [p.hm, p.hγ]) (Real.rpow_nonneg hM0 _)
  have hK₁ : 0 ≤ K₁ := hCommon1
  have hK₂ : 0 ≤ K₂ := by
    dsimp only [K₂]
    positivity
  have hK₃ : 0 ≤ K₃ := hCommon3
  have hK₄ : 0 ≤ K₄ := by
    dsimp only [K₄]
    positivity
  have hKR : 0 ≤ KR := by
    dsimp only [KR]
    exact add_nonneg zero_le_one
      (mul_nonneg (by linarith [p.hα]) (Real.rpow_nonneg hM0 _))
  have hB₁_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |fluxB1 p (coMovingPath c u) (coMovingPath c v) q x| ≤ K₁ :=
    fun q hq x => (hcoeff q hq x).1
  have hB₂_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |weightedFluxPopulationCoefficient p eta
        (coMovingPath c u) (coMovingPath c v) U q x| ≤ K₂ := by
    intro q hq x
    have hz := correctedChemZeroCoefficient_abs_le p hM0
      (huM q hq x) (hUM x) (hvM q hq x)
    dsimp only [weightedFluxPopulationCoefficient, K₂]
    calc
      |fluxB2 p (coMovingPath c u) (coMovingPath c v) U q x +
            correctedChemZeroCoefficient p
              (coMovingPath c u) (coMovingPath c v) U q x -
          eta * fluxB1 p (coMovingPath c u) (coMovingPath c v) q x| ≤
          |fluxB2 p (coMovingPath c u) (coMovingPath c v) U q x| +
              |correctedChemZeroCoefficient p
                (coMovingPath c u) (coMovingPath c v) U q x| +
            |eta * fluxB1 p (coMovingPath c u) (coMovingPath c v) q x| := by
          exact (abs_sub _ _).trans
            (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ commonB2 p M +
              (2 * p.m + p.γ) * M ^ (p.m + p.γ - 1) +
            |eta| * commonB1 p M := by
          rw [abs_mul]
          exact add_le_add
            (add_le_add (hcoeff q hq x).2.1 hz)
            (mul_le_mul_of_nonneg_left (hcoeff q hq x).1 (abs_nonneg eta))
  have hB₃_bound : ∀ x, |fluxB3 p U x| ≤ K₃ :=
    fun x => (hcoeff a ⟨le_rfl, hab⟩ x).2.2.1
  have hB₄_bound : ∀ x,
      |weightedFluxSignalCoefficient p eta U x| ≤ K₄ := by
    intro x
    dsimp only [weightedFluxSignalCoefficient, K₄]
    calc
      |fluxB4 p U x - eta * fluxB3 p U x| ≤
          |fluxB4 p U x| + |eta * fluxB3 p U x| := abs_sub _ _
      _ ≤ commonB4 p M + |eta| * commonB3 p M := by
        rw [abs_mul]
        exact add_le_add (hcoeff a ⟨le_rfl, hab⟩ x).2.2.2
          (mul_le_mul_of_nonneg_left
            (hcoeff a ⟨le_rfl, hab⟩ x).2.2.1 (abs_nonneg eta))
  have hR_bound : ∀ q ∈ Set.Icc a b, ∀ x,
      |1 - meanA (1 + p.α) (coMovingPath c u) U q x| ≤ KR := by
    intro q hq x
    have hA := meanCoefficient_abs_le
      (show 1 ≤ 1 + p.α by linarith [p.hα]) hM0
      (huM q hq x) (hUM x)
    have hA' :
        |meanA (1 + p.α) (coMovingPath c u) U q x| ≤
          (1 + p.α) * M ^ p.α := by
      simpa only [meanA, add_sub_cancel_left] using hA
    dsimp only [KR]
    calc
      |1 - meanA (1 + p.α) (coMovingPath c u) U q x| ≤
          |(1 : ℝ)| + |meanA (1 + p.α) (coMovingPath c u) U q x| :=
        abs_sub _ _
      _ ≤ 1 + (1 + p.α) * M ^ p.α := by
        rw [abs_one]
        linarith
  have hB₁_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (fluxB1 p (coMovingPath c u) (coMovingPath c v) q) volume := by
    intro q hq
    unfold fluxB1
    exact ((measurable_const.mul
      ((hv2 q hq).continuous_deriv (by norm_num)).measurable).mul
        ((Real.continuous_rpow_const (sub_nonneg.mpr p.hm)).comp
          (hu2 q hq).continuous).measurable).aestronglyMeasurable
  have hB₂_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (weightedFluxPopulationCoefficient p eta
        (coMovingPath c u) (coMovingPath c v) U q) volume := by
    intro q hq
    have hAm1 := meanA_measurable_of_continuous_nonneg (p.m - 1)
      (hu2 q hq).continuous hU2.continuous
      (fun x => (huM q hq x).1) (fun x => (hUM x).1)
    have hAm := meanA_measurable_of_continuous_nonneg p.m
      (hu2 q hq).continuous hU2.continuous
      (fun x => (huM q hq x).1) (fun x => (hUM x).1)
    have hAmg := meanA_measurable_of_continuous_nonneg (p.m + p.γ)
      (hu2 q hq).continuous hU2.continuous
      (fun x => (huM q hq x).1) (fun x => (hUM x).1)
    have hB1m : Measurable
        (fluxB1 p (coMovingPath c u) (coMovingPath c v) q) := by
      unfold fluxB1
      exact (measurable_const.mul
        ((hv2 q hq).continuous_deriv (by norm_num)).measurable).mul
          ((Real.continuous_rpow_const (sub_nonneg.mpr p.hm)).comp
            (hu2 q hq).continuous).measurable
    have hB2m : Measurable
        (fluxB2 p (coMovingPath c u) (coMovingPath c v) U q) := by
      unfold fluxB2
      exact (((measurable_const.mul
        (hU2.continuous_deriv (by norm_num)).measurable).mul
          ((hv2 q hq).continuous_deriv (by norm_num)).measurable).mul hAm1)
    unfold weightedFluxPopulationCoefficient
    unfold correctedChemZeroCoefficient
    exact ((hB2m.add
      (((hv2 q hq).continuous.measurable.mul hAm).sub hAmg)).sub
        (measurable_const.mul hB1m)).aestronglyMeasurable
  have hB₃_meas : AEStronglyMeasurable (fluxB3 p U) volume := by
    unfold fluxB3
    exact ((measurable_const.mul
      ((Real.continuous_rpow_const (sub_nonneg.mpr p.hm)).comp
        hU2.continuous).measurable).mul
          (hU2.continuous_deriv (by norm_num)).measurable).aestronglyMeasurable
  have hB₄_meas : AEStronglyMeasurable
      (weightedFluxSignalCoefficient p eta U) volume := by
    have hB3m : Measurable (fluxB3 p U) := by
      unfold fluxB3
      exact (measurable_const.mul
        (((Real.continuous_rpow_const (sub_nonneg.mpr p.hm)).comp
          hU2.continuous).measurable)).mul
            (hU2.continuous_deriv (by norm_num)).measurable
    have hB4m : Measurable (fluxB4 p U) := by
      unfold fluxB4
      exact ((Real.continuous_rpow_const (zero_le_one.trans p.hm)).comp
        hU2.continuous).measurable
    unfold weightedFluxSignalCoefficient
    exact (hB4m.sub (measurable_const.mul hB3m)).aestronglyMeasurable
  have hR_meas : ∀ q ∈ Set.Icc a b, AEStronglyMeasurable
      (fun x => 1 - meanA (1 + p.α) (coMovingPath c u) U q x) volume := by
    intro q hq
    exact (measurable_const.sub
      (meanA_measurable_of_continuous_nonneg (1 + p.α)
        (hu2 q hq).continuous hU2.continuous
        (fun x => (huM q hq x).1) (fun x => (hUM x).1))).aestronglyMeasurable
  exact
    exists_weightedForcingWindow_holder_data_of_population_H1_trajectories_and_coefficient_data
      p hab hdiam ha hbT hM heta heta1 hsol hTW hu2 hv2 hU2 hV2
      huC hUC huM hUM hUpos hvEq hVEq hHu huHolder hBlog hlog
      hK₁ hK₂ hK₃ hK₄ hKR
      hB₁_bound hB₂_bound hB₃_bound hB₄_bound hR_bound
      hB₁_meas hB₂_meas hB₃_meas hB₄_meas hR_meas
      hF_sq_phys hEW hEWx hHW hHWx hWrep hXrep hWnorm hXnorm hWmod hXmod
