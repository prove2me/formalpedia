-- Prove2me | solution 1 for Chemotaxis.Paper1.waveStaticNaturalData_of_wave
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:53:32.902654+00:00
-- url     : https://prove2.me/submissions/ef2e946c-ed64-4f89-8310-77faae773856

import Definitions.hex_a8.hex_72.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityWaveStaticNatural
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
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
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Product differentiation plus the elliptic equation realizes the
chemotactic flux derivative.  The `C¹/C²` assumptions are explicit because
the minimal `IsClassicalSolution` structure records only first spatial
differentiability. -/
theorem fluxDerivative_realization
    (p : CMParams) {f g : ℝ → ℝ} {x : ℝ}
    (hf1 : ContDiff ℝ 1 f) (hg2 : ContDiff ℝ 2 g)
    (hell : iteratedDeriv 2 g x - g x + (f x) ^ p.γ = 0) :
    deriv (fun y => (f y) ^ p.m * deriv g y) x =
      p.m * (f x) ^ (p.m - 1) * deriv f x * deriv g x +
        (f x) ^ p.m * (g x - (f x) ^ p.γ) := by
  have hf_diff : Differentiable ℝ f :=
    (contDiff_one_iff_deriv.mp hf1).1
  have hg2' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) g := by
    have hsimpa := hg2
    exact hsimpa
  have hgd1 : ContDiff ℝ 1 (deriv g) :=
    (contDiff_succ_iff_deriv.mp hg2').2.2
  have hgd_diff : Differentiable ℝ (deriv g) :=
    (contDiff_one_iff_deriv.mp hgd1).1
  have hpow :
      HasDerivAt (fun y => (f y) ^ p.m)
        (deriv f x * p.m * (f x) ^ (p.m - 1)) x :=
    (hf_diff x).hasDerivAt.rpow_const (Or.inr p.hm)
  have hprod := hpow.mul (hgd_diff x).hasDerivAt
  have hiter : iteratedDeriv 2 g x = deriv (deriv g) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_one]
  have hsecond : deriv (deriv g) x = g x - (f x) ^ p.γ := by
    rw [hiter] at hell
    linarith
  have hfun :
      (fun y => (f y) ^ p.m * deriv g y) =
        (fun y => (f y) ^ p.m) * deriv g := by
    funext y
    rfl
  rw [hfun, hprod.deriv, hsecond]
  ring
/-- The traveling-wave flux realization supplied by profile `C¹/C²`
regularity. -/
theorem waveFluxDerivative_realization
    (p : CMParams) {c x : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V)
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    deriv (fun y => (U y) ^ p.m * deriv V y) x =
      p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
        (U x) ^ p.m * (V x - (U x) ^ p.γ) :=
  fluxDerivative_realization p hU1 hV2 (hTW.ode_V x)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
theorem wholeLineLogisticSource_continuous
    (p : CMParams) {u : ℝ → ℝ} (hu : Continuous u) :
    Continuous (wholeLineLogisticSource p u) := by
  unfold wholeLineLogisticSource reactionFun
  exact hu.mul
    (continuous_const.sub
      ((Real.continuous_rpow_const (by linarith [p.hα])).comp hu))
theorem wholeLineCauchyShiftedReaction_continuous
    (p : CMParams) {u : ℝ → ℝ} (hu : Continuous u) :
    Continuous (wholeLineCauchyShiftedReaction p u) :=
  hu.add (wholeLineLogisticSource_continuous p hu)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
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
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped Topology Interval
open intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
/-- Arbitrary spatial translation also commutes with the kernel-gradient
operator. -/
theorem wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
    (t d : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wholeLineCauchyHeatGradOp t f (x + d) =
      wholeLineCauchyHeatGradOp t (fun y => f (y + d)) x := by
  unfold wholeLineCauchyHeatGradOp
  let g : ℝ → ℝ := fun y => Real.exp (-t) *
    (deriv (fun z : ℝ => heatKernel t (z - y)) (x + d) * f y)
  have hshift := integral_add_right_eq_self (μ := volume) g d
  rw [show (∫ y : ℝ, Real.exp (-t) *
      (deriv (fun z : ℝ => heatKernel t (z - y)) (x + d) * f y)) =
      ∫ y : ℝ, g y by rfl]
  rw [← hshift]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  dsimp [g]
  rw [deriv_heatKernel_translated_left_global,
    deriv_heatKernel_translated_left_global]
  congr 2
  ring_nf
/-- Exact stationary balance for the moving generator. -/
theorem wholeLineTravelingWave_movingGenerator_balance
    (p : CMParams) {c x : ℝ} {U V : ℝ → ℝ}
    (hTW : IsTravelingWave p c U V) :
    deriv (deriv U) x + c * deriv U x - U x +
      wholeLineTravelingWaveShiftedSource p U V x = 0 := by
  have hode := hTW.ode_U x
  have hiter : iteratedDeriv 2 U = deriv (deriv U) := by
    rw [show 2 = 1 + 1 by norm_num, iteratedDeriv_succ]
    rw [show 1 = 0 + 1 by norm_num, iteratedDeriv_succ]
    rfl
  rw [hiter] at hode
  change deriv (deriv U) x + c * deriv U x -
      p.χ * deriv (fun y => (U y) ^ p.m * deriv V y) x +
      U x * (1 - (U x) ^ p.α) = 0 at hode
  unfold wholeLineTravelingWaveShiftedSource wholeLineTravelingWaveFlux
    wholeLineCauchyShiftedReaction wholeLineLogisticSource reactionFun
  linear_combination hode
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The signal component of a regular traveling wave is `C²`; continuity
of its second derivative follows directly from the elliptic wave ODE. -/
theorem TravelingWaveRegularity.V_contDiff_two
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V)
    (hTW : IsTravelingWave p c U V) :
    ContDiff ℝ 2 V := by
  have hVdiff : Differentiable ℝ V := hreg.V_diff
  have hVderivDiff : Differentiable ℝ (deriv V) := hreg.V_deriv_diff
  have hsecondEq : deriv (deriv V) = fun x => V x - (U x) ^ p.γ := by
    funext x
    have hiD2 : iteratedDeriv 2 V x = deriv (deriv V) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one]
    have hode := hTW.ode_V x
    rw [hiD2] at hode
    linarith
  have hsecondCont : Continuous (deriv (deriv V)) := by
    rw [hsecondEq]
    exact hVdiff.continuous.sub
      (hreg.U_cont.rpow_const
        (fun _ => Or.inr (by linarith [p.hγ] : 0 ≤ p.γ)))
  have hderivC1 : ContDiff ℝ 1 (deriv V) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hVderivDiff, hsecondCont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hVdiff, by simp, hderivC1⟩
/-- The population component of a regular traveling wave is `C²`; the
wave equation realizes its second derivative as a continuous lower-order
expression. -/
theorem TravelingWaveRegularity.U_contDiff_two
    {p : CMParams} {c : ℝ} {U V : ℝ → ℝ}
    (hreg : TravelingWaveRegularity p c U V)
    (hTW : IsTravelingWave p c U V) :
    ContDiff ℝ 2 U := by
  have hUdiff : Differentiable ℝ U := hreg.U_diff
  have hVdiff : Differentiable ℝ V := hreg.V_diff
  have hVderivDiff : Differentiable ℝ (deriv V) := hreg.V_deriv_diff
  have hVxcont : Continuous (deriv V) := hVderivDiff.continuous
  have hU0 : ∀ x, 0 ≤ U x := fun x => (hTW.U_pos x).le
  have hsecondEq : deriv (deriv U) = fun x =>
      -(c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) * deriv U x +
        (p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ) -
          U x * (1 - (U x) ^ p.α)) := by
    funext x
    have hchem := wave_chemotaxis_deriv_expand p (hreg.U_diff x)
      (hreg.V_deriv_diff x) (hU0 x)
      (by have := hTW.ode_V x; linarith)
    have hiD2 : iteratedDeriv 2 U x = deriv (deriv U) x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one]
    have hode := hTW.ode_U x
    rw [hchem, hiD2] at hode
    linarith
  have hpowm1 : Continuous (fun x => (U x) ^ (p.m - 1)) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hm] : 0 ≤ p.m - 1))
  have hpowm : Continuous (fun x => (U x) ^ p.m) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hm] : 0 ≤ p.m))
  have hpowgamma : Continuous (fun x => (U x) ^ p.γ) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hγ] : 0 ≤ p.γ))
  have hpowalpha : Continuous (fun x => (U x) ^ p.α) :=
    hreg.U_cont.rpow_const
      (fun _ => Or.inr (by linarith [p.hα] : 0 ≤ p.α))
  have hsecondCont : Continuous (deriv (deriv U)) := by
    rw [hsecondEq]
    have hchemCoeff : Continuous (fun x =>
        p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) :=
      (((continuous_const.mul continuous_const).mul hpowm1).mul hVxcont)
    have hdrift : Continuous (fun x =>
        c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) :=
      continuous_const.sub hchemCoeff
    have hfirst : Continuous (fun x =>
        -(c - p.χ * p.m * (U x) ^ (p.m - 1) * deriv V x) *
          deriv U x) :=
      hdrift.neg.mul hreg.deriv_U_cont
    have hsignal : Continuous (fun x => V x - (U x) ^ p.γ) :=
      hVdiff.continuous.sub hpowgamma
    have hchem : Continuous (fun x =>
        p.χ * (U x) ^ p.m * (V x - (U x) ^ p.γ)) :=
      (continuous_const.mul hpowm).mul hsignal
    have honeMinus : Continuous (fun x => 1 - (U x) ^ p.α) :=
      continuous_const.sub hpowalpha
    have hreaction : Continuous (fun x => U x * (1 - (U x) ^ p.α)) :=
      hreg.U_cont.mul honeMinus
    exact hfirst.add (hchem.sub hreaction)
  have hderivC1 : ContDiff ℝ 1 (deriv U) := by
    rw [contDiff_one_iff_deriv]
    exact ⟨hreg.deriv_U_diff, hsecondCont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hUdiff, by simp, hderivC1⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
/-- The moving-frame heat-gradient history of a bounded continuous stationary
flux is interval-integrable.  The proof freezes the observation point at the
final time, shifts the source, and then reverses time. -/
theorem movingFrameHeatGradOp_waveFlux_intervalIntegrable
    (p : CMParams) {c q : ℝ} {U V : ℝ → ℝ}
    (hq : 0 < q)
    (hflux_cont : Continuous (wholeLineTravelingWaveFlux p U V))
    (hK : 0 ≤ waveFluxBound p)
    (hflux : ∀ y,
      |wholeLineTravelingWaveFlux p U V y| ≤ waveFluxBound p)
    (x : ℝ) :
    IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 q := by
  let Flux : ℝ → ℝ := wholeLineTravelingWaveFlux p U V
  let F : ℝ → ℝ → ℝ := fun s y => Flux (y - c * s)
  have hFcont : Continuous (Function.uncurry F) := by
    dsimp only [F, Function.uncurry, Flux]
    exact hflux_cont.comp
      (continuous_snd.sub (continuous_const.mul continuous_fst))
  have hraw : IntervalIntegrable
      (fun s : ℝ => wholeLineCauchyHeatGradOp (q - s) (F s)
        (x + c * q)) volume 0 q := by
    apply wholeLineHeatGradOp_intervalIntegrable_of_jointMeasurable
      hq hK hFcont.aestronglyMeasurable
    · intro s _hs y
      simpa only [F, Flux] using hflux (y - c * s)
  have hreflected : IntervalIntegrable
      (fun s : ℝ => movingFrameHeatGradOp c (q - s)
        (wholeLineTravelingWaveFlux p U V) x) volume 0 q := by
    apply hraw.congr_ae
    filter_upwards with s
    unfold movingFrameHeatGradOp
    have hshift := wholeLineCauchyHeatGradOp_eval_shift_eq_input_shift
      (q - s) (-c * s) (wholeLineTravelingWaveFlux p U V) (x + c * q)
    rw [show x + c * (q - s) = x + c * q + -(c * s) by ring]
    simpa only [F, Flux, sub_eq_add_neg, neg_mul] using hshift.symm
  have hback := (hreflected.comp_sub_left q).symm
  simpa only [sub_self, sub_zero, sub_sub_cancel] using hback
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Function MeasureTheory Real Set
open Chemotaxis

theorem solution
    (p : CMParams) {c : ℝ} {U V : ℝ → ℝ}
    (hchi : p.χ ≠ 0)
    (hc : correctedCStarStar p p.χ < c)
    (hTW : IsTravelingWave p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hreg : TravelingWaveRegularity p c U V) :
    WaveStaticNaturalData p c U V := by
  have hM1 : 1 ≤ MChi p := MChi_ge_one_of_travelingWave hTW hbound
  have hM0 : 0 ≤ MChi p := zero_le_one.trans hM1
  have hMpos : 0 < MChi p := zero_lt_one.trans_le hM1
  have hm0 : 0 ≤ p.m := zero_le_one.trans p.hm
  have hm10 : 0 ≤ p.m - 1 := sub_nonneg.mpr p.hm
  have hgamma0 : 0 ≤ p.γ := zero_le_one.trans p.hγ
  have hD : 0 ≤ concreteLu p := concreteLu_nonneg p hMpos
  have hK : 0 ≤ waveFluxBound p := by
    unfold waveFluxBound
    positivity
  have hFD : 0 ≤ waveFluxDerivativeBound p := by
    unfold waveFluxDerivativeBound
    positivity
  have hB : 0 ≤ waveShiftedReactionBound p := by
    unfold waveShiftedReactionBound
    positivity
  have hE : 0 ≤ waveSecondDerivativeBound p c := by
    unfold waveSecondDerivativeBound
    positivity
  have hU2 : ContDiff ℝ 2 U := hreg.U_contDiff_two hTW
  have hV2 : ContDiff ℝ 2 V := hreg.V_contDiff_two hTW
  have hspeed := remark5SpeedCondition_of_correctedCStarStar_lt p hc
  have hbarrier := barrierSpeed_lt_of_correctedCStarStar_lt p hc
  have hlog : ∀ y, |deriv U y / U y| ≤ (1 : ℝ) :=
    abs_waveLogDerivative_le_one_of_barrier_speed
      p hbarrier hTW hreg hbound
  have hUd : ∀ y, |deriv U y| ≤ concreteLu p := by
    intro y
    simpa only [concreteLu] using
      remark_5_1_smooth_part1 p c waveSigma
        (by norm_num [waveSigma]) hchi hspeed U V hTW hbound
        hreg.U_diff hreg.V_deriv_diff hreg.deriv_U_cont
        hreg.deriv_U_diff hreg.deriv_U_tendszero hreg.V_nn hreg.V_bound y
  have hUIcc : ∀ y, U y ∈ Set.Icc (0 : ℝ) (MChi p) := fun y =>
    ⟨(hTW.U_pos y).le, hbound.le_MChi y⟩
  have hUpowm : ∀ y, (U y) ^ p.m ≤ (MChi p) ^ p.m := fun y =>
    Real.rpow_le_rpow (hUIcc y).1 (hUIcc y).2 hm0
  have hUpowm1 : ∀ y, (U y) ^ (p.m - 1) ≤
      (MChi p) ^ (p.m - 1) := fun y =>
    Real.rpow_le_rpow (hUIcc y).1 (hUIcc y).2 hm10
  have hUpowgamma : ∀ y, (U y) ^ p.γ ≤ (MChi p) ^ p.γ := fun y =>
    Real.rpow_le_rpow (hUIcc y).1 (hUIcc y).2 hgamma0
  have hVdiff : ∀ y, |V y - (U y) ^ p.γ| ≤ (MChi p) ^ p.γ := by
    intro y
    have hVle : V y ≤ (MChi p) ^ p.γ :=
      le_trans (le_abs_self (V y)) (hreg.V_bound y).1
    have hV0 := hreg.V_nn y
    have hUg0 : 0 ≤ (U y) ^ p.γ := Real.rpow_nonneg (hUIcc y).1 _
    rw [abs_le]
    constructor <;> linarith [hUpowgamma y]
  have hflux : ∀ y,
      |wholeLineTravelingWaveFlux p U V y| ≤ waveFluxBound p := by
    intro y
    unfold wholeLineTravelingWaveFlux waveFluxBound
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hUIcc y).1 _)]
    exact mul_le_mul (hUpowm y) (hreg.V_bound y).2
      (abs_nonneg _) (Real.rpow_nonneg hM0 _)
  have hfluxDiff : Differentiable ℝ
      (wholeLineTravelingWaveFlux p U V) := by
    intro y
    unfold wholeLineTravelingWaveFlux
    exact ((hreg.U_diff y).hasDerivAt.rpow_const (Or.inr p.hm)).differentiableAt.mul
      (hreg.V_deriv_diff y)
  have hflux_has : ∀ y, HasDerivAt
      (wholeLineTravelingWaveFlux p U V)
      (deriv (wholeLineTravelingWaveFlux p U V) y) y :=
    fun y => (hfluxDiff y).hasDerivAt
  have hfluxd : ∀ y,
      |deriv (wholeLineTravelingWaveFlux p U V) y| ≤
        waveFluxDerivativeBound p := by
    intro y
    change |deriv (fun y => (U y) ^ p.m * deriv V y) y| ≤
      waveFluxDerivativeBound p
    rw [waveFluxDerivative_realization p hTW
      (hU2.of_le (by norm_num)) hV2]
    apply (abs_add_le _ _).trans
    unfold waveFluxDerivativeBound
    apply add_le_add
    · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm0,
        abs_of_nonneg (Real.rpow_nonneg (hUIcc y).1 _)]
      exact mul_le_mul
        (mul_le_mul
          (mul_le_mul le_rfl (hUpowm1 y) (Real.rpow_nonneg (hUIcc y).1 _)
            hm0)
          (hUd y) (abs_nonneg _) (mul_nonneg hm0
            (Real.rpow_nonneg hM0 _)))
        (hreg.V_bound y).2 (abs_nonneg _)
        (mul_nonneg (mul_nonneg hm0 (Real.rpow_nonneg hM0 _)) hD)
    · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hUIcc y).1 _)]
      exact mul_le_mul (hUpowm y) (hVdiff y) (abs_nonneg _)
        (Real.rpow_nonneg hM0 _)
  have hfluxd_cont : Continuous
      (deriv (wholeLineTravelingWaveFlux p U V)) := by
    have heq : deriv (wholeLineTravelingWaveFlux p U V) = fun y =>
        p.m * (U y) ^ (p.m - 1) * deriv U y * deriv V y +
          (U y) ^ p.m * (V y - (U y) ^ p.γ) := by
      funext y
      exact waveFluxDerivative_realization p hTW
        (hU2.of_le (by norm_num)) hV2
    rw [heq]
    have hpowm1 : Continuous (fun y => (U y) ^ (p.m - 1)) :=
      (Real.continuous_rpow_const hm10).comp hreg.U_cont
    have hpowm : Continuous (fun y => (U y) ^ p.m) :=
      (Real.continuous_rpow_const hm0).comp hreg.U_cont
    have hpowgamma : Continuous (fun y => (U y) ^ p.γ) :=
      (Real.continuous_rpow_const hgamma0).comp hreg.U_cont
    exact (((continuous_const.mul hpowm1).mul hreg.deriv_U_cont).mul
      (hV2.continuous_deriv (by norm_num))).add
        (hpowm.mul (hV2.continuous.sub hpowgamma))
  have hflux_cont : Continuous (wholeLineTravelingWaveFlux p U V) :=
    hfluxDiff.continuous
  have hreact : ∀ y,
      |wholeLineCauchyShiftedReaction p U y| ≤
        waveShiftedReactionBound p := by
    intro y
    simpa only [waveShiftedReactionBound] using
      wholeLineCauchyShiftedReaction_abs_le p hM0 hUIcc y
  have hreact_cont : Continuous (wholeLineCauchyShiftedReaction p U) :=
    wholeLineCauchyShiftedReaction_continuous p hreg.U_cont
  have hUdd : ∀ y,
      |deriv (deriv U) y| ≤ waveSecondDerivativeBound p c := by
    intro y
    have hbal := wholeLineTravelingWave_movingGenerator_balance
      p hTW (x := y)
    have heq : deriv (deriv U) y =
        -(c * deriv U y) + U y -
          wholeLineTravelingWaveShiftedSource p U V y := by
      linarith
    rw [heq]
    calc
      |-(c * deriv U y) + U y -
          wholeLineTravelingWaveShiftedSource p U V y| ≤
          |c * deriv U y| + |U y| +
            |wholeLineTravelingWaveShiftedSource p U V y| := by
        exact (abs_sub _ _).trans (add_le_add
          (by simpa only [abs_neg] using abs_add_le (-(c * deriv U y)) (U y)) le_rfl)
      _ ≤ |c| * concreteLu p + MChi p +
          (|p.χ| * waveFluxDerivativeBound p +
            waveShiftedReactionBound p) := by
        apply add_le_add
        · apply add_le_add
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hUd y) (abs_nonneg c)
          · rw [abs_of_pos (hTW.U_pos y)]
            exact hbound.le_MChi y
        · unfold wholeLineTravelingWaveShiftedSource
          calc
            |-p.χ * deriv (wholeLineTravelingWaveFlux p U V) y +
                wholeLineCauchyShiftedReaction p U y| ≤
                |-p.χ * deriv (wholeLineTravelingWaveFlux p U V) y| +
                  |wholeLineCauchyShiftedReaction p U y| := abs_add_le _ _
            _ ≤ _ := by
              rw [abs_mul, abs_neg]
              exact add_le_add
                (mul_le_mul_of_nonneg_left (hfluxd y) (abs_nonneg p.χ))
                (hreact y)
      _ = waveSecondDerivativeBound p c := by
        unfold waveSecondDerivativeBound
        ring
  have hUddcont : Continuous (deriv (deriv U)) := by
    have hiter := hU2.continuous_iteratedDeriv 2 (by norm_num)
    have heq : iteratedDeriv 2 U = deriv (deriv U) := by
      rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ,
        iteratedDeriv_one]
    simpa only [heq] using hiter
  have hgrad_int : ∀ q, 0 < q → ∀ x, IntervalIntegrable
      (fun r : ℝ => movingFrameHeatGradOp c r
        (wholeLineTravelingWaveFlux p U V) x) volume 0 q := by
    intro q hq x
    exact movingFrameHeatGradOp_waveFlux_intervalIntegrable
      p hq hflux_cont hK hflux x
  exact
    { hBlog := zero_le_one
      hD := hD
      hE := hE
      hKflux := hK
      hFD := hFD
      hB := hB
      hlog := hlog
      hUd := hUd
      hUdd := hUdd
      hUddcont := hUddcont
      hflux := hflux
      hfluxd := hfluxd
      hflux_has := hflux_has
      hfluxd_cont := hfluxd_cont
      hreact := hreact
      hreact_cont := hreact_cont
      hgrad_int := hgrad_int }
