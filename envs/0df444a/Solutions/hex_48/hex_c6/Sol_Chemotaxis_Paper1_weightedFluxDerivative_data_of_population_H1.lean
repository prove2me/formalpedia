-- Prove2me | solution 1 for Chemotaxis.Paper1.weightedFluxDerivative_data_of_population_H1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:17:37.688176+00:00
-- url     : https://prove2.me/submissions/4e7afbc8-4b4d-4c06-a426-7177c0e18916

import Definitions.hex_e3.hex_4e.Def_Chemotaxis_Paper1_Lemma53Full
import Definitions.hex_5f.hex_b6.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityFluxDerivative
import Mathlib
import Theorems.hex_4b.hex_e2.Thm_Chemotaxis_Paper1_Lemma_5_3_holds
import Theorems.hex_61.hex_28.Thm_Chemotaxis_Paper1_bounded_solution_unique_of_iteratedDeriv_two_eq
import Theorems.hex_54.hex_60.Thm_Chemotaxis_Paper1_weighted_Psi_deriv_l2_bound

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
theorem Psi_sub {u v : ℝ → ℝ} {l mu : ℝ} (x : ℝ)
    (hiu : MeasureTheory.Integrable
      (fun y => Real.exp (-Real.sqrt l * |x - y|) * u y))
    (hiv : MeasureTheory.Integrable
      (fun y => Real.exp (-Real.sqrt l * |x - y|) * v y)) :
    Psi (fun y => u y - v y) l mu x = Psi u l mu x - Psi v l mu x := by
  unfold Psi
  rw [show (fun y : ℝ => Real.exp (-Real.sqrt l * |x - y|) * (u y - v y)) =
    (fun y => Real.exp (-Real.sqrt l * |x - y|) * u y -
      Real.exp (-Real.sqrt l * |x - y|) * v y) from by ext y; ring]
  rw [MeasureTheory.integral_sub hiu hiv]
  ring
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
namespace Chemotaxis.PDE
open MeasureTheory Filter Topology Real Set
noncomputable section
theorem Psi_hasDerivAt_general {u : ℝ → ℝ} {l mu : ℝ}
    (hl : 0 < l) (_hmu : 0 < mu) (hu : IsCUnifBdd u) (x : ℝ) :
    ∃ f', HasDerivAt (fun z => Psi u l mu z) f' x := by
  exact ⟨_, (hasDerivAt_integral_exp_neg_mul_abs_sub_general
    (Real.sqrt_pos.mpr hl) hu x).const_mul (mu / (2 * Real.sqrt l))⟩
theorem Psi_differentiable {u : ℝ → ℝ} {l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hu : IsCUnifBdd u) :
    Differentiable ℝ (fun z => Psi u l mu z) := by
  intro x
  obtain ⟨f', hf'⟩ := Psi_hasDerivAt_general hl hmu hu x
  exact hf'.differentiableAt
theorem Psi_continuous {u : ℝ → ℝ} {l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hu : IsCUnifBdd u) :
    Continuous (fun z => Psi u l mu z) :=
  (Psi_differentiable hl hmu hu).continuous
end
end Chemotaxis.PDE
end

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
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
lemma kernel_mul_abs_integrable_of_sq_integrable
    (K q : ℝ → ℝ) {C : ℝ}
    (hK_int : Integrable K) (hK_meas : Measurable K) (hK_nn : ∀ y, 0 ≤ K y)
    (hK_le : ∀ y, K y ≤ C)
    (hq_meas : Measurable q) (hq_sq : Integrable (fun y => q y ^ 2)) :
    Integrable (fun y => K y * |q y|) := by
  have hKq_sq : Integrable (fun y => K y * q y ^ 2) := by
    have hraw := hq_sq.mul_bdd hK_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn y)]
        exact hK_le y)
    refine hraw.congr (Filter.Eventually.of_forall fun y => ?_)
    ring
  let f : ℝ → ℝ := fun y => Real.sqrt (K y)
  let g : ℝ → ℝ := fun y => Real.sqrt (K y) * |q y|
  have hf_sq : Integrable (fun y => f y ^ 2) := by
    refine hK_int.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp [f]
    exact (Real.sq_sqrt (hK_nn y)).symm
  have hg_sq : Integrable (fun y => g y ^ 2) := by
    refine hKq_sq.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt (hK_nn y), sq_abs]
  have hf_mem : MemLp f 2 volume :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 hf_sq
  have hg_mem : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 hg_sq
  have hmul : Integrable (f * g) := hf_mem.integrable_mul hg_mem
  refine hmul.congr (Filter.Eventually.of_forall fun y => ?_)
  dsimp [f, g]
  rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hK_nn y)]
lemma laplaceMarkovKernel_measurable (a : ℝ) :
    Measurable (Function.uncurry (laplaceMarkovKernel a)) := by
  unfold laplaceMarkovKernel Function.uncurry
  fun_prop
lemma laplaceMarkovKernel_nonneg {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    0 ≤ laplaceMarkovKernel a x y :=
  mul_nonneg (div_nonneg ha zero_le_two) (Real.exp_nonneg _)
lemma laplaceMarkovKernel_le {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    laplaceMarkovKernel a x y ≤ a / 2 := by
  unfold laplaceMarkovKernel
  have hnonpos : -a * |x - y| ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (abs_nonneg _)
  have hexp : Real.exp (-a * |x - y|) ≤ 1 :=
    Real.exp_le_one_iff.mpr hnonpos
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hexp (div_nonneg ha zero_le_two)
lemma laplaceMarkovKernel_row_integrable {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Integrable (laplaceMarkovKernel a x) := by
  unfold laplaceMarkovKernel
  exact (kernel_exp_neg_mul_abs_integrable ha x).const_mul (a / 2)
lemma laplaceMarkovKernel_row_mass {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ y : ℝ, laplaceMarkovKernel a x y = 1 := by
  unfold laplaceMarkovKernel
  rw [integral_const_mul, integral_exp_neg_mul_abs_sub ha]
  field_simp [ne_of_gt ha]
lemma laplaceMarkovKernel_col_integrable {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Integrable (fun x => laplaceMarkovKernel a x y) := by
  have h := (kernel_exp_neg_mul_abs_integrable ha y).const_mul (a / 2)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [laplaceMarkovKernel]
  rw [abs_sub_comm x y]
lemma laplaceMarkovKernel_col_mass {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ∫ x : ℝ, laplaceMarkovKernel a x y = 1 := by
  have h := laplaceMarkovKernel_row_mass ha y
  simpa [laplaceMarkovKernel, abs_sub_comm] using h
theorem laplaceMarkovKernel_l2_contraction
    {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_sq : Integrable (fun y => q y ^ 2)) :
    Integrable
        (fun x => (∫ y : ℝ, laplaceMarkovKernel a x y * |q y|) ^ 2) ∧
      (∫ x : ℝ, (∫ y : ℝ, laplaceMarkovKernel a x y * |q y|) ^ 2) ≤
        ∫ y : ℝ, q y ^ 2 := by
  exact markovKernel_l2_contraction (laplaceMarkovKernel a) q
    (laplaceMarkovKernel_measurable a)
    (laplaceMarkovKernel_nonneg ha.le)
    (laplaceMarkovKernel_row_integrable ha)
    (laplaceMarkovKernel_row_mass ha)
    (laplaceMarkovKernel_col_integrable ha)
    (laplaceMarkovKernel_col_mass ha)
    hq_meas hq_sq
lemma laplaceMarkovKernel_mul_abs_integrable
    {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_sq : Integrable (fun y => q y ^ 2)) (x : ℝ) :
    Integrable (fun y => laplaceMarkovKernel a x y * |q y|) :=
  kernel_mul_abs_integrable_of_sq_integrable
    (laplaceMarkovKernel a x) q
    (laplaceMarkovKernel_row_integrable ha x)
    ((laplaceMarkovKernel_measurable a).comp
      (measurable_const.prodMk measurable_id))
    (laplaceMarkovKernel_nonneg ha.le x)
    (laplaceMarkovKernel_le ha.le x)
    hq_meas hq_sq
/-- The pointwise power Lipschitz estimate transports the weighted `L²`
control of `u₂-u₁` to the weighted elliptic source `u₂^γ-u₁^γ`. -/
lemma weighted_power_difference_sq_integrable_and_bound
    {gamma M eta : ℝ} (hgamma : 1 ≤ gamma) (hM : 0 ≤ M)
    {u1 u2 : ℝ → ℝ}
    (hu1 : IsCUnifBdd u1) (hu2 : IsCUnifBdd u2)
    (hu1_mem : ∀ x, u1 x ∈ Set.Icc (0 : ℝ) M)
    (hu2_mem : ∀ x, u2 x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable
      (fun x => Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2)) :
    let q := fun x => Real.exp (eta * x) * (u2 x ^ gamma - u1 x ^ gamma)
    let L := gamma * M ^ (gamma - 1)
    Integrable (fun x => q x ^ 2) ∧
      (∫ x : ℝ, q x ^ 2) ≤ L ^ 2 *
        ∫ x : ℝ, Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2 := by
  dsimp only
  let q : ℝ → ℝ :=
    fun x => Real.exp (eta * x) * (u2 x ^ gamma - u1 x ^ gamma)
  let L : ℝ := gamma * M ^ (gamma - 1)
  have hgamma_nonneg : 0 ≤ gamma := le_trans zero_le_one hgamma
  have hpow1_cont : Continuous (fun x => u1 x ^ gamma) :=
    hu1.1.rpow_const (fun _ => Or.inr hgamma_nonneg)
  have hpow2_cont : Continuous (fun x => u2 x ^ gamma) :=
    hu2.1.rpow_const (fun _ => Or.inr hgamma_nonneg)
  have hq_cont : Continuous q := by
    dsimp [q]
    have hexp_cont : Continuous (fun x : ℝ => Real.exp (eta * x)) := by
      fun_prop
    exact hexp_cont.mul (hpow2_cont.sub hpow1_cont)
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg hgamma_nonneg (Real.rpow_nonneg hM _)
  have hq_sq_eq : ∀ x,
      q x ^ 2 = Real.exp (2 * eta * x) *
        |u2 x ^ gamma - u1 x ^ gamma| ^ 2 := by
    intro x
    dsimp [q]
    rw [mul_pow,
      show Real.exp (eta * x) ^ 2 = Real.exp (eta * x + eta * x) by
        rw [pow_two, ← Real.exp_add],
      show eta * x + eta * x = 2 * eta * x by ring, sq_abs]
  have hpoint : ∀ x, q x ^ 2 ≤ L ^ 2 *
      (Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2) := by
    intro x
    have hs := abs_rpow_sub_rpow_le_of_mem_Icc
      hgamma hM (hu2_mem x) (hu1_mem x)
    have hs_sq : |u2 x ^ gamma - u1 x ^ gamma| ^ 2 ≤
        L ^ 2 * |u2 x - u1 x| ^ 2 := by
      have := (sq_le_sq₀ (abs_nonneg _)
        (mul_nonneg hL_nonneg (abs_nonneg _))).mpr (by simpa [L] using hs)
      simpa [mul_pow] using this
    rw [hq_sq_eq]
    have hexp_nn : 0 ≤ Real.exp (2 * eta * x) := Real.exp_nonneg _
    calc
      Real.exp (2 * eta * x) * |u2 x ^ gamma - u1 x ^ gamma| ^ 2
          ≤ Real.exp (2 * eta * x) *
              (L ^ 2 * |u2 x - u1 x| ^ 2) :=
        mul_le_mul_of_nonneg_left hs_sq hexp_nn
      _ = L ^ 2 *
          (Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2) := by ring
  have hdom : Integrable (fun x => L ^ 2 *
      (Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2)) :=
    hclose.const_mul (L ^ 2)
  have hq_sq_int : Integrable (fun x => q x ^ 2) := by
    refine Integrable.mono' hdom (hq_cont.pow 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint x
  refine ⟨hq_sq_int, ?_⟩
  calc
    (∫ x : ℝ, q x ^ 2) ≤
        ∫ x : ℝ, L ^ 2 *
          (Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2) :=
      integral_mono hq_sq_int hdom hpoint
    _ = L ^ 2 *
        ∫ x : ℝ, Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2 := by
      rw [integral_const_mul]
lemma rpow_difference_isCUnifBdd
    {gamma M : ℝ} (hgamma : 1 ≤ gamma)
    {u1 u2 : ℝ → ℝ}
    (hu1 : IsCUnifBdd u1) (hu2 : IsCUnifBdd u2)
    (hu1_mem : ∀ x, u1 x ∈ Set.Icc (0 : ℝ) M)
    (hu2_mem : ∀ x, u2 x ∈ Set.Icc (0 : ℝ) M) :
    IsCUnifBdd (fun x => u2 x ^ gamma - u1 x ^ gamma) := by
  have hgamma_nonneg : 0 ≤ gamma := le_trans zero_le_one hgamma
  have hpow1_cont : Continuous (fun x => u1 x ^ gamma) :=
    hu1.1.rpow_const (fun _ => Or.inr hgamma_nonneg)
  have hpow2_cont : Continuous (fun x => u2 x ^ gamma) :=
    hu2.1.rpow_const (fun _ => Or.inr hgamma_nonneg)
  refine ⟨hpow2_cont.sub hpow1_cont, 2 * M ^ gamma, ?_⟩
  intro x
  have hp1_nn : 0 ≤ u1 x ^ gamma := Real.rpow_nonneg (hu1_mem x).1 _
  have hp2_nn : 0 ≤ u2 x ^ gamma := Real.rpow_nonneg (hu2_mem x).1 _
  have hp1_le : u1 x ^ gamma ≤ M ^ gamma :=
    Real.rpow_le_rpow (hu1_mem x).1 (hu1_mem x).2 hgamma_nonneg
  have hp2_le : u2 x ^ gamma ≤ M ^ gamma :=
    Real.rpow_le_rpow (hu2_mem x).1 (hu2_mem x).2 hgamma_nonneg
  calc
    |u2 x ^ gamma - u1 x ^ gamma| ≤
        |u2 x ^ gamma| + |u1 x ^ gamma| := abs_sub _ _
    _ = u2 x ^ gamma + u1 x ^ gamma := by
      rw [abs_of_nonneg hp2_nn, abs_of_nonneg hp1_nn]
    _ ≤ 2 * M ^ gamma := by linarith
/-- The exponential conjugation of the whole-line Green kernel is dominated
by the normalized Laplace probability kernel with residual rate `1-η`. -/
lemma weighted_laplace_kernel_pointwise_le
    {eta : ℝ} (heta_nonneg : 0 ≤ eta) (heta_one : eta < 1)
    (x y s : ℝ) :
    (1 / 2 : ℝ) * Real.exp (eta * x) *
        (Real.exp (-|x - y|) * |s|) ≤
      1 / (1 - eta) * laplaceMarkovKernel (1 - eta) x y *
        |Real.exp (eta * y) * s| := by
  have ha : 0 < 1 - eta := sub_pos.mpr heta_one
  have hxy : x - y ≤ |x - y| := le_abs_self _
  have heta_xy : eta * (x - y) ≤ eta * |x - y| :=
    mul_le_mul_of_nonneg_left hxy heta_nonneg
  have harg : eta * x - |x - y| ≤
      -(1 - eta) * |x - y| + eta * y := by
    linarith
  have hexp : Real.exp (eta * x - |x - y|) ≤
      Real.exp (-(1 - eta) * |x - y| + eta * y) :=
    Real.exp_le_exp.mpr harg
  calc
    (1 / 2 : ℝ) * Real.exp (eta * x) *
          (Real.exp (-|x - y|) * |s|) =
        (1 / 2 : ℝ) * Real.exp (eta * x - |x - y|) * |s| := by
      rw [show eta * x - |x - y| = eta * x + -|x - y| by ring,
        Real.exp_add]
      ring
    _ ≤ (1 / 2 : ℝ) *
          Real.exp (-(1 - eta) * |x - y| + eta * y) * |s| := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp (by norm_num)) (abs_nonneg _)
    _ = 1 / (1 - eta) * laplaceMarkovKernel (1 - eta) x y *
          |Real.exp (eta * y) * s| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _),
        Real.exp_add]
      unfold laplaceMarkovKernel
      field_simp [ne_of_gt ha]
/-- Pointwise weighted Green-potential domination by the residual-rate
Laplace probability kernel. -/
lemma weighted_Psi_value_pointwise_le
    {eta : ℝ} (heta_nonneg : 0 ≤ eta) (heta_one : eta < 1)
    {s : ℝ → ℝ} (hs : IsCUnifBdd s)
    (hq_sq : Integrable
      (fun y => (Real.exp (eta * y) * s y) ^ 2)) (x : ℝ) :
    |Real.exp (eta * x) * Psi s 1 1 x| ≤
      1 / (1 - eta) *
        ∫ y : ℝ, laplaceMarkovKernel (1 - eta) x y *
          |Real.exp (eta * y) * s y| := by
  have ha : 0 < 1 - eta := sub_pos.mpr heta_one
  let q : ℝ → ℝ := fun y => Real.exp (eta * y) * s y
  have hq_meas : Measurable q := by
    dsimp [q]
    exact ((by fun_prop : Continuous fun y : ℝ => Real.exp (eta * y)).mul hs.1).measurable
  have hsource_int : Integrable
      (fun y : ℝ => Real.exp (-|x - y|) * s y) := by
    simpa [Real.sqrt_one] using
      (Psi_kernel_integrable_of_isCUnifBdd (l := 1) one_pos hs x)
  have hsource_abs_int : Integrable
      (fun y : ℝ => Real.exp (-|x - y|) * |s y|) := by
    have h := hsource_int.norm
    simpa [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] using h
  have hmarkov_int : Integrable
      (fun y => laplaceMarkovKernel (1 - eta) x y * |q y|) :=
    laplaceMarkovKernel_mul_abs_integrable ha hq_meas hq_sq x
  have hleft_int : Integrable
      (fun y => (1 / 2 : ℝ) * Real.exp (eta * x) *
        (Real.exp (-|x - y|) * |s y|)) :=
    hsource_abs_int.const_mul ((1 / 2 : ℝ) * Real.exp (eta * x))
  have hright_int : Integrable
      (fun y => 1 / (1 - eta) *
        (laplaceMarkovKernel (1 - eta) x y * |q y|)) :=
    hmarkov_int.const_mul (1 / (1 - eta))
  have habs_integral :
      |∫ y : ℝ, Real.exp (-|x - y|) * s y| ≤
        ∫ y : ℝ, Real.exp (-|x - y|) * |s y| := by
    calc
      |∫ y : ℝ, Real.exp (-|x - y|) * s y| =
          ‖∫ y : ℝ, Real.exp (-|x - y|) * s y‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ∫ y : ℝ, ‖Real.exp (-|x - y|) * s y‖ :=
        norm_integral_le_integral_norm _
      _ = ∫ y : ℝ, Real.exp (-|x - y|) * |s y| := by
        apply integral_congr_ae
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    |Real.exp (eta * x) * Psi s 1 1 x| =
        (1 / 2 : ℝ) * Real.exp (eta * x) *
          |∫ y : ℝ, Real.exp (-|x - y|) * s y| := by
      unfold Psi
      simp only [Real.sqrt_one, mul_one]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      ring_nf
    _ ≤ (1 / 2 : ℝ) * Real.exp (eta * x) *
          ∫ y : ℝ, Real.exp (-|x - y|) * |s y| := by
      exact mul_le_mul_of_nonneg_left habs_integral
        (mul_nonneg (by norm_num) (Real.exp_nonneg _))
    _ = ∫ y : ℝ, (1 / 2 : ℝ) * Real.exp (eta * x) *
          (Real.exp (-|x - y|) * |s y|) := by
      rw [integral_const_mul]
    _ ≤ ∫ y : ℝ, 1 / (1 - eta) *
          (laplaceMarkovKernel (1 - eta) x y * |q y|) := by
      exact integral_mono hleft_int hright_int fun y => by
        simpa [q, mul_assoc] using
          weighted_laplace_kernel_pointwise_le heta_nonneg heta_one x y (s y)
    _ = 1 / (1 - eta) *
          ∫ y : ℝ, laplaceMarkovKernel (1 - eta) x y * |q y| := by
      rw [integral_const_mul]
    _ = 1 / (1 - eta) *
          ∫ y : ℝ, laplaceMarkovKernel (1 - eta) x y *
            |Real.exp (eta * y) * s y| := by
      rfl
/-- Weighted `L²` resolvent estimate for a signed bounded source.  This is the
value half of the paper's Lemma 5.3, before applying the power Lipschitz bound. -/
theorem weighted_Psi_value_l2_bound
    {eta : ℝ} (heta_nonneg : 0 ≤ eta) (heta_one : eta < 1)
    {s : ℝ → ℝ} (hs : IsCUnifBdd s)
    (hq_sq : Integrable
      (fun y => (Real.exp (eta * y) * s y) ^ 2)) :
    Integrable
        (fun x => |Real.exp (eta * x) * Psi s 1 1 x| ^ 2) ∧
      (∫ x : ℝ, |Real.exp (eta * x) * Psi s 1 1 x| ^ 2) ≤
        1 / (1 - eta) ^ 2 *
          ∫ y : ℝ, (Real.exp (eta * y) * s y) ^ 2 := by
  have ha : 0 < 1 - eta := sub_pos.mpr heta_one
  let q : ℝ → ℝ := fun y => Real.exp (eta * y) * s y
  let T : ℝ → ℝ := fun x =>
    ∫ y : ℝ, laplaceMarkovKernel (1 - eta) x y * |q y|
  have hq_meas : Measurable q := by
    dsimp [q]
    exact ((by fun_prop : Continuous fun y : ℝ => Real.exp (eta * y)).mul hs.1).measurable
  have hT_contract := laplaceMarkovKernel_l2_contraction ha hq_meas hq_sq
  have hT_sq_int : Integrable (fun x => T x ^ 2) := by
    simpa [T] using hT_contract.1
  have hT_sq_le : (∫ x : ℝ, T x ^ 2) ≤ ∫ y : ℝ, q y ^ 2 := by
    simpa [T] using hT_contract.2
  have hc_nonneg : 0 ≤ 1 / (1 - eta) := by positivity
  have hV_cont : Continuous (fun x => Real.exp (eta * x) * Psi s 1 1 x) :=
    (by fun_prop : Continuous fun x : ℝ => Real.exp (eta * x)).mul
      (Psi_continuous one_pos one_pos hs)
  have hdom_int : Integrable
      (fun x => (1 / (1 - eta)) ^ 2 * T x ^ 2) :=
    hT_sq_int.const_mul ((1 / (1 - eta)) ^ 2)
  have hpoint : ∀ x,
      |Real.exp (eta * x) * Psi s 1 1 x| ^ 2 ≤
        (1 / (1 - eta)) ^ 2 * T x ^ 2 := by
    intro x
    have hT_nonneg : 0 ≤ T x := by
      dsimp [T]
      exact integral_nonneg fun y =>
        mul_nonneg (laplaceMarkovKernel_nonneg ha.le x y) (abs_nonneg _)
    have hraw := weighted_Psi_value_pointwise_le
      heta_nonneg heta_one hs hq_sq x
    have hraw' : |Real.exp (eta * x) * Psi s 1 1 x| ≤
        (1 / (1 - eta)) * T x := by
      simpa [q, T] using hraw
    have hsquare := (sq_le_sq₀
      (abs_nonneg (Real.exp (eta * x) * Psi s 1 1 x))
      (mul_nonneg hc_nonneg hT_nonneg)).mpr hraw'
    simpa [mul_pow] using hsquare
  have hV_sq_int : Integrable
      (fun x => |Real.exp (eta * x) * Psi s 1 1 x| ^ 2) := by
    refine Integrable.mono' hdom_int (hV_cont.abs.pow 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint x
  refine ⟨hV_sq_int, ?_⟩
  calc
    (∫ x : ℝ, |Real.exp (eta * x) * Psi s 1 1 x| ^ 2) ≤
        ∫ x : ℝ, (1 / (1 - eta)) ^ 2 * T x ^ 2 :=
      integral_mono hV_sq_int hdom_int hpoint
    _ = (1 / (1 - eta)) ^ 2 * ∫ x : ℝ, T x ^ 2 := by
      rw [integral_const_mul]
    _ ≤ (1 / (1 - eta)) ^ 2 * ∫ y : ℝ, q y ^ 2 :=
      mul_le_mul_of_nonneg_left hT_sq_le (sq_nonneg _)
    _ = 1 / (1 - eta) ^ 2 *
          ∫ y : ℝ, (Real.exp (eta * y) * s y) ^ 2 := by
      dsimp [q]
      field_simp [ne_of_gt ha]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- Weighted `L²` control of both a frozen elliptic difference and the
derivative of its exponentially conjugated form.  This is the resolver leaf
used in the nonlinear remainder estimate following (5.31). -/
theorem weighted_frozenElliptic_difference_l2_bound
    (p : CMParams) {M eta : ℝ}
    (hM : 1 ≤ M) (heta_pos : 0 < eta) (heta_one : eta < 1)
    {u1 u2 : ℝ → ℝ}
    (hu1 : IsCUnifBdd u1) (hu2 : IsCUnifBdd u2)
    (hu1_mem : ∀ x, u1 x ∈ Set.Icc (0 : ℝ) M)
    (hu2_mem : ∀ x, u2 x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable
      (fun x => Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2)) :
    let U := fun x => Real.exp (eta * x) * (u2 x - u1 x)
    let V := fun x => Real.exp (eta * x) *
      (frozenElliptic p u2 x - frozenElliptic p u1 x)
    (∫ x : ℝ, |V x| ^ 2 ≤
        p.γ ^ 2 * M ^ (2 * (p.γ - 1)) / (1 - eta) ^ 2 *
          ∫ x : ℝ, |U x| ^ 2) ∧
      (∫ x : ℝ, |deriv V x| ^ 2 ≤
        p.γ ^ 2 * M ^ (2 * (p.γ - 1)) / (1 - eta ^ 2) *
          ∫ x : ℝ, |U x| ^ 2) := by
  have hraw := Lemma_5_3.holds p.γ M eta p.hγ hM
    heta_pos heta_one u1 u2 hu1 hu2 hu1_mem hu2_mem hclose
  have hpow1 : IsCUnifBdd (fun x => u1 x ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu1 (fun x => (hu1_mem x).1)
  have hpow2 : IsCUnifBdd (fun x => u2 x ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu2 (fun x => (hu2_mem x).1)
  have hsignal :
      (fun x => Psi (fun y => u2 y ^ p.γ - u1 y ^ p.γ) 1 1 x) =
        (fun x => frozenElliptic p u2 x - frozenElliptic p u1 x) := by
    funext x
    unfold frozenElliptic
    exact Psi_sub x
      (by simpa [Real.sqrt_one] using
        (Psi_kernel_integrable_of_isCUnifBdd one_pos hpow2 x))
      (by simpa [Real.sqrt_one] using
        (Psi_kernel_integrable_of_isCUnifBdd one_pos hpow1 x))
  have hpoint : ∀ x,
      Psi (fun y => u2 y ^ p.γ - u1 y ^ p.γ) 1 1 x =
        frozenElliptic p u2 x - frozenElliptic p u1 x :=
    fun x => congrFun hsignal x
  dsimp only at hraw ⊢
  simp_rw [hpoint] at hraw
  exact hraw
/-- The same frozen-resolver estimate together with the two square
integrability facts proved internally by Lemma 5.3.  Exporting the
integrability prevents later whole-line energy integrals from using
Mathlib's zero-by-convention value for non-integrable functions. -/
theorem weighted_frozenElliptic_difference_l2_data
    (p : CMParams) {M eta : ℝ}
    (hM : 1 ≤ M) (heta_pos : 0 < eta) (heta_one : eta < 1)
    {u1 u2 : ℝ → ℝ}
    (hu1 : IsCUnifBdd u1) (hu2 : IsCUnifBdd u2)
    (hu1_mem : ∀ x, u1 x ∈ Set.Icc (0 : ℝ) M)
    (hu2_mem : ∀ x, u2 x ∈ Set.Icc (0 : ℝ) M)
    (hclose : Integrable
      (fun x => Real.exp (2 * eta * x) * |u2 x - u1 x| ^ 2)) :
    let U := fun x => Real.exp (eta * x) * (u2 x - u1 x)
    let V := fun x => Real.exp (eta * x) *
      (frozenElliptic p u2 x - frozenElliptic p u1 x)
    Integrable (fun x => V x ^ 2) ∧
      Integrable (fun x => deriv V x ^ 2) ∧
      (∫ x : ℝ, V x ^ 2) ≤
        p.γ ^ 2 * M ^ (2 * (p.γ - 1)) / (1 - eta) ^ 2 *
          ∫ x : ℝ, U x ^ 2 ∧
      (∫ x : ℝ, deriv V x ^ 2) ≤
        p.γ ^ 2 * M ^ (2 * (p.γ - 1)) / (1 - eta ^ 2) *
          ∫ x : ℝ, U x ^ 2 := by
  dsimp only
  let s : ℝ → ℝ := fun x => u2 x ^ p.γ - u1 x ^ p.γ
  have hs : IsCUnifBdd s := by
    dsimp [s]
    exact rpow_difference_isCUnifBdd p.hγ hu1 hu2 hu1_mem hu2_mem
  have hsource := weighted_power_difference_sq_integrable_and_bound
    p.hγ (le_trans zero_le_one hM) hu1 hu2 hu1_mem hu2_mem hclose
  have hvalue := weighted_Psi_value_l2_bound
    heta_pos.le heta_one hs (by simpa [s] using hsource.1)
  have hderiv := weighted_Psi_deriv_l2_bound
    heta_pos heta_one hs (by simpa [s] using hsource.1)
  have hpow1 : IsCUnifBdd (fun x => u1 x ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu1 (fun x => (hu1_mem x).1)
  have hpow2 : IsCUnifBdd (fun x => u2 x ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hu2 (fun x => (hu2_mem x).1)
  have hsignal :
      (fun x => Psi s 1 1 x) =
        (fun x => frozenElliptic p u2 x - frozenElliptic p u1 x) := by
    funext x
    dsimp [s]
    unfold frozenElliptic
    exact Psi_sub x
      (by simpa [Real.sqrt_one] using
        (Psi_kernel_integrable_of_isCUnifBdd one_pos hpow2 x))
      (by simpa [Real.sqrt_one] using
        (Psi_kernel_integrable_of_isCUnifBdd one_pos hpow1 x))
  have hweighted :
      (fun x => Real.exp (eta * x) * Psi s 1 1 x) =
        (fun x => Real.exp (eta * x) *
          (frozenElliptic p u2 x - frozenElliptic p u1 x)) := by
    funext x
    rw [congrFun hsignal x]
  have hVint : Integrable (fun x =>
      (Real.exp (eta * x) *
        (frozenElliptic p u2 x - frozenElliptic p u1 x)) ^ 2) := by
    refine hvalue.1.congr (Filter.Eventually.of_forall fun x => ?_)
    change |Real.exp (eta * x) * Psi s 1 1 x| ^ 2 =
      (Real.exp (eta * x) *
        (frozenElliptic p u2 x - frozenElliptic p u1 x)) ^ 2
    rw [sq_abs, congrFun hweighted x]
  have hVxint : Integrable (fun x =>
      deriv (fun z => Real.exp (eta * z) *
        (frozenElliptic p u2 z - frozenElliptic p u1 z)) x ^ 2) := by
    rw [← hweighted]
    simpa only [sq_abs] using hderiv.1
  have hbounds := weighted_frozenElliptic_difference_l2_bound p
    hM heta_pos heta_one hu1 hu2 hu1_mem hu2_mem hclose
  exact ⟨hVint, hVxint, by simpa only [sq_abs] using hbounds.1,
    by simpa only [sq_abs] using hbounds.2⟩
end Chemotaxis.Paper1
end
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
theorem meanCoefficient_mul_sub (beta s r : ℝ) :
    meanCoefficient beta s r * (s - r) = s ^ beta - r ^ beta := by
  by_cases hsr : s = r
  · simp [meanCoefficient, hsr]
  · rw [meanCoefficient, if_neg hsr, div_mul_cancel₀]
    exact sub_ne_zero.mpr hsr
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
theorem meanA_mul_sub
    (beta : ℝ) (u : ℝ → ℝ → ℝ) (U : ℝ → ℝ) (t x : ℝ) :
    meanA beta u U t x * (u t x - U x) =
      (u t x) ^ beta - (U x) ^ beta :=
  meanCoefficient_mul_sub beta (u t x) (U x)
theorem chemFluxDifference_expansion_corrected
    (p : CMParams) (u v : ℝ → ℝ → ℝ) (U V : ℝ → ℝ)
    (t x : ℝ) (hu : 0 ≤ u t x) (hU : 0 ≤ U x) :
    (p.m * (u t x) ^ (p.m - 1) * deriv (u t) x * deriv (v t) x +
          (u t x) ^ p.m * (v t x - (u t x) ^ p.γ)) -
        (p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
          (U x) ^ p.m * (V x - (U x) ^ p.γ)) =
      fluxB1 p u v t x * (deriv (u t) x - deriv U x) +
        (fluxB2 p u v U t x +
            v t x * meanA p.m u U t x -
              meanA (p.m + p.γ) u U t x) * (u t x - U x) +
        fluxB3 p U x * (deriv (v t) x - deriv V x) +
        fluxB4 p U x * (v t x - V x) := by
  have hm1 := meanA_mul_sub (p.m - 1) u U t x
  have hm := meanA_mul_sub p.m u U t x
  have hmg := meanA_mul_sub (p.m + p.γ) u U t x
  have hupow : (u t x) ^ p.m * (u t x) ^ p.γ =
      (u t x) ^ (p.m + p.γ) :=
    (Real.rpow_add_of_nonneg hu
      (le_trans zero_le_one p.hm) (le_trans zero_le_one p.hγ)).symm
  have hUpow : (U x) ^ p.m * (U x) ^ p.γ =
      (U x) ^ (p.m + p.γ) :=
    (Real.rpow_add_of_nonneg hU
      (le_trans zero_le_one p.hm) (le_trans zero_le_one p.hγ)).symm
  unfold fluxB1 fluxB2 fluxB3 fluxB4
  linear_combination
    -(p.m * deriv (v t) x * deriv U x) * hm1 -
      v t x * hm + hmg - hupow + hUpow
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
/-- The dynamic co-moving flux realization supplied by classical elliptic
regularity at a fixed positive time. -/
theorem coMovingFluxDerivative_realization_of_classical
    (p : CMParams) {T c t x : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t)) :
    deriv
        (fun y => (coMovingPath c u t y) ^ p.m *
          deriv (coMovingPath c v t) y) x =
      p.m * (coMovingPath c u t x) ^ (p.m - 1) *
          deriv (coMovingPath c u t) x * deriv (coMovingPath c v t) x +
        (coMovingPath c u t x) ^ p.m *
          (coMovingPath c v t x - (coMovingPath c u t x) ^ p.γ) := by
  apply fluxDerivative_realization p hu1 hv2
  exact (hsol.shift_space (c * t)).pde_v t x ht0 htT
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
/-- The formal weighted signal derivative is the actual spatial derivative. -/
theorem weightedSignal_space_hasDerivAt
    {η t x : ℝ} {v : ℝ → ℝ → ℝ} {V : ℝ → ℝ}
    (hv : DifferentiableAt ℝ (v t) x) (hV : DifferentiableAt ℝ V x) :
    HasDerivAt (weightedSignal η v V t)
      (weightedSignalX η v V t x) x := by
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (η * y))
      (η * Real.exp (η * x)) x := by
    simpa only [id_eq, mul_one, one_mul, mul_comm] using
      (((hasDerivAt_id x).const_mul η).exp)
  have hsub := hv.hasDerivAt.sub hV.hasDerivAt
  have hprod := hexp.mul hsub
  change HasDerivAt (fun y => Real.exp (η * y) * (v t y - V y))
    (η * (Real.exp (η * x) * (v t x - V x)) +
      Real.exp (η * x) * (deriv (v t) x - deriv V x)) x
  refine hprod.congr_deriv ?_
  simp only [Pi.sub_apply]
  ring
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The four-term Cauchy--Schwarz inequality in the scalar form used for the
source estimate. -/
theorem four_term_sq_le_four_sum_sq (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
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
/-- Lemma 5.3 in the exact moving-frame signal fields used by the corrected
energy identity.  The two elliptic equalities are the canonical-resolver
property of the Cauchy solution and of the wave; after those identifications,
no signal estimate remains external. -/
theorem weightedSignal_resolver_bounds
    (p : CMParams) {M η c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hM : 1 ≤ M) (hη : 0 < η) (hη1 : η < 1)
    (hu : IsCUnifBdd (coMovingPath c u t)) (hU : IsCUnifBdd U)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : coMovingPath c v t =
      frozenElliptic p (coMovingPath c u t))
    (hVEq : V = frozenElliptic p U)
    (hvDiff : Differentiable ℝ (coMovingPath c v t))
    (hVDiff : Differentiable ℝ V)
    (hclose : Integrable (fun x =>
      Real.exp (2 * η * x) *
        |coMovingPath c u t x - U x| ^ 2)) :
    (∫ x : ℝ,
        (weightedSignal η (coMovingPath c v) V t x) ^ 2) ≤
        weightedResolverVFactor p M η *
          ∫ x : ℝ,
            (weightedPopulation η (coMovingPath c u) U t x) ^ 2 ∧
      (∫ x : ℝ,
        (weightedSignalX η (coMovingPath c v) V t x) ^ 2) ≤
        weightedResolverVxFactor p M η *
          ∫ x : ℝ,
            (weightedPopulation η (coMovingPath c u) U t x) ^ 2 := by
  have hraw := weighted_frozenElliptic_difference_l2_bound p hM hη hη1
    hU hu hUM huM hclose
  dsimp only at hraw
  have hZ :
      (fun x => Real.exp (η * x) *
        (frozenElliptic p (coMovingPath c u t) x -
          frozenElliptic p U x)) =
        weightedSignal η (coMovingPath c v) V t := by
    funext x
    simp only [weightedSignal]
    rw [hvEq, hVEq]
  have hZderiv :
      deriv (weightedSignal η (coMovingPath c v) V t) =
        weightedSignalX η (coMovingPath c v) V t := by
    funext x
    exact (weightedSignal_space_hasDerivAt
      (hvDiff x) (hVDiff x)).deriv
  constructor
  · simpa only [weightedPopulation, weightedSignal, hvEq, hVEq,
      weightedResolverVFactor, sq_abs] using hraw.1
  · have hrawx := hraw.2
    rw [hZ, hZderiv] at hrawx
    simpa only [weightedPopulation, weightedResolverVxFactor,
      sq_abs] using hrawx
/-- Lemma 5.3 with the two square-integrability facts needed by the
whole-line remainder integral. -/
theorem weightedSignal_resolver_data
    (p : CMParams) {M η c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hM : 1 ≤ M) (hη : 0 < η) (hη1 : η < 1)
    (hu : IsCUnifBdd (coMovingPath c u t)) (hU : IsCUnifBdd U)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : coMovingPath c v t =
      frozenElliptic p (coMovingPath c u t))
    (hVEq : V = frozenElliptic p U)
    (hvDiff : Differentiable ℝ (coMovingPath c v t))
    (hVDiff : Differentiable ℝ V)
    (hclose : Integrable (fun x =>
      Real.exp (2 * η * x) *
        |coMovingPath c u t x - U x| ^ 2)) :
    Integrable (fun x =>
        (weightedSignal η (coMovingPath c v) V t x) ^ 2) ∧
      Integrable (fun x =>
        (weightedSignalX η (coMovingPath c v) V t x) ^ 2) ∧
      (∫ x : ℝ,
        (weightedSignal η (coMovingPath c v) V t x) ^ 2) ≤
        weightedResolverVFactor p M η *
          ∫ x : ℝ,
            (weightedPopulation η (coMovingPath c u) U t x) ^ 2 ∧
      (∫ x : ℝ,
        (weightedSignalX η (coMovingPath c v) V t x) ^ 2) ≤
        weightedResolverVxFactor p M η *
          ∫ x : ℝ,
            (weightedPopulation η (coMovingPath c u) U t x) ^ 2 := by
  have hraw := weighted_frozenElliptic_difference_l2_data p hM hη hη1
    hU hu hUM huM hclose
  dsimp only at hraw
  have hZ :
      (fun x => Real.exp (η * x) *
        (frozenElliptic p (coMovingPath c u t) x -
          frozenElliptic p U x)) =
        weightedSignal η (coMovingPath c v) V t := by
    funext x
    simp only [weightedSignal]
    rw [hvEq, hVEq]
  have hZderiv :
      deriv (weightedSignal η (coMovingPath c v) V t) =
        weightedSignalX η (coMovingPath c v) V t := by
    funext x
    exact (weightedSignal_space_hasDerivAt
      (hvDiff x) (hVDiff x)).deriv
  have hVint : Integrable (fun x =>
      (weightedSignal η (coMovingPath c v) V t x) ^ 2) := by
    refine hraw.1.congr (Filter.Eventually.of_forall fun x => ?_)
    change (Real.exp (η * x) *
      (frozenElliptic p (coMovingPath c u t) x -
        frozenElliptic p U x)) ^ 2 =
      (weightedSignal η (coMovingPath c v) V t x) ^ 2
    rw [congrFun hZ x]
  have hVxint : Integrable (fun x =>
      (weightedSignalX η (coMovingPath c v) V t x) ^ 2) := by
    have hx := hraw.2.1
    rw [hZ, hZderiv] at hx
    exact hx
  have hbounds := weightedSignal_resolver_bounds p hM hη hη1
    hu hU huM hUM hvEq hVEq hvDiff hVDiff hclose
  exact ⟨hVint, hVxint, hbounds.1, hbounds.2⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Exact exponential conjugation of the corrected flux-derivative identity.
The two derivative realizations are supplied by the classical PDE and the
traveling-wave elliptic equation. -/
theorem weightedFluxDerivativeExpanded_eq
    (p : CMParams) {T eta c t x : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hu : 0 ≤ coMovingPath c u t x) (hU : 0 ≤ U x)
    (hu1 : ContDiff ℝ 1 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU1 : ContDiff ℝ 1 U) (hV2 : ContDiff ℝ 2 V) :
    Real.exp (eta * x) *
        (deriv
            (fun y => (coMovingPath c u t y) ^ p.m *
              deriv (coMovingPath c v t) y) x -
          deriv (fun y => (U y) ^ p.m * deriv V y) x) =
      weightedFluxDerivativeExpanded p eta
        (coMovingPath c u) (coMovingPath c v) U
        (weightedPopulation eta (coMovingPath c u) U t)
        (weightedPopulationX eta (coMovingPath c u) U t)
        (weightedSignal eta (coMovingPath c v) V t)
        (weightedSignalX eta (coMovingPath c v) V t) t x := by
  rw [coMovingFluxDerivative_realization_of_classical
      p hsol ht0 htT hu1 hv2,
    waveFluxDerivative_realization p hTW hU1 hV2,
    chemFluxDifference_expansion_corrected p
      (coMovingPath c u) (coMovingPath c v) U V t x hu hU]
  unfold weightedFluxDerivativeExpanded
  unfold weightedPopulationX weightedPopulation
  unfold weightedSignalX weightedSignal
  unfold correctedChemZeroCoefficient
  ring
/-- Pointwise four-square estimate for the expanded weighted flux derivative.
-/
theorem weightedFluxDerivativeExpanded_sq_le
    (p : CMParams) {eta t x B1 B2 B0 B3 B4 : ℝ}
    {u v : ℝ → ℝ → ℝ} {U W Wx Z Zx : ℝ → ℝ}
    (hb1 : |fluxB1 p u v t x| ≤ B1)
    (hb2 : |fluxB2 p u v U t x| ≤ B2)
    (hb0 : |correctedChemZeroCoefficient p u v U t x| ≤ B0)
    (hb3 : |fluxB3 p U x| ≤ B3)
    (hb4 : |fluxB4 p U x| ≤ B4) :
    weightedFluxDerivativeExpanded p eta u v U W Wx Z Zx t x ^ 2 ≤
      4 *
        (B1 ^ 2 * Wx x ^ 2 +
          (B2 + B0 + |eta| * B1) ^ 2 * W x ^ 2 +
          B3 ^ 2 * Zx x ^ 2 +
          (B4 + |eta| * B3) ^ 2 * Z x ^ 2) := by
  have hB1 : 0 ≤ B1 := (abs_nonneg _).trans hb1
  have hB2 : 0 ≤ B2 := (abs_nonneg _).trans hb2
  have hB0 : 0 ≤ B0 := (abs_nonneg _).trans hb0
  have hB3 : 0 ≤ B3 := (abs_nonneg _).trans hb3
  have hB4 : 0 ≤ B4 := (abs_nonneg _).trans hb4
  let q1 := fluxB1 p u v t x * Wx x
  let q2 := (fluxB2 p u v U t x +
      correctedChemZeroCoefficient p u v U t x -
        eta * fluxB1 p u v t x) * W x
  let q3 := fluxB3 p U x * Zx x
  let q4 := (fluxB4 p U x - eta * fluxB3 p U x) * Z x
  have hq1 : q1 ^ 2 ≤ B1 ^ 2 * Wx x ^ 2 := by
    have hab : |q1| ≤ B1 * |Wx x| := by
      dsimp only [q1]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)
    have hs := (sq_le_sq₀ (abs_nonneg q1)
      (mul_nonneg hB1 (abs_nonneg (Wx x)))).2 hab
    simpa only [sq_abs, mul_pow] using hs
  have hq2 : q2 ^ 2 ≤
      (B2 + B0 + |eta| * B1) ^ 2 * W x ^ 2 := by
    have hcoef :
        |fluxB2 p u v U t x +
            correctedChemZeroCoefficient p u v U t x -
              eta * fluxB1 p u v t x| ≤
          B2 + B0 + |eta| * B1 := by
      calc
        |fluxB2 p u v U t x +
            correctedChemZeroCoefficient p u v U t x -
              eta * fluxB1 p u v t x| ≤
            |fluxB2 p u v U t x| +
              |correctedChemZeroCoefficient p u v U t x| +
                |eta| * |fluxB1 p u v t x| := by
          calc
            |fluxB2 p u v U t x +
                correctedChemZeroCoefficient p u v U t x -
                  eta * fluxB1 p u v t x| ≤
                |fluxB2 p u v U t x +
                  correctedChemZeroCoefficient p u v U t x| +
                  |eta * fluxB1 p u v t x| := abs_sub _ _
            _ ≤ (|fluxB2 p u v U t x| +
                  |correctedChemZeroCoefficient p u v U t x|) +
                  |eta| * |fluxB1 p u v t x| := by
              rw [abs_mul]
              exact add_le_add (abs_add_le _ _) le_rfl
        _ ≤ B2 + B0 + |eta| * B1 := by
          exact add_le_add (add_le_add hb2 hb0)
            (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _))
    have hcoeff0 : 0 ≤ B2 + B0 + |eta| * B1 := by positivity
    have hab : |q2| ≤
        (B2 + B0 + |eta| * B1) * |W x| := by
      dsimp only [q2]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
    have hs := (sq_le_sq₀ (abs_nonneg q2)
      (mul_nonneg hcoeff0 (abs_nonneg (W x)))).2 hab
    simpa only [sq_abs, mul_pow] using hs
  have hq3 : q3 ^ 2 ≤ B3 ^ 2 * Zx x ^ 2 := by
    have hab : |q3| ≤ B3 * |Zx x| := by
      dsimp only [q3]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hb3 (abs_nonneg _)
    have hs := (sq_le_sq₀ (abs_nonneg q3)
      (mul_nonneg hB3 (abs_nonneg (Zx x)))).2 hab
    simpa only [sq_abs, mul_pow] using hs
  have hq4 : q4 ^ 2 ≤ (B4 + |eta| * B3) ^ 2 * Z x ^ 2 := by
    have hcoef : |fluxB4 p U x - eta * fluxB3 p U x| ≤
        B4 + |eta| * B3 := by
      calc
        |fluxB4 p U x - eta * fluxB3 p U x| ≤
            |fluxB4 p U x| + |eta| * |fluxB3 p U x| := by
          simpa only [abs_mul] using
            (abs_sub (fluxB4 p U x) (eta * fluxB3 p U x))
        _ ≤ B4 + |eta| * B3 :=
          add_le_add hb4
            (mul_le_mul_of_nonneg_left hb3 (abs_nonneg _))
    have hcoeff0 : 0 ≤ B4 + |eta| * B3 := by positivity
    have hab : |q4| ≤ (B4 + |eta| * B3) * |Z x| := by
      dsimp only [q4]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
    have hs := (sq_le_sq₀ (abs_nonneg q4)
      (mul_nonneg hcoeff0 (abs_nonneg (Z x)))).2 hab
    simpa only [sq_abs, mul_pow] using hs
  calc
    weightedFluxDerivativeExpanded p eta u v U W Wx Z Zx t x ^ 2 =
        (q1 + q2 + q3 + q4) ^ 2 := by
      dsimp only [weightedFluxDerivativeExpanded, q1, q2, q3, q4]
    _ ≤ 4 * (q1 ^ 2 + q2 ^ 2 + q3 ^ 2 + q4 ^ 2) :=
      four_term_sq_le_four_sum_sq q1 q2 q3 q4
    _ ≤ 4 *
        (B1 ^ 2 * Wx x ^ 2 +
          (B2 + B0 + |eta| * B1) ^ 2 * W x ^ 2 +
          B3 ^ 2 * Zx x ^ 2 +
          (B4 + |eta| * B3) ^ 2 * Z x ^ 2) := by
      nlinarith
/-- Static `L2` closure for the corrected weighted flux derivative.  The
measurability premise is explicit; canonical positive-time trajectories
supply it from their BUC flux-derivative representative. -/
theorem weightedFluxDerivativeExpanded_sq_integrable
    (p : CMParams) {eta t B1 B2 B0 B3 B4 : ℝ}
    {u v : ℝ → ℝ → ℝ} {U W Wx Z Zx : ℝ → ℝ}
    (hsource_meas : AEStronglyMeasurable
      (weightedFluxDerivativeExpanded p eta u v U W Wx Z Zx t))
    (hb1 : ∀ x, |fluxB1 p u v t x| ≤ B1)
    (hb2 : ∀ x, |fluxB2 p u v U t x| ≤ B2)
    (hb0 : ∀ x,
      |correctedChemZeroCoefficient p u v U t x| ≤ B0)
    (hb3 : ∀ x, |fluxB3 p U x| ≤ B3)
    (hb4 : ∀ x, |fluxB4 p U x| ≤ B4)
    (hW2 : Integrable (fun x => W x ^ 2))
    (hWx2 : Integrable (fun x => Wx x ^ 2))
    (hZ2 : Integrable (fun x => Z x ^ 2))
    (hZx2 : Integrable (fun x => Zx x ^ 2)) :
    Integrable (fun x =>
      weightedFluxDerivativeExpanded p eta
        u v U W Wx Z Zx t x ^ 2) := by
  let major : ℝ → ℝ := fun x => 4 *
    (B1 ^ 2 * Wx x ^ 2 +
      (B2 + B0 + |eta| * B1) ^ 2 * W x ^ 2 +
      B3 ^ 2 * Zx x ^ 2 +
      (B4 + |eta| * B3) ^ 2 * Z x ^ 2)
  have hmajor : Integrable major := by
    have h1 := hWx2.const_mul (B1 ^ 2)
    have h2 := hW2.const_mul ((B2 + B0 + |eta| * B1) ^ 2)
    have h3 := hZx2.const_mul (B3 ^ 2)
    have h4 := hZ2.const_mul ((B4 + |eta| * B3) ^ 2)
    exact (((h1.add h2).add h3).add h4).const_mul 4
  refine hmajor.mono' (hsource_meas.pow 2) ?_
  filter_upwards with x
  have hsq := weightedFluxDerivativeExpanded_sq_le
    (p := p) (eta := eta) (t := t) (x := x)
    (u := u) (v := v) (U := U) (W := W) (Wx := Wx) (Z := Z) (Zx := Zx)
    (hb1 x) (hb2 x) (hb0 x) (hb3 x) (hb4 x)
  have hnonneg : 0 ≤
      weightedFluxDerivativeExpanded p eta u v U W Wx Z Zx t x ^ 2 :=
    sq_nonneg _
  simpa only [major, Real.norm_eq_abs, abs_of_nonneg hnonneg] using hsq
/-- Integral-bound form of
`weightedFluxDerivativeExpanded_sq_integrable`.  This is the static
estimate used uniformly on a stronger-weight positive-time window. -/
theorem weightedFluxDerivativeExpanded_sq_integrable_and_integral_le
    (p : CMParams) {eta t B1 B2 B0 B3 B4 : ℝ}
    {u v : ℝ → ℝ → ℝ} {U W Wx Z Zx : ℝ → ℝ}
    (hsource_meas : AEStronglyMeasurable
      (weightedFluxDerivativeExpanded p eta u v U W Wx Z Zx t))
    (hb1 : ∀ x, |fluxB1 p u v t x| ≤ B1)
    (hb2 : ∀ x, |fluxB2 p u v U t x| ≤ B2)
    (hb0 : ∀ x,
      |correctedChemZeroCoefficient p u v U t x| ≤ B0)
    (hb3 : ∀ x, |fluxB3 p U x| ≤ B3)
    (hb4 : ∀ x, |fluxB4 p U x| ≤ B4)
    (hW2 : Integrable (fun x => W x ^ 2))
    (hWx2 : Integrable (fun x => Wx x ^ 2))
    (hZ2 : Integrable (fun x => Z x ^ 2))
    (hZx2 : Integrable (fun x => Zx x ^ 2)) :
    Integrable (fun x =>
        weightedFluxDerivativeExpanded p eta
          u v U W Wx Z Zx t x ^ 2) ∧
      (∫ x : ℝ,
        weightedFluxDerivativeExpanded p eta
          u v U W Wx Z Zx t x ^ 2) ≤
        4 *
          (B1 ^ 2 * (∫ x : ℝ, Wx x ^ 2) +
            (B2 + B0 + |eta| * B1) ^ 2 * (∫ x : ℝ, W x ^ 2) +
            B3 ^ 2 * (∫ x : ℝ, Zx x ^ 2) +
            (B4 + |eta| * B3) ^ 2 * (∫ x : ℝ, Z x ^ 2)) := by
  have hsource := weightedFluxDerivativeExpanded_sq_integrable p
    hsource_meas hb1 hb2 hb0 hb3 hb4 hW2 hWx2 hZ2 hZx2
  refine ⟨hsource, ?_⟩
  let f1 : ℝ → ℝ := fun x => B1 ^ 2 * Wx x ^ 2
  let f2 : ℝ → ℝ := fun x =>
    (B2 + B0 + |eta| * B1) ^ 2 * W x ^ 2
  let f3 : ℝ → ℝ := fun x => B3 ^ 2 * Zx x ^ 2
  let f4 : ℝ → ℝ := fun x =>
    (B4 + |eta| * B3) ^ 2 * Z x ^ 2
  let major : ℝ → ℝ := fun x =>
    4 * (f1 x + f2 x + f3 x + f4 x)
  have hf1 : Integrable f1 := hWx2.const_mul (B1 ^ 2)
  have hf2 : Integrable f2 :=
    hW2.const_mul ((B2 + B0 + |eta| * B1) ^ 2)
  have hf3 : Integrable f3 := hZx2.const_mul (B3 ^ 2)
  have hf4 : Integrable f4 :=
    hZ2.const_mul ((B4 + |eta| * B3) ^ 2)
  have hf12 : Integrable (fun x => f1 x + f2 x) := hf1.add hf2
  have hf123 : Integrable (fun x => f1 x + f2 x + f3 x) :=
    hf12.add hf3
  have hsum : Integrable (fun x => f1 x + f2 x + f3 x + f4 x) :=
    hf123.add hf4
  have hmajor : Integrable major := hsum.const_mul 4
  have hpoint : ∀ x,
      weightedFluxDerivativeExpanded p eta
          u v U W Wx Z Zx t x ^ 2 ≤ major x := by
    intro x
    simpa only [major, f1, f2, f3, f4] using
      (weightedFluxDerivativeExpanded_sq_le p
        (hb1 x) (hb2 x) (hb0 x) (hb3 x) (hb4 x))
  calc
    (∫ x : ℝ,
        weightedFluxDerivativeExpanded p eta
          u v U W Wx Z Zx t x ^ 2) ≤ ∫ x : ℝ, major x :=
      integral_mono hsource hmajor hpoint
    _ = 4 *
          (B1 ^ 2 * (∫ x : ℝ, Wx x ^ 2) +
            (B2 + B0 + |eta| * B1) ^ 2 * (∫ x : ℝ, W x ^ 2) +
            B3 ^ 2 * (∫ x : ℝ, Zx x ^ 2) +
            (B4 + |eta| * B3) ^ 2 * (∫ x : ℝ, Z x ^ 2)) := by
      rw [show major = fun x => 4 * (f1 x + f2 x + f3 x + f4 x) by rfl,
        integral_const_mul, integral_add hf123 hf4,
        integral_add hf12 hf3, integral_add hf1 hf2]
      simp only [f1, f2, f3, f4, integral_const_mul]
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem solution
    (p : CMParams) {M T eta c t : ℝ}
    {u v : ℝ → ℝ → ℝ} {U V : ℝ → ℝ}
    (hchi : p.χ ≠ 0)
    (hc : correctedCStarStar p p.χ < c)
    (heta : 0 < eta) (hetaCap : eta < stabilityWeightCap p)
    (hsol : IsClassicalSolution p T u v) (ht0 : 0 < t) (htT : t < T)
    (hTW : IsTravelingWave p c U V)
    (hreg : TravelingWaveRegularity p c U V)
    (hbound : HasWaveUpperTailBound p c U)
    (hMChiM : MChi p ≤ M)
    (hu2 : ContDiff ℝ 2 (coMovingPath c u t))
    (hv2 : ContDiff ℝ 2 (coMovingPath c v t))
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V)
    (huM : ∀ x, coMovingPath c u t x ∈ Set.Icc (0 : ℝ) M)
    (hvEq : coMovingPath c v t =
      frozenElliptic p (coMovingPath c u t))
    (hclose : Integrable (fun x =>
      Real.exp (2 * eta * x) * |coMovingPath c u t x - U x| ^ 2))
    (hWx2 : Integrable (fun x =>
      weightedPopulationX eta (coMovingPath c u) U t x ^ 2)) :
    Integrable (fun x : ℝ =>
        (Real.exp (eta * x) *
          (deriv
              (fun y => (coMovingPath c u t y) ^ p.m *
                deriv (coMovingPath c v t) y) x -
            deriv (fun y => (U y) ^ p.m * deriv V y) x)) ^ 2) ∧
      (∫ x : ℝ,
        (Real.exp (eta * x) *
          (deriv
              (fun y => (coMovingPath c u t y) ^ p.m *
                deriv (coMovingPath c v t) y) x -
            deriv (fun y => (U y) ^ p.m * deriv V y) x)) ^ 2) ≤
        weightedFluxDerivativeH1SquareBound p M eta
          (∫ x : ℝ,
            Real.exp (2 * eta * x) *
              |coMovingPath c u t x - U x| ^ 2)
          (∫ x : ℝ,
            weightedPopulationX eta
              (coMovingPath c u) U t x ^ 2) := by
  have hMChi1 : 1 ≤ MChi p := MChi_ge_one_of_travelingWave hTW hbound
  have hM1 : 1 ≤ M := hMChi1.trans hMChiM
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have huC : IsCUnifBdd (coMovingPath c u t) := by
    refine ⟨hu2.continuous, ⟨M, fun x => ?_⟩⟩
    rw [abs_of_nonneg (huM x).1]
    exact (huM x).2
  have hUC : IsCUnifBdd U :=
    U_isCUnifBdd_of_continuous hbound hreg.U_cont
  have hUM : ∀ x, U x ∈ Set.Icc (0 : ℝ) M :=
    fun x => ⟨(hTW.U_pos x).le, (hbound.le_MChi x).trans hMChiM⟩
  have hVEq : V = frozenElliptic p U :=
    IsTravelingWave.V_eq_frozenElliptic_full hTW hbound hreg
  have hgamma0 : 0 ≤ p.γ := zero_le_one.trans p.hγ
  have hugamma : ∀ x, (coMovingPath c u t x) ^ p.γ ≤ M ^ p.γ :=
    fun x => Real.rpow_le_rpow (huM x).1 (huM x).2 hgamma0
  have hvUpper : ∀ x, coMovingPath c v t x ≤ M ^ p.γ := by
    intro x
    rw [hvEq]
    exact frozenElliptic_le_of_rpow_le p (Real.rpow_nonneg hM0 _)
      hu2.continuous (fun y => (huM y).1) hugamma x
  have hvM : ∀ x,
      coMovingPath c v t x ∈ Set.Icc (0 : ℝ) (M ^ p.γ) := by
    intro x
    constructor
    · rw [hvEq]
      exact frozenElliptic_nonneg p (fun y => (huM y).1) x
    · exact hvUpper x
  have hvDeriv : ∀ x,
      |deriv (coMovingPath c v t) x| ≤ M ^ p.γ := by
    intro x
    have hx := hvUpper x
    rw [hvEq] at hx ⊢
    exact (frozenElliptic_deriv_abs_le p huC
      (fun y => (huM y).1) x).trans hx
  have hspeed := remark5SpeedCondition_of_correctedCStarStar_lt p hc
  have hbarrier := barrierSpeed_lt_of_correctedCStarStar_lt p hc
  have hcoeff : ∀ x,
      |fluxB1 p (coMovingPath c u) (coMovingPath c v) t x| ≤
          commonB1 p M ∧
        |fluxB2 p (coMovingPath c u) (coMovingPath c v) U t x| ≤
          commonB2 p M ∧
        |fluxB3 p U x| ≤ commonB3 p M ∧
        |fluxB4 p U x| ≤ commonB4 p M := by
    intro x
    have hx := coefficientBounds_of_barrier_speed_common_bound p
      (sigma := waveSigma) (t := t) (x := x)
      (by norm_num [waveSigma]) hchi hspeed hbarrier hTW hreg hbound
      hMChiM (huM x) (hvDeriv x)
    simpa only [commonB1, commonB2, commonB3,
      commonB4, concreteLu] using hx
  have heta1 : eta < 1 := by
    have hcap1 : stabilityWeightCap p ≤ 1 := by
      unfold stabilityWeightCap
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
    exact hetaCap.trans_le hcap1
  have hsignal := weightedSignal_resolver_data p hM1 heta heta1
    huC hUC huM hUM hvEq hVEq
    (hv2.differentiable (by norm_num))
    (hV2.differentiable (by norm_num)) hclose
  have hW2 : Integrable (fun x =>
      weightedPopulation eta (coMovingPath c u) U t x ^ 2) := by
    refine hclose.congr (Eventually.of_forall fun x => ?_)
    change Real.exp (2 * eta * x) *
        |coMovingPath c u t x - U x| ^ 2 =
      (Real.exp (eta * x) * (coMovingPath c u t x - U x)) ^ 2
    rw [mul_pow, sq_abs]
    congr 1
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  let actual : ℝ → ℝ := fun x =>
    Real.exp (eta * x) *
      (deriv
          (fun y => (coMovingPath c u t y) ^ p.m *
            deriv (coMovingPath c v t) y) x -
        deriv (fun y => (U y) ^ p.m * deriv V y) x)
  let physical : ℝ → ℝ := fun x => Real.exp (eta * x) *
    ((p.m * (coMovingPath c u t x) ^ (p.m - 1) *
          deriv (coMovingPath c u t) x * deriv (coMovingPath c v t) x +
        (coMovingPath c u t x) ^ p.m *
          (coMovingPath c v t x - (coMovingPath c u t x) ^ p.γ)) -
      (p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
        (U x) ^ p.m * (V x - (U x) ^ p.γ)))
  have hphysical_cont : Continuous physical := by
    have hexp : Continuous (fun x : ℝ => Real.exp (eta * x)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hu : Continuous (coMovingPath c u t) := hu2.continuous
    have hv : Continuous (coMovingPath c v t) := hv2.continuous
    have hU : Continuous U := hU2.continuous
    have hV : Continuous V := hV2.continuous
    have hux : Continuous (deriv (coMovingPath c u t)) :=
      hu2.continuous_deriv (by norm_num)
    have hvx : Continuous (deriv (coMovingPath c v t)) :=
      hv2.continuous_deriv (by norm_num)
    have hUx : Continuous (deriv U) := hU2.continuous_deriv (by norm_num)
    have hVx : Continuous (deriv V) := hV2.continuous_deriv (by norm_num)
    have hm0 : 0 ≤ p.m := zero_le_one.trans p.hm
    have hm10 : 0 ≤ p.m - 1 := sub_nonneg.mpr p.hm
    have hgamma0' : 0 ≤ p.γ := zero_le_one.trans p.hγ
    have hupowm : Continuous (fun x => (coMovingPath c u t x) ^ p.m) :=
      (Real.continuous_rpow_const hm0).comp hu
    have hupowm1 : Continuous
        (fun x => (coMovingPath c u t x) ^ (p.m - 1)) :=
      (Real.continuous_rpow_const hm10).comp hu
    have hupowgamma : Continuous
        (fun x => (coMovingPath c u t x) ^ p.γ) :=
      (Real.continuous_rpow_const hgamma0').comp hu
    have hUpowm : Continuous (fun x => (U x) ^ p.m) :=
      (Real.continuous_rpow_const hm0).comp hU
    have hUpowm1 : Continuous (fun x => (U x) ^ (p.m - 1)) :=
      (Real.continuous_rpow_const hm10).comp hU
    have hUpowgamma : Continuous (fun x => (U x) ^ p.γ) :=
      (Real.continuous_rpow_const hgamma0').comp hU
    have hdynamic : Continuous (fun x =>
        p.m * (coMovingPath c u t x) ^ (p.m - 1) *
            deriv (coMovingPath c u t) x * deriv (coMovingPath c v t) x +
          (coMovingPath c u t x) ^ p.m *
            (coMovingPath c v t x - (coMovingPath c u t x) ^ p.γ)) :=
      (((continuous_const.mul hupowm1).mul hux).mul hvx).add
        (hupowm.mul (hv.sub hupowgamma))
    have hwave : Continuous (fun x =>
        p.m * (U x) ^ (p.m - 1) * deriv U x * deriv V x +
          (U x) ^ p.m * (V x - (U x) ^ p.γ)) :=
      (((continuous_const.mul hUpowm1).mul hUx).mul hVx).add
        (hUpowm.mul (hV.sub hUpowgamma))
    dsimp only [physical]
    exact hexp.mul (hdynamic.sub hwave)
  have hactual_physical : ∀ x, actual x = physical x := by
    intro x
    dsimp only [actual, physical]
    rw [coMovingFluxDerivative_realization_of_classical
        p hsol ht0 htT (hu2.of_le (by norm_num)) hv2,
      waveFluxDerivative_realization p hTW
        (hU2.of_le (by norm_num)) hV2]
  have hactual_meas : AEStronglyMeasurable actual volume := by
    exact hphysical_cont.aestronglyMeasurable.congr
      (Eventually.of_forall fun x => (hactual_physical x).symm)
  let expanded : ℝ → ℝ :=
    weightedFluxDerivativeExpanded p eta
      (coMovingPath c u) (coMovingPath c v) U
      (weightedPopulation eta (coMovingPath c u) U t)
      (weightedPopulationX eta (coMovingPath c u) U t)
      (weightedSignal eta (coMovingPath c v) V t)
      (weightedSignalX eta (coMovingPath c v) V t) t
  have heq : ∀ x, actual x = expanded x := by
    intro x
    exact weightedFluxDerivativeExpanded_eq p hsol ht0 htT hTW
      (huM x).1 (hTW.U_pos x).le
      (hu2.of_le (by norm_num)) hv2 (hU2.of_le (by norm_num)) hV2
  have hexpanded_meas : AEStronglyMeasurable expanded volume := by
    exact hactual_meas.congr (Eventually.of_forall heq)
  have hb0 : ∀ x,
      |correctedChemZeroCoefficient p
        (coMovingPath c u) (coMovingPath c v) U t x| ≤
        (2 * p.m + p.γ) * M ^ (p.m + p.γ - 1) := by
    intro x
    exact correctedChemZeroCoefficient_abs_le p
      hM0 (huM x) (hUM x) (hvM x)
  have hexpanded_data :=
    weightedFluxDerivativeExpanded_sq_integrable_and_integral_le p
      hexpanded_meas (fun x => (hcoeff x).1)
      (fun x => (hcoeff x).2.1) hb0
      (fun x => (hcoeff x).2.2.1) (fun x => (hcoeff x).2.2.2)
      hW2 hWx2 hsignal.1 hsignal.2.1
  have hactual_int : Integrable (fun x => actual x ^ 2) := by
    refine hexpanded_data.1.congr (Eventually.of_forall fun x => ?_)
    change expanded x ^ 2 = actual x ^ 2
    rw [heq x]
  refine ⟨by simpa only [actual] using hactual_int, ?_⟩
  have hintegral_eq : (∫ x : ℝ, actual x ^ 2) =
      ∫ x : ℝ, expanded x ^ 2 := by
    apply integral_congr_ae
    filter_upwards with x
    rw [heq x]
  have hWIntegral :
      (∫ x : ℝ,
          weightedPopulation eta (coMovingPath c u) U t x ^ 2) =
        ∫ x : ℝ,
          Real.exp (2 * eta * x) *
            |coMovingPath c u t x - U x| ^ 2 := by
    apply integral_congr_ae
    filter_upwards with x
    change (Real.exp (eta * x) *
        (coMovingPath c u t x - U x)) ^ 2 =
      Real.exp (2 * eta * x) *
        |coMovingPath c u t x - U x| ^ 2
    rw [mul_pow, sq_abs]
    congr 1
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hZxTerm :
      commonB3 p M ^ 2 *
          (∫ x : ℝ,
            weightedSignalX eta (coMovingPath c v) V t x ^ 2) ≤
        commonB3 p M ^ 2 *
          (weightedResolverVxFactor p M eta *
            ∫ x : ℝ,
              weightedPopulation eta
                (coMovingPath c u) U t x ^ 2) :=
    mul_le_mul_of_nonneg_left hsignal.2.2.2 (sq_nonneg _)
  have hZTerm :
      (commonB4 p M + |eta| * commonB3 p M) ^ 2 *
          (∫ x : ℝ,
            weightedSignal eta (coMovingPath c v) V t x ^ 2) ≤
        (commonB4 p M + |eta| * commonB3 p M) ^ 2 *
          (weightedResolverVFactor p M eta *
            ∫ x : ℝ,
              weightedPopulation eta
                (coMovingPath c u) U t x ^ 2) :=
    mul_le_mul_of_nonneg_left hsignal.2.2.1 (sq_nonneg _)
  calc
    (∫ x : ℝ,
        (Real.exp (eta * x) *
          (deriv
              (fun y => (coMovingPath c u t y) ^ p.m *
                deriv (coMovingPath c v t) y) x -
            deriv (fun y => (U y) ^ p.m * deriv V y) x)) ^ 2) =
        ∫ x : ℝ, expanded x ^ 2 := by
      simpa only [actual] using hintegral_eq
    _ ≤ 4 *
        (commonB1 p M ^ 2 *
            (∫ x : ℝ,
              weightedPopulationX eta
                (coMovingPath c u) U t x ^ 2) +
          (commonB2 p M +
              (2 * p.m + p.γ) * M ^ (p.m + p.γ - 1) +
              |eta| * commonB1 p M) ^ 2 *
            (∫ x : ℝ,
              weightedPopulation eta
                (coMovingPath c u) U t x ^ 2) +
          commonB3 p M ^ 2 *
            (∫ x : ℝ,
              weightedSignalX eta
                (coMovingPath c v) V t x ^ 2) +
          (commonB4 p M + |eta| * commonB3 p M) ^ 2 *
            (∫ x : ℝ,
              weightedSignal eta
                (coMovingPath c v) V t x ^ 2)) :=
      hexpanded_data.2
    _ ≤ 4 *
        (commonB1 p M ^ 2 *
            (∫ x : ℝ,
              weightedPopulationX eta
                (coMovingPath c u) U t x ^ 2) +
          (commonB2 p M +
              (2 * p.m + p.γ) * M ^ (p.m + p.γ - 1) +
              |eta| * commonB1 p M) ^ 2 *
            (∫ x : ℝ,
              weightedPopulation eta
                (coMovingPath c u) U t x ^ 2) +
          commonB3 p M ^ 2 *
            (weightedResolverVxFactor p M eta *
              ∫ x : ℝ,
                weightedPopulation eta
                  (coMovingPath c u) U t x ^ 2) +
          (commonB4 p M + |eta| * commonB3 p M) ^ 2 *
            (weightedResolverVFactor p M eta *
              ∫ x : ℝ,
                weightedPopulation eta
                  (coMovingPath c u) U t x ^ 2)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl hZxTerm) hZTerm) (by norm_num)
    _ = weightedFluxDerivativeH1SquareBound p M eta
          (∫ x : ℝ,
            Real.exp (2 * eta * x) *
              |coMovingPath c u t x - U x| ^ 2)
          (∫ x : ℝ,
            weightedPopulationX eta
              (coMovingPath c u) U t x ^ 2) := by
      unfold weightedFluxDerivativeH1SquareBound
      rw [hWIntegral]
