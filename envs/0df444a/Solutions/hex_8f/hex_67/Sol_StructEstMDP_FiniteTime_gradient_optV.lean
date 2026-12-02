-- Prove2me | solution 1 for StructEstMDP.FiniteTime.gradient_optV
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:41:43.415871+00:00
-- url     : https://prove2.me/submissions/287b70fc-2858-46e6-a025-24b913efe3d8

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting
import Theorems.hex_50.hex_b4.Thm_StructEstMDP_FiniteTime_optQ_fixedPoint
import Theorems.hex_71.hex_12.Thm_StructEstMDP_FiniteTime_optQ_lipschitz
import Theorems.hex_cb.hex_d5.Thm_FoundationsML_ReinforcementLearning_bellman_equations

open FoundationsML.ReinforcementLearning MeasureTheory StructEstMDP.FiniteTime

namespace Aux_gradient_optV

theorem softmax_isPolicy {S A : Type*} [Fintype A] [Nonempty A] (w : S → A → ℝ) :
    IsPolicy (softmax w) := by
  intro s
  have hpos : 0 < ∑ b, Real.exp (w s b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun a => div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  simp only [softmax, ← Finset.sum_div]
  exact div_self hpos.ne'

theorem softmax_ratio {S A : Type*} [Fintype A] [Nonempty A] (x y : S → A → ℝ) (s : S) (η : ℝ)
    (h : ∀ a, |x s a - y s a| ≤ η) (a : A) :
    softmax y s a ≤ Real.exp (2 * η) * softmax x s a := by
  have hZx : 0 < ∑ b, Real.exp (x s b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have hZy : 0 < ∑ b, Real.exp (y s b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have hZ : Real.exp (-η) * ∑ b, Real.exp (x s b) ≤ ∑ b, Real.exp (y s b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by have := abs_le.mp (h b); linarith)
  have hnum : Real.exp (y s a) ≤ Real.exp η * Real.exp (x s a) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by have := abs_le.mp (h a); linarith)
  simp only [softmax]
  rw [div_le_iff₀ hZy]
  calc Real.exp (y s a) ≤ Real.exp η * Real.exp (x s a) := hnum
    _ = Real.exp (2 * η) * (Real.exp (x s a) / ∑ b, Real.exp (x s b)) *
          (Real.exp (-η) * ∑ b, Real.exp (x s b)) := by
        have : Real.exp (2 * η) * Real.exp (-η) = Real.exp η := by
          rw [← Real.exp_add]; ring_nf
        field_simp
        rw [← this]
    _ ≤ Real.exp (2 * η) * (Real.exp (x s a) / ∑ b, Real.exp (x s b)) *
          ∑ b, Real.exp (y s b) := by
        apply mul_le_mul_of_nonneg_left hZ
        positivity

theorem softmax_l1 {S A : Type*} [Fintype A] [Nonempty A] (x y : S → A → ℝ) (s : S) (η : ℝ)
    (h : ∀ a, |x s a - y s a| ≤ η) :
    ∑ a, |softmax x s a - softmax y s a| ≤ 15 * η := by
  have hη : 0 ≤ η := le_trans (abs_nonneg _) (h (Classical.arbitrary A))
  have hpx := softmax_isPolicy x s
  have hpy := softmax_isPolicy y s
  by_cases hη1 : 1 ≤ η
  · calc ∑ a, |softmax x s a - softmax y s a| ≤ ∑ a, (softmax x s a + softmax y s a) :=
          Finset.sum_le_sum fun a _ => by
            rw [abs_le]; constructor <;> linarith [hpx.1 a, hpy.1 a]
      _ = 2 := by rw [Finset.sum_add_distrib, hpx.2, hpy.2]; norm_num
      _ ≤ 15 * η := by linarith
  · push_neg at hη1
    set c := Real.exp (2 * η) - 1 with hc
    have hc_le : c ≤ 15 * η := by
      have h1 := Real.add_one_le_exp (-(2 * η))
      have h2 : Real.exp (2 * η) * Real.exp (-(2 * η)) = 1 := by
        rw [← Real.exp_add]; simp
      have he : Real.exp (2 * η) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
      have he2 : Real.exp 2 < 7.4 := by
        have := Real.exp_one_lt_d9
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      -- e^{2η} - 1 ≤ 2η e^{2η}
      have h3 : Real.exp (2 * η) - 1 ≤ 2 * η * Real.exp (2 * η) := by
        nlinarith [Real.exp_pos (2 * η)]
      have : 2 * η * Real.exp (2 * η) ≤ 2 * η * 7.4 := by
        apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
      linarith
    have hterm : ∀ a, |softmax x s a - softmax y s a| ≤ c * softmax x s a := by
      intro a
      have u1 := softmax_ratio x y s η h a
      have u2 := softmax_ratio y x s η (fun b => by rw [abs_sub_comm]; exact h b) a
      have hexp : Real.exp (2 * η) * Real.exp (-(2 * η)) = 1 := by
        rw [← Real.exp_add]; simp
      have hlow : (2 - Real.exp (2 * η)) * softmax x s a ≤ softmax y s a := by
        -- from u2: softmax x ≤ e^{2η} softmax y, so softmax y ≥ e^{-2η} softmax x ≥ (2 - e^{2η}) softmax x
        have hgeq : 2 - Real.exp (2 * η) ≤ Real.exp (-(2 * η)) := by
          have := Real.add_one_le_exp (2 * η)
          have := Real.add_one_le_exp (-(2 * η))
          nlinarith [Real.exp_pos (2 * η), Real.exp_pos (-(2 * η))]
        have hy : Real.exp (-(2 * η)) * softmax x s a ≤ softmax y s a := by
          calc Real.exp (-(2 * η)) * softmax x s a
              ≤ Real.exp (-(2 * η)) * (Real.exp (2 * η) * softmax y s a) :=
                mul_le_mul_of_nonneg_left u2 (Real.exp_pos _).le
            _ = softmax y s a := by rw [← mul_assoc, mul_comm (Real.exp _), hexp, one_mul]
        exact le_trans (mul_le_mul_of_nonneg_right hgeq (hpx.1 a)) hy
      rw [abs_le]; constructor <;> nlinarith [hpx.1 a]
    calc ∑ a, |softmax x s a - softmax y s a| ≤ ∑ a, c * softmax x s a :=
          Finset.sum_le_sum fun a _ => hterm a
      _ = c := by rw [← Finset.mul_sum, hpx.2, mul_one]
      _ ≤ 15 * η := hc_le

theorem gibbs {A : Type*} [Fintype A] [Nonempty A] (σ x : A → ℝ) (hσ0 : ∀ a, 0 ≤ σ a)
    (hσ1 : ∑ a, σ a = 1) :
    ∑ a, σ a * x a + entropy σ ≤ Real.log (∑ a, Real.exp (x a)) := by
  set Z := ∑ a, Real.exp (x a) with hZdef
  have hZ : 0 < Z := Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have hterm : ∀ a, σ a * x a + Real.negMulLog (σ a) - σ a * Real.log Z ≤
      Real.exp (x a) / Z - σ a := by
    intro a
    rcases (hσ0 a).eq_or_lt with h0 | hpos
    · rw [← h0]; simp only [Real.negMulLog_zero, zero_mul, add_zero, sub_zero]
      positivity
    · have hlog : Real.log (Real.exp (x a) / (σ a * Z)) = x a - Real.log (σ a) - Real.log Z := by
        rw [Real.log_div (Real.exp_pos _).ne' (mul_pos hpos hZ).ne', Real.log_exp,
          Real.log_mul hpos.ne' hZ.ne']; ring
      have hle := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (x a)) (mul_pos hpos hZ))
      rw [hlog] at hle
      have e1 : σ a * x a + Real.negMulLog (σ a) - σ a * Real.log Z =
          σ a * (x a - Real.log (σ a) - Real.log Z) := by
        rw [Real.negMulLog]; ring
      have e2 : Real.exp (x a) / Z - σ a = σ a * (Real.exp (x a) / (σ a * Z) - 1) := by
        field_simp
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left hle hpos.le
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    hσ1, ← Finset.sum_div, ← hZdef, div_self hZ.ne'] at hsum
  unfold entropy
  linarith

theorem gibbs_eq {S A : Type*} [Fintype A] [Nonempty A] (x : S → A → ℝ) (s : S) :
    ∑ a, softmax x s a * x s a + entropy (softmax x s) = logSumExp x s := by
  set Z := ∑ b, Real.exp (x s b) with hZdef
  have hZ : 0 < Z := Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  unfold entropy logSumExp
  rw [← hZdef, ← Finset.sum_add_distrib]
  have : ∀ a, softmax x s a * x s a + Real.negMulLog (softmax x s a) =
      Real.exp (x s a) / Z * Real.log Z := by
    intro a
    simp only [softmax, Real.negMulLog, ← hZdef]
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    ring
  simp only [this, ← Finset.sum_mul, ← Finset.sum_div, ← hZdef, div_self hZ.ne', one_mul]

theorem occ_prob {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (π : S → A → ℝ) (hπ : IsPolicy π)
    (s0 : S) : ∀ t, (∀ s, 0 ≤ OccupationDist π P s0 t s) ∧ ∑ s, OccupationDist π P s0 t s = 1 := by
  have hIT0 : ∀ s s', 0 ≤ InducedTransition π P s s' := fun s s' =>
    Finset.sum_nonneg fun a _ => mul_nonneg ((hπ s).1 a) ((hP s a).1 s')
  have hIT1 : ∀ s, ∑ s', InducedTransition π P s s' = 1 := by
    intro s
    unfold InducedTransition
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hP s _).2, mul_one]
    exact (hπ s).2
  intro t
  induction t with
  | zero =>
    refine ⟨fun s => ?_, ?_⟩
    · simp only [OccupationDist]
      split_ifs <;> norm_num
    · simp [OccupationDist]
  | succ t ih =>
    refine ⟨fun s' => ?_, ?_⟩
    · simp only [OccupationDist]
      exact Finset.sum_nonneg fun s _ => mul_nonneg (ih.1 s) (hIT0 s s')
    · simp only [OccupationDist]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hIT1, mul_one]
      exact ih.2

theorem pv_summable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (π : S → A → ℝ) (hπ : IsPolicy π)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (R : S → A → ℝ) (s : S) :
    Summable (fun t : ℕ => γ ^ t * ∑ s', OccupationDist π P s t s' * InducedReward π R s') := by
  have hocc := occ_prob P hP π hπ s
  have hgeo := summable_geometric_of_lt_one hγ0 hγ1
  refine Summable.of_norm_bounded (hgeo.mul_right (∑ s', |InducedReward π R s'|)) fun t => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 t)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s' _ => ?_)
  rw [abs_mul, abs_of_nonneg ((hocc t).1 s')]
  have hle : OccupationDist π P s t s' ≤ 1 := by
    rw [← (hocc t).2]
    exact Finset.single_le_sum (f := fun x => OccupationDist π P s t x)
      (fun x _ => (hocc t).1 x) (Finset.mem_univ s')
  exact mul_le_of_le_one_left (abs_nonneg _) hle

theorem summable_geom_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (v : ℕ → E) (B : ℝ) (hv : ∀ t, ‖v t‖ ≤ B) :
    Summable (fun t : ℕ => γ ^ t • v t) := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_right B) fun t => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ0 t)]
  exact mul_le_mul_of_nonneg_left (hv t) (pow_nonneg hγ0 t)

theorem stateDist_prob {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (ρ : S → ℝ) (hρ : IsDist ρ)
    (π : S → A → ℝ) (hπ : IsPolicy π) (t : ℕ) :
    (∀ s, 0 ≤ stateDist P ρ π t s) ∧ ∑ s, stateDist P ρ π t s = 1 := by
  refine ⟨fun s => Finset.sum_nonneg fun s0 _ =>
    mul_nonneg (hρ.1 s0) ((occ_prob P hP π hπ s0 t).1 s), ?_⟩
  unfold stateDist
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, (occ_prob P hP π hπ _ t).2, mul_one]
  exact hρ.2

theorem polMean_inner_bound {S A E : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (ρ : S → ℝ) (hρ : IsDist ρ)
    (π : S → A → ℝ) (hπ : IsPolicy π) (f : S × A → E) (B : ℝ) (hf : ∀ x, ‖f x‖ ≤ B) (t : ℕ) :
    ‖∑ s, ∑ a, (stateDist P ρ π t s * π s a) • f (s, a)‖ ≤ B := by
  have hμ := stateDist_prob P hP ρ hρ π hπ t
  calc ‖∑ s, ∑ a, (stateDist P ρ π t s * π s a) • f (s, a)‖
      ≤ ∑ s, ∑ a, (stateDist P ρ π t s * π s a) * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hμ.1 s) ((hπ s).1 a))]
        exact mul_le_mul_of_nonneg_left (hf _) (mul_nonneg (hμ.1 s) ((hπ s).1 a))
    _ = B := by
        simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, (hπ _).2, one_mul]
        rw [hμ.2, one_mul]


/-- Second-order bound for log-sum-exp around `Q`. -/
theorem lse_second {S A : Type*} [Fintype A] [Nonempty A] (Q Q' : S → A → ℝ) (s : S) (δ : ℝ)
    (h : ∀ b, |Q' s b - Q s b| ≤ δ) :
    |logSumExp Q' s - logSumExp Q s - ∑ b, softmax Q s b * (Q' s b - Q s b)| ≤ 15 * δ ^ 2 := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) (h (Classical.arbitrary A))
  have hpQ := softmax_isPolicy Q s
  have hpQ' := softmax_isPolicy Q' s
  have g1 := gibbs (softmax Q s) (Q' s) hpQ.1 hpQ.2
  have e1 := gibbs_eq Q s
  have g2 := gibbs (softmax Q' s) (Q s) hpQ'.1 hpQ'.2
  have e2 := gibbs_eq Q' s
  have hl1 : ∀ x : S → A → ℝ, Real.log (∑ b, Real.exp (x s b)) = logSumExp x s := fun _ => rfl
  rw [hl1] at g1 g2
  have hlow : 0 ≤ logSumExp Q' s - logSumExp Q s - ∑ b, softmax Q s b * (Q' s b - Q s b) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; linarith
  have hup : logSumExp Q' s - logSumExp Q s - ∑ b, softmax Q s b * (Q' s b - Q s b) ≤
      ∑ b, (softmax Q' s b - softmax Q s b) * (Q' s b - Q s b) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]; linarith
  have hl1' := softmax_l1 Q' Q s δ h
  have hup2 : ∑ b, (softmax Q' s b - softmax Q s b) * (Q' s b - Q s b) ≤ 15 * δ * δ := by
    calc ∑ b, (softmax Q' s b - softmax Q s b) * (Q' s b - Q s b)
        ≤ ∑ b, |softmax Q' s b - softmax Q s b| * δ := by
          refine Finset.sum_le_sum fun b _ => ?_
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (h b) (abs_nonneg _)
      _ = (∑ b, |softmax Q' s b - softmax Q s b|) * δ := by rw [Finset.sum_mul]
      _ ≤ 15 * δ * δ := mul_le_mul_of_nonneg_right hl1' hδ
  rw [abs_of_nonneg hlow]
  nlinarith

/-- Quadratic remainder for a function with `L_g`-Lipschitz gradient. -/
theorem reward_rem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (hf : Differentiable ℝ f) (Lg : ℝ)
    (hL : ∀ x y, ‖gradient f x - gradient f y‖ ≤ Lg * ‖x - y‖) (θ h : E) :
    |f (θ + h) - f θ - inner ℝ (gradient f θ) h| ≤ Lg * ‖h‖ ^ 2 := by
  by_cases hh : h = 0
  · subst hh; simp
  have hLg : 0 ≤ Lg := by
    have h1 := hL (θ + h) θ
    have h0 : 0 < ‖θ + h - θ‖ := by simpa using norm_pos_iff.mpr hh
    by_contra hneg
    push_neg at hneg
    nlinarith [norm_nonneg (gradient f (θ + h) - gradient f θ)]
  set φ : E → ℝ := fun y => f y - (InnerProductSpace.toDual ℝ E (gradient f θ)) y with hφ
  have hder : ∀ y ∈ Metric.closedBall θ ‖h‖, HasFDerivWithinAt φ
      ((InnerProductSpace.toDual ℝ E (gradient f y) : E →L[ℝ] ℝ) -
        (InnerProductSpace.toDual ℝ E (gradient f θ) : E →L[ℝ] ℝ)) (Metric.closedBall θ ‖h‖) y := by
    intro y _
    exact ((hf y).hasGradientAt.hasFDerivAt.sub
      (InnerProductSpace.toDual ℝ E (gradient f θ) : E →L[ℝ] ℝ).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ y ∈ Metric.closedBall θ ‖h‖,
      ‖(InnerProductSpace.toDual ℝ E (gradient f y) : E →L[ℝ] ℝ) -
        (InnerProductSpace.toDual ℝ E (gradient f θ) : E →L[ℝ] ℝ)‖ ≤ Lg * ‖h‖ := by
    intro y hy
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    refine (hL y θ).trans ?_
    exact mul_le_mul_of_nonneg_left (by rwa [Metric.mem_closedBall, dist_eq_norm] at hy) hLg
  have := (convex_closedBall θ ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hbound
    (Metric.mem_closedBall_self (norm_nonneg h))
    (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  simp only [hφ, InnerProductSpace.toDual_apply_apply, add_sub_cancel_left, Real.norm_eq_abs] at this
  rw [inner_add_right] at this
  have e : f (θ + h) - (inner ℝ (gradient f θ) θ + inner ℝ (gradient f θ) h) -
      (f θ - inner ℝ (gradient f θ) θ) = f (θ + h) - f θ - inner ℝ (gradient f θ) h := by ring
  rw [e] at this
  calc _ ≤ Lg * ‖h‖ * ‖h‖ := this
    _ = Lg * ‖h‖ ^ 2 := by ring

theorem hasGradientAt_of_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → ℝ) (g θ : E) (C : ℝ)
    (hC : ∀ h, |F (θ + h) - F θ - inner ℝ g h| ≤ C * ‖h‖ ^ 2) : HasGradientAt F g θ := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun h => ?_)
  rw [Real.norm_eq_abs, norm_pow, norm_norm]
  exact hC h

/-- `⟨E_π[∑ γᵗ f], h⟩ = E_π[∑ γᵗ ⟨f, h⟩]`. -/
theorem inner_polMean {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] {p : ℕ}
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : S → ℝ) (hρ : IsDist ρ) (π : S → A → ℝ) (hπ : IsPolicy π)
    (f : S × A → EuclideanSpace ℝ (Fin p)) (B : ℝ) (hf : ∀ x, ‖f x‖ ≤ B)
    (h : EuclideanSpace ℝ (Fin p)) :
    inner ℝ (polMean P γ ρ π f) h = polMean P γ ρ π (fun x => inner ℝ (f x) h) := by
  unfold polMean
  rw [real_inner_comm]
  have hs := summable_geom_smul γ hγ0 hγ1 _ B (polMean_inner_bound P hP ρ hρ π hπ f B hf)
  rw [← innerSL_apply_apply ℝ, ContinuousLinearMap.map_tsum _ hs]
  refine tsum_congr fun t => ?_
  simp only [map_smul, map_sum, innerSL_apply_apply, real_inner_comm h]

/-- `E_{s₀∼ρ}[V^π_u(s₀)] = E_π[∑ γᵗ u(s_t,a_t)]` for a reward `u`. -/
theorem rho_pv_eq_polMean {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : S → ℝ) (π : S → A → ℝ) (hπ : IsPolicy π) (u : S → A → ℝ) :
    ∑ s, ρ s * PolicyValue π P u γ s = polMean P γ ρ π (fun x => u x.1 x.2) := by
  unfold PolicyValue polMean
  simp only [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun s _ => (pv_summable P hP π hπ γ hγ0 hγ1 u s).mul_left (ρ s))]
  refine tsum_congr fun t => ?_
  simp only [smul_eq_mul, stateDist, InducedReward, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun s _ => by ring

/-- Bellman form `V^π_u(s) = ∑ₐ π(a|s) (u(s,a) + γ ∑_{s'} P(s'|s,a) V^π_u(s'))`. -/
theorem pv_bellman {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → A → ℝ) (hπ : IsPolicy π) (u : S → A → ℝ) (s : S) :
    PolicyValue π P u γ s =
      ∑ a, π s a * (u s a + γ * ∑ s', P s a s' * PolicyValue π P u γ s') := by
  rw [bellman_equations π hπ P hP u γ hγ0 hγ1 s]
  simp only [InducedReward, InducedTransition, mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s' _ => by ring

theorem stoch_abs_le {ι : Type*} [Fintype ι] (w X : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1) (K : ℝ) (hX : ∀ i, |X i| ≤ K) : |∑ i, w i * X i| ≤ K := by
  calc |∑ i, w i * X i| ≤ ∑ i, |w i * X i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * K := Finset.sum_le_sum fun i _ => by
        rw [abs_mul, abs_of_nonneg (hw0 i)]; exact mul_le_mul_of_nonneg_left (hX i) (hw0 i)
    _ = K := by rw [← Finset.sum_mul, hw1, one_mul]

end Aux_gradient_optV

open Aux_gradient_optV in
theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hρ : IsDist ρ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Lr Lg : ℝ)
    (h3 : Assumption3 r Lr Lg) (θ : EuclideanSpace ℝ (Fin p)) :
    HasGradientAt (fun θ' => ∑ s, ρ s * optV P γ r θ' s)
      (polMean P γ ρ (optPolicy P γ r θ) (fun x => gradient (r x.1 x.2) θ)) θ := by
  set Lq := Lr / (1 - γ) with hLq
  have h1γ : 0 < 1 - γ := by linarith
  refine hasGradientAt_of_quad _ _ θ (15 * Lq ^ 2 + (Lg + 15 * γ * Lq ^ 2) / (1 - γ)) fun h => ?_
  set Q := optQ P γ r θ with hQ
  set Q' := optQ P γ r (θ + h) with hQ'
  set π := softmax Q with hπdef
  have hπ : IsPolicy π := softmax_isPolicy Q
  set u : S → A → ℝ := fun s a => inner ℝ (gradient (r s a) θ) h with hu
  set V := PolicyValue π P u γ with hV
  set δ := Lq * ‖h‖ with hδ
  have hδQ : ∀ s a, |Q' s a - Q s a| ≤ δ := fun s a => by
    have := optQ_lipschitz P γ hP hγ0 hγ1 r Lr Lg h3 (θ + h) θ s a
    simpa [add_sub_cancel_left] using this
  -- the remainder `R`
  set R : S → ℝ := fun s => logSumExp Q' s - logSumExp Q s - ∑ b, π s b * (Q' s b - Q s b)
    with hR
  have hRb : ∀ s, |R s| ≤ 15 * δ ^ 2 := fun s => lse_second Q Q' s δ (hδQ s)
  set D : S → A → ℝ := fun s a => Q' s a - Q s a - (u s a + γ * ∑ s', P s a s' * V s') with hD
  have hVb : ∀ s, V s = ∑ a, π s a * (u s a + γ * ∑ s', P s a s' * V s') := fun s =>
    pv_bellman P hP γ hγ0 hγ1 π hπ u s
  -- key identity at the state level
  have hkey : ∀ s, logSumExp Q' s - logSumExp Q s - V s = R s + ∑ b, π s b * D s b := by
    intro s
    rw [hVb s]
    simp only [hR, hD, mul_sub, Finset.sum_sub_distrib]
    ring
  -- the fixed-point equations
  have hfpQ := (optQ_fixedPoint P γ hP hγ0 hγ1 r θ).1
  have hfpQ' := (optQ_fixedPoint P γ hP hγ0 hγ1 r (θ + h)).1
  have hrem : ∀ s a, |r s a (θ + h) - r s a θ - u s a| ≤ Lg * ‖h‖ ^ 2 := fun s a =>
    reward_rem (r s a) (h3.2.2 s a).1 Lg (h3.2.2 s a).2.2 θ h
  have hDeq : ∀ s a, D s a = (r s a (θ + h) - r s a θ - u s a) +
      γ * ∑ s', P s a s' * (R s' + ∑ b, π s' b * D s' b) := by
    intro s a
    have e1 : Q' s a = r s a (θ + h) + γ * ∑ s', P s a s' * logSumExp Q' s' := by
      exact (congrFun (congrFun hfpQ' s) a).symm
    have e2 : Q s a = r s a θ + γ * ∑ s', P s a s' * logSumExp Q s' := by
      exact (congrFun (congrFun hfpQ s) a).symm
    have e3 : ∑ s', P s a s' * (R s' + ∑ b, π s' b * D s' b) =
        ∑ s', P s a s' * logSumExp Q' s' - ∑ s', P s a s' * logSumExp Q s' -
          ∑ s', P s a s' * V s' := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [← hkey s']; ring
    rw [e3]
    simp only [hD]
    rw [e1, e2]
    ring
  -- maximal deviation
  obtain ⟨x0, -, hx0⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := S × A))
    (fun x : S × A => |D x.1 x.2|)
  set M := Finset.univ.sup' Finset.univ_nonempty (fun x : S × A => |D x.1 x.2|) with hM
  have hDM : ∀ s a, |D s a| ≤ M := fun s a =>
    Finset.le_sup' (fun x : S × A => |D x.1 x.2|) (Finset.mem_univ (s, a))
  have hstate : ∀ s, |R s + ∑ b, π s b * D s b| ≤ 15 * δ ^ 2 + M := fun s =>
    (abs_add_le _ _).trans (add_le_add (hRb s)
      (stoch_abs_le _ _ (hπ s).1 (hπ s).2 M fun b => hDM s b))
  have hMb : M ≤ Lg * ‖h‖ ^ 2 + γ * (15 * δ ^ 2 + M) := by
    have hst := stoch_abs_le _ _ (hP x0.1 x0.2).1 (hP x0.1 x0.2).2 _ hstate
    calc M = |D x0.1 x0.2| := hx0
      _ ≤ Lg * ‖h‖ ^ 2 + γ * (15 * δ ^ 2 + M) := by
        rw [hDeq]
        refine (abs_add_le _ _).trans (add_le_add (hrem _ _) ?_)
        rw [abs_mul, abs_of_nonneg hγ0]
        exact mul_le_mul_of_nonneg_left hst hγ0
  have hM' : M ≤ (Lg * ‖h‖ ^ 2 + 15 * γ * δ ^ 2) / (1 - γ) := by
    rw [le_div_iff₀ h1γ]; nlinarith
  -- the gradient pairing
  have hgrad : inner ℝ (polMean P γ ρ (optPolicy P γ r θ) (fun x => gradient (r x.1 x.2) θ)) h =
      ∑ s, ρ s * V s := by
    rw [show optPolicy P γ r θ = π from rfl]
    rw [inner_polMean P hP γ hγ0 hγ1 ρ hρ π hπ _ Lr (fun x => (h3.2.2 x.1 x.2).2.1 θ) h,
      rho_pv_eq_polMean P hP γ hγ0 hγ1 ρ π hπ u]
  rw [hgrad]
  have hdiff : (∑ s, ρ s * optV P γ r (θ + h) s) - (∑ s, ρ s * optV P γ r θ s) -
      ∑ s, ρ s * V s = ∑ s, ρ s * (R s + ∑ b, π s b * D s b) := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hkey s]; simp only [optV]; ring
  rw [hdiff]
  have hfin := stoch_abs_le _ _ hρ.1 hρ.2 _ hstate
  refine hfin.trans ?_
  have : δ ^ 2 = Lq ^ 2 * ‖h‖ ^ 2 := by rw [hδ]; ring
  rw [this] at hM' ⊢
  have e : (15 * Lq ^ 2 + (Lg + 15 * γ * Lq ^ 2) / (1 - γ)) * ‖h‖ ^ 2 =
      15 * (Lq ^ 2 * ‖h‖ ^ 2) + (Lg * ‖h‖ ^ 2 + 15 * γ * (Lq ^ 2 * ‖h‖ ^ 2)) / (1 - γ) := by
    field_simp
  rw [e]; linarith
