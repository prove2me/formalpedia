-- Prove2me | solution 1 for StructEstMDP.FiniteTime.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:11:40.17285+00:00
-- url     : https://prove2.me/submissions/fe279100-5037-4a54-9ca5-53c2a518204f

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting

open FoundationsML.ReinforcementLearning MeasureTheory StructEstMDP.FiniteTime

namespace Aux_lemma_5

theorem softmax_isPolicy {S A : Type*} [Fintype A] [Nonempty A] (w : S → A → ℝ) :
    IsPolicy (softmax w) := by
  intro s
  have hpos : 0 < ∑ b, Real.exp (w s b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun a => div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  simp only [softmax, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- `softmax(y)_a ≤ e^{2η} softmax(x)_a` when `‖x − y‖_∞ ≤ η`. -/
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

/-- softmax is Lipschitz from the sup norm to the `ℓ¹` norm (with constant 15). -/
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

theorem stateDist_zero {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (π : S → A → ℝ) (s : S) :
    stateDist P ρ π 0 s = ρ s := by
  simp [stateDist, OccupationDist]

theorem stateDist_succ {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (π : S → A → ℝ) (t : ℕ) (s' : S) :
    stateDist P ρ π (t + 1) s' = ∑ s, stateDist P ρ π t s * InducedTransition π P s s' := by
  simp only [stateDist, OccupationDist, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s0 _ => by ring

theorem IT_l1 {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (π π' : S → A → ℝ) (s : S) :
    ∑ s', |InducedTransition π P s s' - InducedTransition π' P s s'| ≤
      ∑ a, |π s a - π' s a| := by
  unfold InducedTransition
  calc ∑ s', |∑ a, π s a * P s a s' - ∑ a, π' s a * P s a s'|
      ≤ ∑ s', ∑ a, |π s a - π' s a| * P s a s' := by
        refine Finset.sum_le_sum fun s' _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← sub_mul, abs_mul, abs_of_nonneg ((hP s a).1 s')]
    _ = ∑ a, |π s a - π' s a| := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, (hP s _).2, mul_one]

theorem stateDist_diff {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (ρ : S → ℝ) (hρ : IsDist ρ)
    (π π' : S → A → ℝ) (hπ : IsPolicy π) (hπ' : IsPolicy π') (Δ : ℝ)
    (hΔ : ∀ s, ∑ a, |π s a - π' s a| ≤ Δ) (t : ℕ) :
    ∑ s, |stateDist P ρ π t s - stateDist P ρ π' t s| ≤ t * Δ := by
  have hIT0 : ∀ s s', 0 ≤ InducedTransition π P s s' := fun s s' =>
    Finset.sum_nonneg fun a _ => mul_nonneg ((hπ s).1 a) ((hP s a).1 s')
  have hIT1 : ∀ s, ∑ s', InducedTransition π P s s' = 1 := by
    intro s
    unfold InducedTransition
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hP s _).2, mul_one]
    exact (hπ s).2
  induction t with
  | zero => simp [stateDist_zero]
  | succ t ih =>
    simp only [stateDist_succ]
    set μ := stateDist P ρ π t
    set μ' := stateDist P ρ π' t
    have hμ' := stateDist_prob P hP ρ hρ π' hπ' t
    calc ∑ s', |∑ s, μ s * InducedTransition π P s s' - ∑ s, μ' s * InducedTransition π' P s s'|
        ≤ ∑ s', ∑ s, (|μ s - μ' s| * InducedTransition π P s s' +
            μ' s * |InducedTransition π P s s' - InducedTransition π' P s s'|) := by
          refine Finset.sum_le_sum fun s' _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
          have e : μ s * InducedTransition π P s s' - μ' s * InducedTransition π' P s s' =
              (μ s - μ' s) * InducedTransition π P s s' +
                μ' s * (InducedTransition π P s s' - InducedTransition π' P s s') := by ring
          rw [e]
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (hIT0 s s'), abs_of_nonneg (hμ'.1 s)]
      _ = ∑ s, |μ s - μ' s| + ∑ s, μ' s *
            ∑ s', |InducedTransition π P s s' - InducedTransition π' P s s'| := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun s _ => ?_
            rw [← Finset.mul_sum, hIT1, mul_one]
          · refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
      _ ≤ t * Δ + ∑ s, μ' s * Δ := by
          refine add_le_add ih (Finset.sum_le_sum fun s _ => ?_)
          exact mul_le_mul_of_nonneg_left ((IT_l1 P hP π π' s).trans (hΔ s)) (hμ'.1 s)
      _ = ((t + 1 : ℕ) : ℝ) * Δ := by
          rw [← Finset.sum_mul, hμ'.2]; push_cast; ring

end Aux_lemma_5

open Aux_lemma_5 in
theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hρ : IsDist ρ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (h2 : Assumption2 P) :
    ∃ Cd : ℝ, 0 < Cd ∧ ∀ w w' : S → A → ℝ,
      tvDist (visitation P γ ρ (softmax w)) (visitation P γ ρ (softmax w')) ≤
        Cd * frobNorm (w - w') := by
  set Cg := ∑' t : ℕ, (t : ℝ) * γ ^ t with hCg
  have hγn : ‖γ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hγ0]; exact hγ1
  have hCg0 : 0 ≤ Cg := tsum_nonneg fun t => mul_nonneg (Nat.cast_nonneg t) (pow_nonneg hγ0 t)
  have h1γ : 0 < 1 - γ := by linarith
  refine ⟨15 / 2 * (1 + (1 - γ) * Cg), by positivity, fun w w' => ?_⟩
  set π := softmax w
  set π' := softmax w'
  have hπ : IsPolicy π := softmax_isPolicy w
  have hπ' : IsPolicy π' := softmax_isPolicy w'
  set η := frobNorm (w - w') with hη
  have hwη : ∀ s a, |w s a - w' s a| ≤ η := by
    intro s a
    rw [hη, frobNorm, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    have h1 : (w - w') s a ^ 2 ≤ ∑ a', (w - w') s a' ^ 2 :=
      Finset.single_le_sum (f := fun a' => (w - w') s a' ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ a)
    have h2 : ∑ a', (w - w') s a' ^ 2 ≤ ∑ s', ∑ a', (w - w') s' a' ^ 2 :=
      Finset.single_le_sum (f := fun s' => ∑ a', (w - w') s' a' ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ s)
    simpa using h1.trans h2
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  set Δ := 15 * η with hΔ
  have hπΔ : ∀ s, ∑ a, |π s a - π' s a| ≤ Δ := fun s => softmax_l1 w w' s η (hwη s)
  -- discounted state measures
  have hμ := stateDist_prob P hP ρ hρ π hπ
  have hμ' := stateDist_prob P hP ρ hρ π' hπ'
  have hgeo := summable_geometric_of_lt_one hγ0 hγ1
  have hsumm : ∀ (σ : S → A → ℝ), IsPolicy σ → ∀ s,
      Summable (fun t : ℕ => γ ^ t * stateDist P ρ σ t s) := by
    intro σ hσ s
    refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hγ0 t)
      ((stateDist_prob P hP ρ hρ σ hσ t).1 s)) (fun t => ?_) hgeo
    have h1 : stateDist P ρ σ t s ≤ 1 := by
      rw [← (stateDist_prob P hP ρ hρ σ hσ t).2]
      exact Finset.single_le_sum (f := fun x => stateDist P ρ σ t x)
        (fun x _ => (stateDist_prob P hP ρ hρ σ hσ t).1 x) (Finset.mem_univ s)
    exact mul_le_of_le_one_right (pow_nonneg hγ0 t) h1
  set ν := fun s => ∑' t : ℕ, γ ^ t * stateDist P ρ π t s with hν
  set ν' := fun s => ∑' t : ℕ, γ ^ t * stateDist P ρ π' t s with hν'
  have hν0 : ∀ s, 0 ≤ ν s := fun s =>
    tsum_nonneg fun t => mul_nonneg (pow_nonneg hγ0 t) ((hμ t).1 s)
  have hνsum : ∑ s, ν s = 1 / (1 - γ) := by
    simp only [hν]
    rw [← Summable.tsum_finsetSum (fun s _ => hsumm π hπ s)]
    simp only [← Finset.mul_sum, (hμ _).2, mul_one]
    rw [tsum_geometric_of_lt_one hγ0 hγ1, one_div]
  have hνdiff : ∑ s, |ν s - ν' s| ≤ Δ * Cg := by
    have hdsumm : ∀ s, Summable (fun t : ℕ =>
        γ ^ t * |stateDist P ρ π t s - stateDist P ρ π' t s|) := by
      intro s
      refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hγ0 t) (abs_nonneg _))
        (fun t => ?_) ((hsumm π hπ s).add (hsumm π' hπ' s))
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 t)
      rw [abs_le]; constructor <;> linarith [(hμ t).1 s, (hμ' t).1 s]
    have hpt : ∀ s, |ν s - ν' s| ≤ ∑' t : ℕ,
        γ ^ t * |stateDist P ρ π t s - stateDist P ρ π' t s| := by
      intro s
      simp only [hν, hν']
      rw [← (hsumm π hπ s).tsum_sub (hsumm π' hπ' s)]
      have := norm_tsum_le_tsum_norm (f := fun t : ℕ =>
        γ ^ t * stateDist P ρ π t s - γ ^ t * stateDist P ρ π' t s) (by
          refine (hdsumm s).congr fun t => ?_
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)])
      rw [Real.norm_eq_abs] at this
      refine this.trans (le_of_eq (tsum_congr fun t => ?_))
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
    calc ∑ s, |ν s - ν' s| ≤ ∑ s, ∑' t : ℕ,
          γ ^ t * |stateDist P ρ π t s - stateDist P ρ π' t s| := Finset.sum_le_sum fun s _ => hpt s
      _ = ∑' t : ℕ, γ ^ t * ∑ s, |stateDist P ρ π t s - stateDist P ρ π' t s| := by
          rw [← Summable.tsum_finsetSum (fun s _ => hdsumm s)]
          simp only [Finset.mul_sum]
      _ ≤ ∑' t : ℕ, Δ * ((t : ℝ) * γ ^ t) := by
          have hs2 : Summable (fun t : ℕ => Δ * ((t : ℝ) * γ ^ t)) :=
            ((summable_pow_mul_geometric_of_norm_lt_one 1 hγn).congr (fun t => by simp)).mul_left Δ
          refine Summable.tsum_le_tsum (fun t => ?_) ?_ hs2
          · have := stateDist_diff P hP ρ hρ π π' hπ hπ' Δ hπΔ t
            calc γ ^ t * ∑ s, |stateDist P ρ π t s - stateDist P ρ π' t s| ≤ γ ^ t * (t * Δ) :=
                  mul_le_mul_of_nonneg_left this (pow_nonneg hγ0 t)
              _ = Δ * ((t : ℝ) * γ ^ t) := by ring
          · refine Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hγ0 t)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _)) (fun t => ?_) hs2
            have := stateDist_diff P hP ρ hρ π π' hπ hπ' Δ hπΔ t
            calc γ ^ t * ∑ s, |stateDist P ρ π t s - stateDist P ρ π' t s| ≤ γ ^ t * (t * Δ) :=
                  mul_le_mul_of_nonneg_left this (pow_nonneg hγ0 t)
              _ = Δ * ((t : ℝ) * γ ^ t) := by ring
      _ = Δ * Cg := by rw [tsum_mul_left]
  -- assemble
  have hvis : ∀ σ s a, visitation P γ ρ σ s a =
      (1 - γ) * σ s a * ∑' t : ℕ, γ ^ t * stateDist P ρ σ t s := fun _ _ _ => rfl
  unfold tvDist
  simp only [hvis]
  calc 1 / 2 * ∑ s, ∑ a, |(1 - γ) * π s a * ν s - (1 - γ) * π' s a * ν' s|
      ≤ 1 / 2 * ∑ s, ∑ a, (1 - γ) * (|π s a - π' s a| * ν s + π' s a * |ν s - ν' s|) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
          Finset.sum_le_sum fun a _ => ?_) (by norm_num)
        have e : (1 - γ) * π s a * ν s - (1 - γ) * π' s a * ν' s =
            (1 - γ) * ((π s a - π' s a) * ν s + π' s a * (ν s - ν' s)) := by ring
        rw [e, abs_mul, abs_of_pos h1γ]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (le_of_eq ?_)) h1γ.le
        rw [abs_mul, abs_mul, abs_of_nonneg (hν0 s), abs_of_nonneg ((hπ' s).1 a)]
    _ = 1 / 2 * (1 - γ) * (∑ s, ν s * ∑ a, |π s a - π' s a| + ∑ s, |ν s - ν' s|) := by
        have e1 : ∀ s, ∑ a, (1 - γ) * (|π s a - π' s a| * ν s + π' s a * |ν s - ν' s|) =
            (1 - γ) * (ν s * ∑ a, |π s a - π' s a| + |ν s - ν' s|) := by
          intro s
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, (hπ' s).2]
          ring
        simp only [e1]
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        ring
    _ ≤ 1 / 2 * (1 - γ) * (∑ s, ν s * Δ + Δ * Cg) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (hπΔ s) (hν0 s)) hνdiff) (by positivity)
    _ = 15 / 2 * (1 + (1 - γ) * Cg) * η := by
        rw [← Finset.sum_mul, hνsum, hΔ]
        field_simp
