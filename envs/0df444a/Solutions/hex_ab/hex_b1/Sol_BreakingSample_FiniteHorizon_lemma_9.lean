-- Prove2me | solution 1 for BreakingSample.FiniteHorizon.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T02:36:07.686896+00:00
-- url     : https://prove2.me/submissions/d8245159-edbc-4f93-9fc8-6dd4c800aa59

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_ca.hex_43.Def_BreakingSample_FiniteHorizon_Model

namespace BreakingSampleFHAux

open BreakingSample.FiniteHorizon FoundationsML.ReinforcementLearning

variable {S A : Type} [Fintype S] {H : ℕ}

theorem prop_lt (P : Fin H → S → A → S → ℝ) (π : Fin H → S → A) (ρ : Fin H → S → ℝ) (h : ℕ)
    (hh : h < H) (s : S) :
    propagate P π ρ h s = ρ ⟨h, hh⟩ s +
      ∑ s', P ⟨h, hh⟩ s (π ⟨h, hh⟩ s) s' * propagate P π ρ (h + 1) s' := by
  rw [propagate, dif_pos hh]

theorem prop_ge (P : Fin H → S → A → S → ℝ) (π : Fin H → S → A) (ρ : Fin H → S → ℝ) (h : ℕ)
    (hh : H ≤ h) (s : S) : propagate P π ρ h s = 0 := by
  rw [propagate, dif_neg (by omega)]

theorem prop_nonneg (P : Fin H → S → A → S → ℝ) (hP : ∀ h, IsTransitionKernel (P h))
    (π : Fin H → S → A) (ρ : Fin H → S → ℝ) (hρ : ∀ h s, 0 ≤ ρ h s) (h : ℕ) (s : S) :
    0 ≤ propagate P π ρ h s := by
  have key : ∀ n h, h + n = H → ∀ s, 0 ≤ propagate P π ρ h s := by
    intro n
    induction n with
    | zero => intro h hn s; rw [prop_ge P π ρ h (by omega) s]
    | succ n ih =>
      intro h hn s
      rw [prop_lt P π ρ h (by omega) s]
      exact add_nonneg (hρ _ _) (Finset.sum_nonneg fun y _ =>
        mul_nonneg ((hP _ _ _).1 y) (ih (h + 1) (by omega) y))
  by_cases hh : h ≤ H
  · exact key (H - h) h (by omega) s
  · rw [prop_ge P π ρ h (by omega) s]

theorem prop_le (P : Fin H → S → A → S → ℝ) (hP : ∀ h, IsTransitionKernel (P h))
    (π : Fin H → S → A) (ρ : Fin H → S → ℝ) (hρ : ∀ h s, ρ h s ≤ 1) (h : ℕ) (s : S) :
    propagate P π ρ h s ≤ H := by
  have key : ∀ n : ℕ, ∀ h, h + n = H → ∀ s, propagate P π ρ h s ≤ n := by
    intro n
    induction n with
    | zero => intro h hn s; rw [prop_ge P π ρ h (by omega) s]; simp
    | succ n ih =>
      intro h hn s
      rw [prop_lt P π ρ h (by omega) s]
      have hh : h < H := by omega
      have h2 : ∑ y, P ⟨h, hh⟩ s (π ⟨h, hh⟩ s) y * propagate P π ρ (h + 1) y ≤ n := by
        calc _ ≤ ∑ y, P ⟨h, hh⟩ s (π ⟨h, hh⟩ s) y * (n : ℝ) := Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (ih (h + 1) (by omega) y) ((hP _ _ _).1 y)
          _ = n := by rw [← Finset.sum_mul, (hP _ _ _).2, one_mul]
      have := hρ ⟨h, hh⟩ s
      push_cast
      linarith
  by_cases hh : h ≤ H
  · refine le_trans (key (H - h) h (by omega) s) ?_
    exact_mod_cast Nat.sub_le H h
  · rw [prop_ge P π ρ h (by omega) s]; positivity

/-- The next-level reward `√Var_{P_{h,π}}(V_{h+1})`. -/
noncomputable def sigR (P : Fin H → S → A → S → ℝ) (π : Fin H → S → A) (ρ : Fin H → S → ℝ) :
    Fin H → S → ℝ :=
  fun h s => Real.sqrt (varStep P π h (propagate P π ρ (h.val + 1)) s)

theorem stepW (P : Fin H → S → A → S → ℝ) (hP : ∀ h, IsTransitionKernel (P h))
    (π : Fin H → S → A) (ρ : Fin H → S → ℝ) (hρ : ∀ h s, 0 ≤ ρ h s) (B : ℝ)
    (hB : ∀ k s, propagate P π ρ k s ≤ B) (t : ℝ) (ht : 0 < t) :
    ∀ n : ℕ, ∀ h, h + n = H → ∀ s, propagate P π (sigR P π ρ) h s ≤
      (2 * B * propagate P π ρ h s - propagate P π ρ h s ^ 2) / (2 * t) + t * n / 2 := by
  intro n
  induction n with
  | zero =>
    intro h hn s
    rw [prop_ge P π _ h (by omega) s, prop_ge P π ρ h (by omega) s]
    simp
  | succ n ih =>
    intro h hn s
    have hh : h < H := by omega
    have hp0 := (hP ⟨h, hh⟩ s (π ⟨h, hh⟩ s)).1
    have hp1 := (hP ⟨h, hh⟩ s (π ⟨h, hh⟩ s)).2
    have ha := hρ ⟨h, hh⟩ s
    have hVB := hB h s
    have ihy := fun y => ih (h + 1) (by omega) y
    rw [prop_lt P π ρ h hh s] at hVB
    rw [prop_lt P π (sigR P π ρ) h hh s, prop_lt P π ρ h hh s]
    have hsig : sigR P π ρ ⟨h, hh⟩ s = Real.sqrt
        (∑ y, P ⟨h, hh⟩ s (π ⟨h, hh⟩ s) y * propagate P π ρ (h + 1) y ^ 2 -
          (∑ y, P ⟨h, hh⟩ s (π ⟨h, hh⟩ s) y * propagate P π ρ (h + 1) y) ^ 2) := rfl
    rw [hsig]
    generalize P ⟨h, hh⟩ s (π ⟨h, hh⟩ s) = p at hp0 hp1 hVB ⊢
    generalize ρ ⟨h, hh⟩ s = a at ha hVB ⊢
    obtain ⟨m, hm⟩ : ∃ m, m = ∑ y, p y * propagate P π ρ (h + 1) y := ⟨_, rfl⟩
    obtain ⟨m2, hm2⟩ : ∃ m2, m2 = ∑ y, p y * propagate P π ρ (h + 1) y ^ 2 := ⟨_, rfl⟩
    rw [← hm] at hVB
    rw [← hm, ← hm2]
    have hvar : 0 ≤ m2 - m ^ 2 := by
      have e : ∑ y, p y * (propagate P π ρ (h + 1) y - m) ^ 2 = m2 - m ^ 2 := by
        have : ∀ y, p y * (propagate P π ρ (h + 1) y - m) ^ 2 =
            p y * propagate P π ρ (h + 1) y ^ 2 - 2 * m * (p y * propagate P π ρ (h + 1) y) +
              m ^ 2 * p y := fun y => by ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hp1, ← hm, ← hm2]
        ring
      rw [← e]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (hp0 y) (sq_nonneg _)
    have hσ : Real.sqrt (m2 - m ^ 2) ≤ (m2 - m ^ 2) / (2 * t) + t / 2 := by
      have h2 := Real.sq_sqrt hvar
      have h3 := sq_nonneg (Real.sqrt (m2 - m ^ 2) - t)
      rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
      nlinarith
    have hI : ∑ y, p y * propagate P π (sigR P π ρ) (h + 1) y ≤
        (2 * B * m - m2) / (2 * t) + t * n / 2 := by
      calc _ ≤ ∑ y, p y * ((2 * B * propagate P π ρ (h + 1) y -
              propagate P π ρ (h + 1) y ^ 2) / (2 * t) + t * n / 2) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ihy y) (hp0 y)
        _ = _ := by
            have : ∀ y, p y * ((2 * B * propagate P π ρ (h + 1) y -
                propagate P π ρ (h + 1) y ^ 2) / (2 * t) + t * n / 2) =
                (2 * B * (p y * propagate P π ρ (h + 1) y) -
                  p y * propagate P π ρ (h + 1) y ^ 2) / (2 * t) + p y * (t * n / 2) :=
              fun y => by ring
            simp_rw [this]
            rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul, ← hm, ← hm2]
    have hnum : m2 - m ^ 2 + (2 * B * m - m2) ≤ 2 * B * (a + m) - (a + m) ^ 2 := by
      nlinarith [mul_nonneg ha (by linarith : 0 ≤ B - a - m),
        mul_nonneg ha (by linarith : 0 ≤ B - m)]
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 2 * t)
    rw [add_div] at hdiv
    push_cast
    linarith

theorem lvl (P : Fin H → S → A → S → ℝ) (r : Fin H → S → A → ℝ) (hM : IsFHMDP P r)
    (π : Fin H → S → A) (hH : 0 < H) :
    ∀ l : ℕ, (∀ h s, 0 ≤ auxReward P r π l h s) ∧
      ∀ k s, propagate P π (auxReward P r π l) k s ≤ Real.sqrt H ^ l * H := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hr0 : 0 < Real.sqrt H := Real.sqrt_pos.mpr hHr
  have hr2 : Real.sqrt H ^ 2 = H := Real.sq_sqrt hHr.le
  intro l
  induction l with
  | zero =>
    refine ⟨fun h s => (hM.2 h s (π h s)).1, fun k s => ?_⟩
    rw [pow_zero, one_mul]
    exact prop_le P hM.1 π _ (fun h s => (hM.2 h s (π h s)).2) k s
  | succ l ih =>
    refine ⟨fun h s => Real.sqrt_nonneg _, fun k s => ?_⟩
    obtain ⟨B, hBd⟩ : ∃ B, B = Real.sqrt H ^ l * H := ⟨_, rfl⟩
    have hB0 : 0 < B := by rw [hBd]; positivity
    rw [← hBd] at ih
    have e : auxReward P r π (l + 1) = sigR P π (auxReward P r π l) := rfl
    rw [e]
    by_cases hk : k ≤ H
    · have h1 := stepW P hM.1 π _ ih.1 B ih.2 (B / Real.sqrt H) (by positivity) (H - k) k
        (by omega) s
      have h2 : 2 * B * propagate P π (auxReward P r π l) k s -
          propagate P π (auxReward P r π l) k s ^ 2 ≤ B ^ 2 := by
        nlinarith [sq_nonneg (B - propagate P π (auxReward P r π l) k s)]
      have h3 := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * (B / Real.sqrt H))
      have h4 : ((H - k : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le H k
      have h5 : B / Real.sqrt H * ((H - k : ℕ) : ℝ) / 2 ≤ B / Real.sqrt H * H / 2 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
      have h6 : B ^ 2 / (2 * (B / Real.sqrt H)) + B / Real.sqrt H * H / 2 =
          Real.sqrt H ^ (l + 1) * H := by
        have e1 : Real.sqrt H ^ (l + 1) * H = B * Real.sqrt H := by rw [hBd]; ring
        have e2 : B / Real.sqrt H * H / 2 = B * Real.sqrt H / 2 := by
          nth_rewrite 2 [← hr2]
          field_simp
        rw [e1, e2]
        field_simp
        ring
      linarith
    · rw [prop_ge P π _ k (by omega) s]; positivity

end BreakingSampleFHAux

namespace BreakingSampleFHAux

open BreakingSample.FiniteHorizon FoundationsML.ReinforcementLearning

variable {S A : Type} [Fintype S] {H : ℕ}

theorem prop_le_c (P : Fin H → S → A → S → ℝ) (hP : ∀ h, IsTransitionKernel (P h))
    (π : Fin H → S → A) (ρ : Fin H → S → ℝ) (c : ℝ) (hc : 0 ≤ c) (hρ : ∀ h s, ρ h s ≤ c)
    (h : ℕ) (s : S) : propagate P π ρ h s ≤ c * H := by
  have key : ∀ n : ℕ, ∀ h, h + n = H → ∀ s, propagate P π ρ h s ≤ c * n := by
    intro n
    induction n with
    | zero => intro h hn s; rw [prop_ge P π ρ h (by omega) s]; simp
    | succ n ih =>
      intro h hn s
      rw [prop_lt P π ρ h (by omega) s]
      have hh : h < H := by omega
      have h2 : ∑ y, P ⟨h, hh⟩ s (π ⟨h, hh⟩ s) y * propagate P π ρ (h + 1) y ≤ c * n := by
        calc _ ≤ ∑ y, P ⟨h, hh⟩ s (π ⟨h, hh⟩ s) y * (c * n) := Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (ih (h + 1) (by omega) y) ((hP _ _ _).1 y)
          _ = c * n := by rw [← Finset.sum_mul, (hP _ _ _).2, one_mul]
      have := hρ ⟨h, hh⟩ s
      push_cast
      linarith
  by_cases hh : h ≤ H
  · refine le_trans (key (H - h) h (by omega) s) ?_
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le H h) hc
  · rw [prop_ge P π ρ h (by omega) s]; positivity

theorem sig_le_fh (P : Fin H → S → A → S → ℝ) (hP : ∀ h, IsTransitionKernel (P h))
    (π : Fin H → S → A) (ρ : Fin H → S → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hV0 : ∀ k s, 0 ≤ propagate P π ρ k s) (hVB : ∀ k s, propagate P π ρ k s ≤ B)
    (k : Fin H) (s : S) : sigR P π ρ k s ≤ B := by
  unfold sigR varStep
  rw [Real.sqrt_le_iff]
  refine ⟨hB0, ?_⟩
  have h2 : ∑ s', P k s (π k s) s' * propagate P π ρ (k.val + 1) s' ^ 2 ≤ B ^ 2 := by
    calc _ ≤ ∑ s', P k s (π k s) s' * B ^ 2 := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hV0 _ y) (hVB _ y) 2) ((hP k s _).1 y)
      _ = B ^ 2 := by rw [← Finset.sum_mul, (hP k s _).2, one_mul]
  nlinarith [sq_nonneg (∑ s', P k s (π k s) s' * propagate P π ρ (k.val + 1) s')]

/-- The error reward `(P̂_k − P_k) V_{k+1}`. -/
noncomputable def errR (P Phat : Fin H → S → A → S → ℝ) (π : Fin H → S → A)
    (ρ : Fin H → S → ℝ) : Fin H → S → ℝ :=
  fun k s => ∑ s', (Phat k s (π k s) s' - P k s (π k s) s') * propagate P π ρ (k.val + 1) s'

theorem diffprop (P Phat : Fin H → S → A → S → ℝ) (π : Fin H → S → A) (ρ : Fin H → S → ℝ) :
    ∀ n : ℕ, ∀ h, h + n = H → ∀ s,
      propagate Phat π ρ h s - propagate P π ρ h s =
        propagate Phat π (errR P Phat π ρ) h s := by
  intro n
  induction n with
  | zero =>
    intro h hn s
    rw [prop_ge Phat π ρ h (by omega) s, prop_ge P π ρ h (by omega) s,
      prop_ge Phat π _ h (by omega) s]
    simp
  | succ n ih =>
    intro h hn s
    have hh : h < H := by omega
    rw [prop_lt Phat π ρ h hh s, prop_lt P π ρ h hh s, prop_lt Phat π (errR P Phat π ρ) h hh s]
    have e : errR P Phat π ρ ⟨h, hh⟩ s = ∑ s', (Phat ⟨h, hh⟩ s (π ⟨h, hh⟩ s) s' -
        P ⟨h, hh⟩ s (π ⟨h, hh⟩ s) s') * propagate P π ρ (h + 1) s' := rfl
    rw [e]
    have : ∀ y, Phat ⟨h, hh⟩ s (π ⟨h, hh⟩ s) y * propagate Phat π (errR P Phat π ρ) (h + 1) y =
        Phat ⟨h, hh⟩ s (π ⟨h, hh⟩ s) y * propagate Phat π ρ (h + 1) y -
          Phat ⟨h, hh⟩ s (π ⟨h, hh⟩ s) y * propagate P π ρ (h + 1) y := fun y => by
      rw [← ih (h + 1) (by omega) y]; ring
    simp_rw [this, sub_mul]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring

theorem prop_abs (Phat : Fin H → S → A → S → ℝ) (hPh : ∀ h, IsTransitionKernel (Phat h))
    (π : Fin H → S → A) (e σ : Fin H → S → ℝ) (θ c : ℝ)
    (hb : ∀ k s, |e k s| ≤ θ * σ k s + c) :
    ∀ n : ℕ, ∀ h, h + n = H → ∀ s,
      |propagate Phat π e h s| ≤ θ * propagate Phat π σ h s + c * n := by
  intro n
  induction n with
  | zero =>
    intro h hn s
    rw [prop_ge Phat π e h (by omega) s, prop_ge Phat π σ h (by omega) s]
    simp
  | succ n ih =>
    intro h hn s
    have hh : h < H := by omega
    have hp0 := (hPh ⟨h, hh⟩ s (π ⟨h, hh⟩ s)).1
    have hp1 := (hPh ⟨h, hh⟩ s (π ⟨h, hh⟩ s)).2
    have h1 := hb ⟨h, hh⟩ s
    have ihy := fun y => ih (h + 1) (by omega) y
    rw [prop_lt Phat π e h hh s, prop_lt Phat π σ h hh s]
    generalize Phat ⟨h, hh⟩ s (π ⟨h, hh⟩ s) = p at hp0 hp1 ⊢
    have h2 : |∑ y, p y * propagate Phat π e (h + 1) y| ≤
        θ * ∑ y, p y * propagate Phat π σ (h + 1) y + c * n := by
      calc _ ≤ ∑ y, |p y * propagate Phat π e (h + 1) y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y, p y * (θ * propagate Phat π σ (h + 1) y + c * n) :=
            Finset.sum_le_sum fun y _ => by
              rw [abs_mul, abs_of_nonneg (hp0 y)]
              exact mul_le_mul_of_nonneg_left (ihy y) (hp0 y)
        _ = _ := by
            have : ∀ y, p y * (θ * propagate Phat π σ (h + 1) y + c * n) =
                θ * (p y * propagate Phat π σ (h + 1) y) + p y * (c * n) := fun y => by ring
            simp_rw [this]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul]
    have h3 := abs_add_le (e ⟨h, hh⟩ s) (∑ y, p y * propagate Phat π e (h + 1) y)
    push_cast
    linarith

theorem core9 {N : ℕ}
    (P Phat : Fin H → S → A → S → ℝ) (r : Fin H → S → A → ℝ) (hM : IsFHMDP P r)
    (hPhat : ∀ h, IsTransitionKernel (Phat h)) (π : Fin H → S → A) (β₁ : ℝ) (hβ₁ : 0 < β₁)
    (h63 : ∀ l : ℕ, (l : ℝ) ≤ Real.logb 2 H → ∀ h : Fin H, h.val + 1 < H → ∀ s : S,
      |∑ s', (Phat h s (π h s) s' - P h s (π h s) s') *
          propagate P π (auxReward P r π l) (h.val + 1) s'| ≤
        Real.sqrt (β₁ / N) *
            Real.sqrt (varStep P π h (propagate P π (auxReward P r π l) (h.val + 1)) s) +
          β₁ * ‖propagate P π (auxReward P r π l) (h.val + 1)‖ / N)
    (hN : 12 * (H : ℝ) * β₁ < N) (hH : 0 < H) :
    ∀ h, h ≤ H → ∀ s, |value Phat r π h s - value P r π h s| ≤
      H * (5 * Real.sqrt (β₁ * H / N)) := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hNp : (0 : ℝ) < N := lt_trans (by positivity) hN
  obtain ⟨rr, hrr⟩ : ∃ rr, rr = Real.sqrt H := ⟨_, rfl⟩
  have hr0 : 0 < rr := hrr ▸ Real.sqrt_pos.mpr hHr
  have hr2 : rr * rr = H := by rw [hrr]; exact Real.mul_self_sqrt hHr.le
  have hrH : rr ≤ H := by nlinarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.sqrt (β₁ / N) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := hθ ▸ Real.sqrt_nonneg _
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (β₁ * H / N) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ Real.sqrt_nonneg _
  have hθr : θ * rr = q := by
    rw [hθ, hrr, hq, ← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  have hx : q ^ 2 = β₁ * H / N := by rw [hq]; exact Real.sq_sqrt (by positivity)
  have hx12 : q ^ 2 < 1 / 12 := by
    rw [hx, div_lt_iff₀ hNp]
    linarith
  have hq3 : q ≤ 1 / 3 := by
    by_contra hcon
    push_neg at hcon
    nlinarith
  have hqq : q ^ 2 ≤ q := by nlinarith
  have h3q : 3 * q ^ 2 ≤ q := by nlinarith
  rw [← hq]
  -- levels
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ⌊Real.logb 2 H⌋₊ := ⟨_, rfl⟩
  have hlog0 : 0 ≤ Real.logb 2 H := Real.logb_nonneg one_lt_two hH1
  have hlL : ∀ l : ℕ, l ≤ L → (l : ℝ) ≤ Real.logb 2 H := fun l hl =>
    le_trans (by exact_mod_cast hl) (hL ▸ Nat.floor_le hlog0)
  have hH2 : (H : ℝ) < 2 ^ (L + 1) := by
    calc (H : ℝ) = (2 : ℝ) ^ Real.logb 2 H := (Real.rpow_logb two_pos (by norm_num) hHr).symm
      _ < (2 : ℝ) ^ ((L + 1 : ℕ) : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by
          push_cast; rw [hL]; exact Nat.lt_floor_add_one _)
      _ = 2 ^ (L + 1) := Real.rpow_natCast _ _
  have hqLr : q ^ L * rr ≤ 2 := by
    have hpow : q ^ L ≤ (1 / 2) ^ L := pow_le_pow_left₀ hq0 (by linarith) L
    refine le_trans (mul_le_mul_of_nonneg_right hpow hr0.le) ?_
    rw [one_div_pow, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    rw [pow_succ] at hH2
    linarith
  have hqL1 : q ^ L ≤ 1 := pow_le_one₀ hq0 (by linarith)
  have hlvl := lvl P r hM π hH
  rw [← hrr] at hlvl
  have hV0 : ∀ l k s, 0 ≤ propagate P π (auxReward P r π l) k s := fun l k s =>
    prop_nonneg P hM.1 π _ (hlvl l).1 k s
  have hR0 : ∀ l : ℕ, 0 ≤ rr ^ l * H := fun l => by positivity
  -- one level
  have stepA : ∀ l : ℕ, l ≤ L → ∀ h, h ≤ H → ∀ s,
      |propagate Phat π (auxReward P r π l) h s - propagate P π (auxReward P r π l) h s| ≤
        θ * propagate Phat π (auxReward P r π (l + 1)) h s + q ^ 2 * (rr ^ l * H) := by
    intro l hl h hh s
    rw [diffprop P Phat π _ (H - h) h (by omega) s]
    have hb : ∀ k s, |errR P Phat π (auxReward P r π l) k s| ≤
        θ * auxReward P r π (l + 1) k s + β₁ * (rr ^ l * H) / N := by
      intro k s
      by_cases hk : k.val + 1 < H
      · have h' : |errR P Phat π (auxReward P r π l) k s| ≤
            Real.sqrt (β₁ / N) * auxReward P r π (l + 1) k s +
              β₁ * ‖propagate P π (auxReward P r π l) (k.val + 1)‖ / N := h63 l (hlL l hl) k hk s
        have hn : ‖propagate P π (auxReward P r π l) (k.val + 1)‖ ≤ rr ^ l * H :=
          (pi_norm_le_iff_of_nonneg (hR0 l)).mpr fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hV0 l _ y)]
            exact (hlvl l).2 _ y
        have : β₁ * ‖propagate P π (auxReward P r π l) (k.val + 1)‖ / N ≤
            β₁ * (rr ^ l * H) / N :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn hβ₁.le) hNp.le
        rw [← hθ] at h'
        linarith
      · have e0 : errR P Phat π (auxReward P r π l) k s = 0 := by
          unfold errR
          apply Finset.sum_eq_zero
          intro y _
          rw [prop_ge P π _ (k.val + 1) (by omega) y, mul_zero]
        rw [e0, abs_zero]
        exact add_nonneg (mul_nonneg hθ0 ((hlvl (l + 1)).1 k s)) (by positivity)
    have h1 := prop_abs Phat hPhat π _ _ θ _ hb (H - h) h (by omega) s
    have h4 : ((H - h : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le H h
    have h5 : β₁ * (rr ^ l * H) / N * ((H - h : ℕ) : ℝ) ≤ β₁ * (rr ^ l * H) / N * H :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : β₁ * (rr ^ l * H) / N * H = q ^ 2 * (rr ^ l * H) := by rw [hx]; ring
    linarith
  -- recursion
  have IH : ∀ j l : ℕ, l + j = L → ∀ h, h ≤ H → ∀ s,
      |propagate Phat π (auxReward P r π l) h s - propagate P π (auxReward P r π l) h s| ≤
        rr ^ l * H * (2 * q + q ^ j * (rr * q + q)) := by
    intro j
    induction j with
    | zero =>
      intro l hl h hh s
      have h1 := stepA l (by omega) h hh s
      have h2 : propagate Phat π (auxReward P r π (l + 1)) h s ≤ rr ^ l * H * H :=
        prop_le_c Phat hPhat π _ _ (hR0 l) (fun k s =>
          sig_le_fh P hM.1 π _ _ (hR0 l) (hV0 l) (hlvl l).2 k s) h s
      have h3 := mul_le_mul_of_nonneg_left h2 hθ0
      have h4 : θ * (rr ^ l * H * H) = rr ^ l * H * (q * rr) := by rw [← hθr, ← hr2]; ring
      have h5 := mul_le_mul_of_nonneg_right hqq (hR0 l)
      have h6 := mul_nonneg (hR0 l) hq0
      rw [pow_zero, one_mul]
      linarith
    | succ j ih =>
      intro l hl h hh s
      have h1 := stepA l (by omega) h hh s
      have h2 := ih (l + 1) (by omega) h hh s
      have h2' := (abs_le.mp h2).2
      have h7 := (hlvl (l + 1)).2 h s
      have h8 : propagate Phat π (auxReward P r π (l + 1)) h s ≤
          rr ^ l * H * rr * (1 + 2 * q + q ^ j * (rr * q + q)) := by
        rw [pow_succ] at h7 h2'
        linarith
      have h3 := mul_le_mul_of_nonneg_left h8 hθ0
      have h4 : θ * (rr ^ l * H * rr * (1 + 2 * q + q ^ j * (rr * q + q))) =
          rr ^ l * H * q * (1 + 2 * q + q ^ j * (rr * q + q)) := by rw [← hθr]; ring
      have h5 := mul_le_mul_of_nonneg_left h3q (hR0 l)
      rw [pow_succ]
      linarith
  intro h hh s
  have h1 := IH L 0 (by omega) h hh s
  rw [pow_zero, one_mul] at h1
  refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hHr.le)
  have e1 := mul_le_mul_of_nonneg_right hqLr hq0
  have e2 := mul_le_mul_of_nonneg_right hqL1 hq0
  linarith

end BreakingSampleFHAux

open BreakingSample.FiniteHorizon

open FoundationsML.ReinforcementLearning in
theorem solution {S A : Type} [Fintype S] {H N : ℕ}
    (P Phat : Fin H → S → A → S → ℝ) (r : Fin H → S → A → ℝ) (hM : IsFHMDP P r)
    (hPhat : ∀ h, IsTransitionKernel (Phat h)) (π : Fin H → S → A) (β₁ : ℝ) (hβ₁ : 0 < β₁)
    (h63 : ∀ l : ℕ, (l : ℝ) ≤ Real.logb 2 H → ∀ h : Fin H, h.val + 1 < H → ∀ s : S,
      |∑ s', (Phat h s (π h s) s' - P h s (π h s) s') *
          propagate P π (auxReward P r π l) (h.val + 1) s'| ≤
        Real.sqrt (β₁ / N) *
            Real.sqrt (varStep P π h (propagate P π (auxReward P r π l) (h.val + 1)) s) +
          β₁ * ‖propagate P π (auxReward P r π l) (h.val + 1)‖ / N)
    (hN : 12 * (H : ℝ) * β₁ < N) :
    ∀ h : Fin H,
      ‖value Phat r π h.val - value P r π h.val‖ ≤ 6 * H * Real.sqrt (3 * β₁ * H / N) := by
  intro h
  have hH : 0 < H := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact h.elim0)
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hNp : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hc := BreakingSampleFHAux.core9 P Phat r hM hPhat π β₁ hβ₁ h63 hN hH h.val h.isLt.le
  have hs : Real.sqrt (β₁ * H / N) ≤ Real.sqrt (3 * β₁ * H / N) := by
    apply Real.sqrt_le_sqrt
    have : 3 * β₁ * H / N = 3 * (β₁ * H / N) := by ring
    rw [this]
    have : 0 ≤ β₁ * H / N := by positivity
    linarith
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro s
  rw [Real.norm_eq_abs, Pi.sub_apply]
  refine le_trans (hc s) ?_
  have h0 : 0 ≤ Real.sqrt (β₁ * H / N) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hs hHr.le, mul_nonneg hHr.le h0]
