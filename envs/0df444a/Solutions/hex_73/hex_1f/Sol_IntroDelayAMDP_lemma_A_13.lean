-- Prove2me | solution 1 for IntroDelayAMDP.lemma_A_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:38:49.885671+00:00
-- url     : https://prove2.me/submissions/96b913aa-fb67-4384-becb-9185a3ed5fef

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_88.hex_df.Def_IntroDelayAMDP_IsPolicy
import Definitions.hex_5e.hex_23.Def_IntroDelayAMDP_confSet
import Definitions.hex_2b.hex_70.Def_IntroDelayAMDP_pairConstr
import Definitions.hex_33.hex_b5.Def_IntroDelayAMDP_qLow
import Definitions.hex_f0.hex_85.Def_IntroDelayAMDP_occ
set_option linter.unusedSectionVars false

namespace A13Aux

theorem arith_dev (p q e y : ℝ) (hp : 0 ≤ p) (he : 0 ≤ e) (hy : 0 ≤ y)
    (h1 : |p - e| ≤ 2 * Real.sqrt (e * y) + 5 * y) (h2 : |q - e| ≤ 2 * Real.sqrt (e * y) + 5 * y) :
    |q - p| ≤ 6 * Real.sqrt (p * y) + 25 * y := by
  set u := Real.sqrt (e * y) with hu
  set x := Real.sqrt (p * y) with hx
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = e * y := Real.sq_sqrt (mul_nonneg he hy)
  have hx2 : x ^ 2 = p * y := Real.sq_sqrt (mul_nonneg hp hy)
  have hep : e - p ≤ 2 * u + 5 * y := by
    have := neg_abs_le (p - e); linarith
  have h2u : 2 * u ≤ e / 2 + 2 * y := by
    by_contra hc; push Not at hc
    have := mul_self_lt_mul_self (by positivity) hc
    nlinarith [sq_nonneg (e / 2 - 2 * y)]
  have hel : e ≤ 2 * p + 14 * y := by linarith
  have hub : u ≤ 3 / 2 * x + 15 / 4 * y := by
    by_contra hc; push Not at hc
    have := mul_self_lt_mul_self (by positivity) hc
    nlinarith
  have := abs_sub_le q e p
  have h3 : |e - p| ≤ 2 * u + 5 * y := by rw [abs_sub_comm]; exact h1
  linarith

theorem arith_W (p q y H : ℝ) (hp : 0 ≤ p) (hy : 0 ≤ y) (hH : 1 ≤ H) (hW : 144 * H ^ 2 * y ≤ p)
    (hd : |q - p| ≤ 6 * Real.sqrt (p * y) + 25 * y) : H * |q - p| ≤ p := by
  set x := Real.sqrt (p * y)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = p * y := Real.sq_sqrt (mul_nonneg hp hy)
  have h12 : 12 * H * x ≤ p := by
    by_contra hc; push Not at hc
    have := mul_self_lt_mul_self (by positivity) hc
    nlinarith
  have hHy : 144 * (H * y) ≤ p := by nlinarith
  have : H * |q - p| ≤ H * (6 * x + 25 * y) := mul_le_mul_of_nonneg_left hd (by linarith)
  nlinarith

theorem arith_notW (p q y H : ℝ) (hp : 0 ≤ p) (hy : 0 ≤ y) (hH : 1 ≤ H) (hW : p ≤ 144 * H ^ 2 * y)
    (hd : |q - p| ≤ 6 * Real.sqrt (p * y) + 25 * y) : q ≤ 241 * H ^ 2 * y := by
  set x := Real.sqrt (p * y)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = p * y := Real.sq_sqrt (mul_nonneg hp hy)
  have h12 : x ≤ 12 * H * y := by
    by_contra hc; push Not at hc
    have := mul_self_lt_mul_self (by positivity) hc
    nlinarith
  have := le_abs_self (q - p)
  have hHy : H * y ≤ H ^ 2 * y := by nlinarith
  have hy2 : y ≤ H ^ 2 * y := by nlinarith
  nlinarith

theorem exp_bound_r (H : ℕ) (hH : 1 ≤ H) (n : ℕ) (hn : n ≤ H - 1) :
    (1 + 2 / ((H : ℝ) - 1)) ^ n ≤ Real.exp 2 := by
  rcases Nat.eq_or_lt_of_le hH with h | h
  · subst h; have : n = 0 := by omega
    subst this; simp
  · have hm : (1 : ℝ) ≤ (H : ℝ) - 1 := by
      have : (2 : ℝ) ≤ H := by exact_mod_cast h
      linarith
    have h1 : (1 : ℝ) ≤ 1 + 2 / ((H : ℝ) - 1) := by
      have : 0 ≤ 2 / ((H : ℝ) - 1) := by positivity
      linarith
    calc (1 + 2 / ((H : ℝ) - 1)) ^ n ≤ (1 + 2 / ((H : ℝ) - 1)) ^ (H - 1) :=
          pow_le_pow_right₀ h1 hn
      _ ≤ Real.exp (2 / ((H : ℝ) - 1)) ^ (H - 1) := by
          apply pow_le_pow_left₀ (by positivity)
          have := Real.add_one_le_exp (2 / ((H : ℝ) - 1)); linarith
      _ = Real.exp 2 := by
          rw [← Real.exp_nat_mul]; congr 1
          have : ((H - 1 : ℕ) : ℝ) = (H : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp
          rw [this]; field_simp

theorem exp_bound_1 (H : ℕ) (hH : 1 ≤ H) (n : ℕ) (hn : n ≤ H) :
    (1 + 1 / (H : ℝ)) ^ n ≤ Real.exp 1 := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  calc (1 + 1 / (H : ℝ)) ^ n ≤ Real.exp (1 / (H : ℝ)) ^ n := by
        apply pow_le_pow_left₀ (by positivity)
        have := Real.add_one_le_exp (1 / (H : ℝ)); linarith
    _ = Real.exp (n * (1 / (H : ℝ))) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.2
        have : (n : ℝ) ≤ H := by exact_mod_cast hn
        rw [mul_one_div, div_le_one hH']; exact this

end A13Aux

namespace A13Aux
open Classical
open IntroDelayAMDP

section
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}

noncomputable def occW (L : LayeredSpace St H) (W : St → A → St → Prop) (Q : St → A → St → ℝ)
    (π : St → A → ℝ) : ℕ → St → ℝ
  | 0 => fun s => if s = L.s0 then 1 else 0
  | n + 1 => fun s' => ∑ s, ∑ a, occW L W Q π n s * π s a * (if W s a s' then Q s a s' else 0)

theorem occIter_layer (L : LayeredSpace St H) (Q : St → A → St → ℝ) (hQ : IsTransition L Q)
    (π : St → A → ℝ) : ∀ n s, occIter Q π L.s0 n s ≠ 0 → L.layer s = n := by
  intro n; induction n with
  | zero => intro s hs; simp only [occIter] at hs; split_ifs at hs with h
            · subst h; exact L.layer_s0
            · exact absurd rfl hs
  | succ n ih =>
    intro s' hs; simp only [occIter] at hs
    obtain ⟨s, _, hs1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs1
    have h1 : occIter Q π L.s0 n s ≠ 0 := fun h => ha (by rw [h]; ring)
    have h2 : Q s a s' ≠ 0 := fun h => ha (by rw [h]; ring)
    have := hQ.2.1 s a s' h2; rw [ih s h1] at this; exact this

theorem occW_layer (L : LayeredSpace St H) (W : St → A → St → Prop) (Q : St → A → St → ℝ)
    (hQ : IsTransition L Q) (π : St → A → ℝ) : ∀ n s, occW L W Q π n s ≠ 0 → L.layer s = n := by
  intro n; induction n with
  | zero => intro s hs; simp only [occW] at hs; split_ifs at hs with h
            · subst h; exact L.layer_s0
            · exact absurd rfl hs
  | succ n ih =>
    intro s' hs; simp only [occW] at hs
    obtain ⟨s, _, hs1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs1
    have h1 : occW L W Q π n s ≠ 0 := fun h => ha (by rw [h]; ring)
    have h2 : Q s a s' ≠ 0 := fun h => ha (by rw [h]; split_ifs <;> ring)
    have := hQ.2.1 s a s' h2; rw [ih s h1] at this; exact this

theorem occIter_nonneg' (Q : St → A → St → ℝ) (hQ : ∀ s a s', 0 ≤ Q s a s') (π : St → A → ℝ)
    (hπ : ∀ s a, 0 ≤ π s a) (s0 : St) : ∀ n s, 0 ≤ occIter Q π s0 n s := by
  intro n; induction n with
  | zero => intro s; simp only [occIter]; split_ifs <;> norm_num
  | succ n ih =>
    intro s'; simp only [occIter]
    exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (ih s) (hπ s a)) (hQ s a s')

theorem occW_nonneg (L : LayeredSpace St H) (W : St → A → St → Prop) (Q : St → A → St → ℝ)
    (hQ : ∀ s a s', 0 ≤ Q s a s') (π : St → A → ℝ) (hπ : ∀ s a, 0 ≤ π s a) :
    ∀ n s, 0 ≤ occW L W Q π n s := by
  intro n; induction n with
  | zero => intro s; simp only [occW]; split_ifs <;> norm_num
  | succ n ih =>
    intro s'; simp only [occW]
    exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (ih s) (hπ s a)) (by split_ifs <;> simp [hQ])

theorem occW_le (L : LayeredSpace St H) (W : St → A → St → Prop) (Q : St → A → St → ℝ)
    (hQ : ∀ s a s', 0 ≤ Q s a s') (π : St → A → ℝ) (hπ : ∀ s a, 0 ≤ π s a) :
    ∀ n s, occW L W Q π n s ≤ occIter Q π L.s0 n s := by
  intro n; induction n with
  | zero => intro s; simp [occW, occIter]
  | succ n ih =>
    intro s'; simp only [occW, occIter]
    apply Finset.sum_le_sum; intro s _; apply Finset.sum_le_sum; intro a _
    apply mul_le_mul (mul_le_mul_of_nonneg_right (ih s) (hπ s a)) (by split_ifs <;> simp [hQ])
      (by split_ifs <;> simp [hQ])
      (mul_nonneg (occIter_nonneg' Q hQ π hπ _ n s) (hπ s a))

theorem occW_ratio (L : LayeredSpace St H) (W : St → A → St → Prop) (Q1 Q2 : St → A → St → ℝ)
    (hQ1 : ∀ s a s', 0 ≤ Q1 s a s') (hQ2 : ∀ s a s', 0 ≤ Q2 s a s') (π : St → A → ℝ)
    (hπ : ∀ s a, 0 ≤ π s a) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ s a s', W s a s' → Q1 s a s' ≠ 0 → Q1 s a s' ≤ r * Q2 s a s') :
    ∀ n s, occW L W Q1 π n s ≤ r ^ n * occW L W Q2 π n s := by
  intro n; induction n with
  | zero => intro s; simp [occW]
  | succ n ih =>
    intro s'; simp only [occW]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro s _; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro a _
    have hq : (if W s a s' then Q1 s a s' else 0) ≤ r * (if W s a s' then Q2 s a s' else 0) := by
      split_ifs with hw
      · by_cases h0 : Q1 s a s' = 0
        · rw [h0]; exact mul_nonneg hr (hQ2 s a s')
        · exact h s a s' hw h0
      · simp
    calc occW L W Q1 π n s * π s a * (if W s a s' then Q1 s a s' else 0)
        ≤ (r ^ n * occW L W Q2 π n s) * π s a * (r * (if W s a s' then Q2 s a s' else 0)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right (ih s) (hπ s a)) hq
            (by split_ifs <;> simp [hQ1])
            (mul_nonneg (mul_nonneg (pow_nonneg hr n) (occW_nonneg L W Q2 hQ2 π hπ n s)) (hπ s a))
      _ = r ^ (n + 1) * (occW L W Q2 π n s * π s a * (if W s a s' then Q2 s a s' else 0)) := by
          ring

theorem row_le_one (L : LayeredSpace St H) (Q : St → A → St → ℝ) (hQ : IsTransition L Q) (s : St)
    (a : A) : ∑ s', Q s a s' ≤ 1 := by
  by_cases h : L.layer s + 1 < H
  · rw [hQ.2.2 s a h]
  · have : ∀ s', Q s a s' = 0 := by
      intro s'; by_contra h0
      have := hQ.2.1 s a s' h0; have := L.layer_lt s'; omega
    simp [this]

theorem triple_comm (F : St → A → St → ℝ) :
    ∑ s', ∑ s, ∑ a, F s a s' = ∑ s, ∑ a, ∑ s', F s a s' := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun s _ => Finset.sum_comm)

/-- one-layer growth of the bad mass -/
theorem bad_step (L : LayeredSpace St H) (W : St → A → St → Prop) (Q : St → A → St → ℝ)
    (hQ : IsTransition L Q) (π : St → A → ℝ) (hπ : IsPolicy π) (n : ℕ) :
    ∑ s, (occIter Q π L.s0 (n + 1) s - occW L W Q π (n + 1) s) ≤
      ∑ s, (occIter Q π L.s0 n s - occW L W Q π n s) +
        ∑ s, ∑ a, ∑ s', occW L W Q π n s * π s a * (if W s a s' then 0 else Q s a s') := by
  have hπ0 : ∀ s a, 0 ≤ π s a := fun s a => (hπ s).1 a
  have e1 : ∀ s', occIter Q π L.s0 (n + 1) s' - occW L W Q π (n + 1) s' =
      ∑ s, ∑ a, ((occIter Q π L.s0 n s - occW L W Q π n s) * π s a * Q s a s' +
        occW L W Q π n s * π s a * (if W s a s' then 0 else Q s a s')) := by
    intro s'; simp only [occIter, occW]; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro s _; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _; split_ifs <;> ring
  simp_rw [e1]
  rw [triple_comm]
  simp only [Finset.sum_add_distrib]
  gcongr ?_ + ?_
  · apply Finset.sum_le_sum; intro s _
    have hD : 0 ≤ occIter Q π L.s0 n s - occW L W Q π n s :=
      sub_nonneg.2 (occW_le L W Q hQ.1 π hπ0 n s)
    calc ∑ a, ∑ s', (occIter Q π L.s0 n s - occW L W Q π n s) * π s a * Q s a s'
        = ∑ a, (occIter Q π L.s0 n s - occW L W Q π n s) * π s a * ∑ s', Q s a s' := by
          apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
      _ ≤ ∑ a, (occIter Q π L.s0 n s - occW L W Q π n s) * π s a * 1 := by
          apply Finset.sum_le_sum; intro a _
          exact mul_le_mul_of_nonneg_left (row_le_one L Q hQ s a) (mul_nonneg hD (hπ0 s a))
      _ = occIter Q π L.s0 n s - occW L W Q π n s := by
          simp only [mul_one]; rw [← Finset.mul_sum, (hπ s).2, mul_one]
  · exact le_refl _

end
end A13Aux

open IntroDelayAMDP

open A13Aux in
theorem solution :
    ∃ c > (0 : ℝ), ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] (H : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ (obs : St → A → List St) (N : St → A → ℕ),
        (∀ s a, L.layer s + 1 < H → N s a = (obs s a).length) →
      ∀ π : St → A → ℝ, IsPolicy π → ∀ β : ℝ, 1 ≤ β →
      (∀ s a, pairConstr L β (obs s a) (L.layer s) (P s a)) →
      ∀ P' ∈ confSet L β obs,
        ∑ s, ∑ a, max 0 (occ L P' π s a - Real.exp 2 * qLow L (confSet L β obs) π s a) ≤
          c * (Fintype.card St : ℝ) * (H : ℝ) ^ 3 * β *
            ∑ s, ∑ a, occ L P π s a / max 1 (N s a : ℝ) := by
  refine ⟨241 * Real.exp 1, by positivity, ?_⟩
  intro St A _ _ _ H L P hP obs N hN π hπ β hβ hPc P' hP'
  classical
  have hH : 1 ≤ H := by have := L.layer_lt L.s0; omega
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set cs := confSet L β obs with hcs
  have hπ0 : ∀ s a, 0 ≤ π s a := fun s a => (hπ s).1 a
  have hT : ∀ Q ∈ cs, IsTransition L Q := fun Q hQ => hQ.1
  have hle1 : ∀ Q : St → A → St → ℝ, IsTransition L Q → ∀ s a s', Q s a s' ≤ 1 := by
    intro Q hQ s a s'
    exact le_trans (Finset.single_le_sum (f := fun j => Q s a j) (fun j _ => hQ.1 s a j)
      (Finset.mem_univ s')) (row_le_one L Q hQ s a)
  have hcon : ∀ Q ∈ cs, ∀ s a, L.layer s + 1 < H → pairConstr L β (obs s a) (L.layer s) (Q s a) := by
    intro Q hQ s a hl
    exact hQ.2 s a ⟨P s a, hP.1 s a, hP.2.1 s a, hP.2.2 s a hl, hPc s a⟩
  have hm : ∀ s a, 0 < max 1 (N s a : ℝ) := fun s a => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hy : ∀ s a, 0 ≤ β / max 1 (N s a : ℝ) := fun s a => div_nonneg (by linarith) (hm s a).le
  have hdev : ∀ Q ∈ cs, ∀ s a s', L.layer s' = L.layer s + 1 → L.layer s + 1 < H →
      |Q s a s' - P s a s'| ≤ 6 * Real.sqrt (P s a s' * (β / max 1 (N s a : ℝ))) +
        25 * (β / max 1 (N s a : ℝ)) := by
    intro Q hQ s a s' hl hlt
    rcases Nat.eq_zero_or_pos (N s a) with h0 | hpos
    · have hyb : β / max 1 (N s a : ℝ) = β := by simp [h0]
      rw [hyb]
      have hQ1 := hle1 Q (hT Q hQ) s a s'; have hP1 := hle1 P hP s a s'
      have := (hT Q hQ).1 s a s'; have := hP.1 s a s'
      have habs : |Q s a s' - P s a s'| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      have : 0 ≤ 6 * Real.sqrt (P s a s' * β) := by positivity
      linarith
    · have hNl := hN s a hlt
      have hc1 := hcon Q hQ s a hlt s' hl (N s a) hpos (le_of_eq hNl)
      have hc2 := hPc s a s' hl (N s a) hpos (le_of_eq hNl)
      have hmax : max 1 (N s a : ℝ) = (N s a : ℝ) := max_eq_right (by exact_mod_cast hpos)
      rw [hmax]
      set e := empDist (obs s a) (N s a) s' with he_def
      have he : 0 ≤ e := by rw [he_def]; unfold empDist; positivity
      have r1 : e * β / (N s a : ℝ) = e * (β / (N s a : ℝ)) := by ring
      have r2 : 5 * β / (N s a : ℝ) = 5 * (β / (N s a : ℝ)) := by ring
      rw [r1, r2] at hc1 hc2
      exact arith_dev (P s a s') (Q s a s') e _ (hP.1 s a s') he (by rw [← hmax]; exact hy s a) hc2 hc1
  set W : St → A → St → Prop := fun s a s' => 144 * (H : ℝ) ^ 2 * β ≤ P s a s' * max 1 (N s a : ℝ)
    with hW_def
  have hWup : ∀ Q ∈ cs, ∀ s a s', W s a s' → (H : ℝ) * |Q s a s' - P s a s'| ≤ P s a s' := by
    intro Q hQ s a s' hw
    have hw' : 144 * (H : ℝ) ^ 2 * β ≤ P s a s' * max 1 (N s a : ℝ) := hw
    have hPpos : 0 < P s a s' := by
      by_contra hc; push Not at hc
      have : P s a s' * max 1 (N s a : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (hm s a).le
      nlinarith
    have hl := hP.2.1 s a s' hPpos.ne'
    have hlt : L.layer s + 1 < H := hl ▸ L.layer_lt s'
    apply arith_W (P s a s') (Q s a s') _ H (hP.1 s a s') (hy s a) hHr ?_ (hdev Q hQ s a s' hl hlt)
    rw [← mul_div_assoc, div_le_iff₀ (hm s a)]; exact hw'
  have hnotW : ∀ Q ∈ cs, ∀ s a s', ¬ W s a s' →
      Q s a s' ≤ 241 * (H : ℝ) ^ 2 * (β / max 1 (N s a : ℝ)) := by
    intro Q hQ s a s' hw
    by_cases hq0 : Q s a s' = 0
    · rw [hq0]; exact mul_nonneg (by positivity) (hy s a)
    · have hl := (hT Q hQ).2.1 s a s' hq0
      have hlt : L.layer s + 1 < H := hl ▸ L.layer_lt s'
      apply arith_notW (P s a s') (Q s a s') _ H (hP.1 s a s') (hy s a) hHr ?_
        (hdev Q hQ s a s' hl hlt)
      have hw' : ¬ (144 * (H : ℝ) ^ 2 * β ≤ P s a s' * max 1 (N s a : ℝ)) := hw
      push Not at hw'
      rw [← mul_div_assoc, le_div_iff₀ (hm s a)]; exact hw'.le
  set r : ℝ := 1 + 2 / ((H : ℝ) - 1) with hr_def
  have hr1 : 1 ≤ r := by
    have : 0 ≤ 2 / ((H : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
    linarith
  have hratio : ∀ Q ∈ cs, ∀ s a s', W s a s' → P' s a s' ≠ 0 → P' s a s' ≤ r * Q s a s' := by
    intro Q hQ s a s' hw h0
    have hl := (hT P' hP').2.1 s a s' h0
    have hH2 : 2 ≤ H := by have := L.layer_lt s'; omega
    have hH2r : (2 : ℝ) ≤ H := by exact_mod_cast hH2
    have h1 := hWup P' hP' s a s' hw
    have h2 := hWup Q hQ s a s' hw
    have hP0 := hP.1 s a s'
    have a1 : (H : ℝ) * (P' s a s' - P s a s') ≤ P s a s' :=
      le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)) h1
    have a2 : (H : ℝ) * (P s a s' - Q s a s') ≤ P s a s' := by
      have : P s a s' - Q s a s' ≤ |Q s a s' - P s a s'| := by
        rw [abs_sub_comm]; exact le_abs_self _
      exact le_trans (mul_le_mul_of_nonneg_left this (by linarith)) h2
    have key : ((H : ℝ) - 1) * P' s a s' ≤ ((H : ℝ) + 1) * Q s a s' := by nlinarith
    have hpos : (0 : ℝ) < (H : ℝ) - 1 := by linarith
    have : P' s a s' - Q s a s' ≤ 2 * Q s a s' / ((H : ℝ) - 1) := by
      rw [le_div_iff₀ hpos]; linarith
    have e2 : r * Q s a s' = Q s a s' + 2 * Q s a s' / ((H : ℝ) - 1) := by rw [hr_def]; ring
    linarith
  have hup1 : ∀ s a s', W s a s' → P' s a s' ≠ 0 → P' s a s' ≤ (1 + 1 / (H : ℝ)) * P s a s' := by
    intro s a s' hw _
    have h1 := hWup P' hP' s a s' hw
    have a1 : (H : ℝ) * (P' s a s' - P s a s') ≤ P s a s' :=
      le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)) h1
    have hHp : (0 : ℝ) < H := by linarith
    have : P' s a s' - P s a s' ≤ P s a s' / H := by rw [le_div_iff₀ hHp]; linarith
    have e2 : (1 + 1 / (H : ℝ)) * P s a s' = P s a s' + P s a s' / H := by ring
    linarith
  -- the bad mass
  set D : ℕ → St → ℝ := fun n s => occIter P' π L.s0 n s - occW L W P' π n s with hD_def
  have hDnn : ∀ n s, 0 ≤ D n s := fun n s => sub_nonneg.2 (occW_le L W P' (hT P' hP').1 π hπ0 n s)
  have hmain1 : ∀ s a, max 0 (occ L P' π s a - Real.exp 2 * qLow L cs π s a) ≤
      D (L.layer s) s * π s a := by
    intro s a
    have hne : Nonempty cs := ⟨⟨P', hP'⟩⟩
    have hWle : occW L W P' π (L.layer s) s * π s a / Real.exp 2 ≤ qLow L cs π s a := by
      unfold qLow; apply le_ciInf; rintro ⟨Q, hQ⟩
      show _ ≤ occ L Q π s a
      have h1 := occW_ratio L W P' Q (hT P' hP').1 (hT Q hQ).1 π hπ0 r (by linarith)
        (hratio Q hQ) (L.layer s) s
      have h2 := occW_le L W Q (hT Q hQ).1 π hπ0 (L.layer s) s
      have h3 : r ^ (L.layer s) ≤ Real.exp 2 :=
        exp_bound_r H hH (L.layer s) (by have := L.layer_lt s; omega)
      have hwn := occW_nonneg L W Q (hT Q hQ).1 π hπ0 (L.layer s) s
      rw [div_le_iff₀ (Real.exp_pos 2)]
      unfold occ occS
      calc occW L W P' π (L.layer s) s * π s a
          ≤ (r ^ (L.layer s) * occW L W Q π (L.layer s) s) * π s a :=
            mul_le_mul_of_nonneg_right h1 (hπ0 s a)
        _ ≤ (Real.exp 2 * occIter Q π L.s0 (L.layer s) s) * π s a :=
            mul_le_mul_of_nonneg_right (mul_le_mul h3 h2 hwn (by positivity)) (hπ0 s a)
        _ = occIter Q π L.s0 (L.layer s) s * π s a * Real.exp 2 := by ring
    rw [div_le_iff₀ (Real.exp_pos 2)] at hWle
    have hocc : occ L P' π s a = occIter P' π L.s0 (L.layer s) s * π s a := rfl
    apply max_le (mul_nonneg (hDnn _ s) (hπ0 s a))
    rw [hocc, hD_def]; dsimp only; rw [sub_mul]; linarith
  have hsum1 : ∑ s, ∑ a, max 0 (occ L P' π s a - Real.exp 2 * qLow L cs π s a) ≤
      ∑ s, D (L.layer s) s := by
    apply Finset.sum_le_sum; intro s _
    calc ∑ a, max 0 (occ L P' π s a - Real.exp 2 * qLow L cs π s a)
        ≤ ∑ a, D (L.layer s) s * π s a := Finset.sum_le_sum fun a _ => hmain1 s a
      _ = D (L.layer s) s := by rw [← Finset.mul_sum, (hπ s).2, mul_one]
  have hDz : ∀ m s, m ≠ L.layer s → D m s = 0 := by
    intro m s hms
    have h1 : occIter P' π L.s0 m s = 0 := by
      by_contra h; exact hms (occIter_layer L P' (hT P' hP') π m s h).symm
    have h2 : occW L W P' π m s = 0 := by
      by_contra h; exact hms (occW_layer L W P' (hT P' hP') π m s h).symm
    simp [hD_def, h1, h2]
  have hsum2 : ∑ s, D (L.layer s) s = ∑ m ∈ Finset.range H, ∑ s, D m s := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s _
    rw [Finset.sum_eq_single (L.layer s)]
    · intro m _ hm'; exact hDz m s hm'
    · intro h; exact absurd (Finset.mem_range.2 (L.layer_lt s)) h
  set bad : ℕ → ℝ := fun j => ∑ s, ∑ a, ∑ s', occW L W P' π j s * π s a *
    (if W s a s' then 0 else P' s a s') with hbad_def
  have hbad0 : ∀ j, 0 ≤ bad j := fun j => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun s' _ => mul_nonneg (mul_nonneg
      (occW_nonneg L W P' (hT P' hP').1 π hπ0 j s) (hπ0 s a))
      (by split_ifs; exact le_refl 0; exact (hT P' hP').1 s a s')
  have hDbound : ∀ m, ∑ s, D m s ≤ ∑ j ∈ Finset.range m, bad j := by
    intro m; induction m with
    | zero => simp [hD_def, occIter, occW]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have := bad_step L W P' (hT P' hP') π hπ m
      simp only [hD_def, hbad_def] at this ih ⊢
      linarith
  set Bad := ∑ j ∈ Finset.range H, bad j with hBad_def
  have hBad0 : 0 ≤ Bad := Finset.sum_nonneg fun j _ => hbad0 j
  have hsum3 : ∑ m ∈ Finset.range H, ∑ s, D m s ≤ (H : ℝ) * Bad := by
    calc ∑ m ∈ Finset.range H, ∑ s, D m s ≤ ∑ m ∈ Finset.range H, Bad := by
          apply Finset.sum_le_sum; intro m hm'
          exact le_trans (hDbound m) (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (Finset.mem_range.1 hm').le) (fun j _ _ => hbad0 j))
      _ = (H : ℝ) * Bad := by simp
  -- bound on the bad transitions
  set y : St → A → ℝ := fun s a => β / max 1 (N s a : ℝ) with hy_def
  set R : ℕ → St → A → ℝ := fun j s a =>
    if j = L.layer s then Real.exp 1 * occIter P π L.s0 j s * π s a * (241 * (H : ℝ) ^ 2 * y s a)
    else 0 with hR_def
  have hR0 : ∀ j s a, 0 ≤ R j s a := by
    intro j s a; simp only [hR_def]; split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 1).le
        (occIter_nonneg' P hP.1 π hπ0 _ j s)) (hπ0 s a)) (mul_nonneg (by positivity) (hy s a))
    · exact le_refl 0
  have hT1 : ∀ j s a s', occW L W P' π j s * π s a * (if W s a s' then 0 else P' s a s') ≤ R j s a := by
    intro j s a s'
    by_cases hj : j = L.layer s
    · by_cases hw : W s a s'
      · rw [if_pos hw, mul_zero]; exact hR0 j s a
      · rw [if_neg hw]
        have hp1 := hnotW P' hP' s a s' hw
        have hrat := occW_ratio L W P' P (hT P' hP').1 hP.1 π hπ0 (1 + 1 / (H : ℝ))
          (by positivity) hup1 j s
        have hle := occW_le L W P hP.1 π hπ0 j s
        have hexp := exp_bound_1 H hH j (by have := L.layer_lt s; omega)
        have hPw := occW_nonneg L W P hP.1 π hπ0 j s
        have hoc : occW L W P' π j s ≤ Real.exp 1 * occIter P π L.s0 j s :=
          le_trans hrat (mul_le_mul hexp hle hPw (Real.exp_pos 1).le)
        simp only [hR_def, if_pos hj]
        apply mul_le_mul (mul_le_mul_of_nonneg_right hoc (hπ0 s a)) hp1 ((hT P' hP').1 s a s')
        exact mul_nonneg (mul_nonneg (Real.exp_pos 1).le (occIter_nonneg' P hP.1 π hπ0 _ j s)) (hπ0 s a)
    · have h2 : occW L W P' π j s = 0 := by
        by_contra h; exact hj (occW_layer L W P' (hT P' hP') π j s h).symm
      rw [h2]; simp only [zero_mul]; exact hR0 j s a
  have hBad : Bad ≤ ∑ s, ∑ a, (Fintype.card St : ℝ) * R (L.layer s) s a := by
    calc Bad = ∑ j ∈ Finset.range H, bad j := rfl
      _ ≤ ∑ j ∈ Finset.range H, ∑ s, ∑ a, (Fintype.card St : ℝ) * R j s a := by
          apply Finset.sum_le_sum; intro j _; apply Finset.sum_le_sum; intro s _
          apply Finset.sum_le_sum; intro a _
          calc ∑ s', occW L W P' π j s * π s a * (if W s a s' then 0 else P' s a s')
              ≤ ∑ _s' : St, R j s a := Finset.sum_le_sum fun s' _ => hT1 j s a s'
            _ = (Fintype.card St : ℝ) * R j s a := by simp
      _ = ∑ s, ∑ a, ∑ j ∈ Finset.range H, (Fintype.card St : ℝ) * R j s a := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro s _; rw [Finset.sum_comm]
      _ = ∑ s, ∑ a, (Fintype.card St : ℝ) * R (L.layer s) s a := by
          apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_eq_single (L.layer s)]
          · intro m _ hm'; simp [hR_def, hm']
          · intro h; exact absurd (Finset.mem_range.2 (L.layer_lt s)) h
  have hfin : ∑ s, ∑ a, (Fintype.card St : ℝ) * R (L.layer s) s a =
      Real.exp 1 * 241 * (Fintype.card St : ℝ) * (H : ℝ) ^ 2 * β *
        ∑ s, ∑ a, occ L P π s a / max 1 (N s a : ℝ) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
    simp only [hR_def, if_pos rfl, hy_def]
    unfold occ occS; ring
  have hfin2 := le_trans hBad (le_of_eq hfin)
  calc ∑ s, ∑ a, max 0 (occ L P' π s a - Real.exp 2 * qLow L cs π s a)
      ≤ (H : ℝ) * Bad := le_trans hsum1 (hsum2 ▸ hsum3)
    _ ≤ (H : ℝ) * (Real.exp 1 * 241 * (Fintype.card St : ℝ) * (H : ℝ) ^ 2 * β *
        ∑ s, ∑ a, occ L P π s a / max 1 (N s a : ℝ)) :=
          mul_le_mul_of_nonneg_left hfin2 (by positivity)
    _ = 241 * Real.exp 1 * (Fintype.card St : ℝ) * (H : ℝ) ^ 3 * β *
        ∑ s, ∑ a, occ L P π s a / max 1 (N s a : ℝ) := by ring
