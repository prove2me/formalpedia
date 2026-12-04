-- Prove2me | solution 1 for StrictBoundedRuns.successful_fixed_length_fiber_card_le_one
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-03T13:45:33.935387+00:00
-- url     : https://prove2.me/submissions/7a40e48c-ae4d-4a63-9892-c707130da40e

import Mathlib
import Definitions.hex_d4.hex_84.Def_collatzStrictBoundedRuns

noncomputable section

namespace StrictBoundedRuns



def ternaryClock : Letter → ℕ
  | .A => 7
  | .B => 10

def offset : Letter → ℕ
  | .A => 189
  | .B => 5103

def quotientFactor : Letter → ℕ
  | .A => 27
  | .B => 729







def repeatWord : ℕ → Letter → List Letter
  | 0, _ => []
  | n + 1, a => a :: repeatWord n a

theorem guard_iff_padic (a : Letter) (x : ℕ) :
    Guard a x ↔ padicValNat 2 (81 * x + 7) = bitClock a := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨q, hq, hodd⟩
    have hq0 : q ≠ 0 := by omega
    have hqval : padicValNat 2 q = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      rintro ⟨j, hj⟩
      omega
    rw [hq, padicValNat.mul (pow_ne_zero _ (by norm_num)) hq0,
      padicValNat.prime_pow, hqval, add_zero]
  · intro hv
    have hd : 2 ^ bitClock a ∣ 81 * x + 7 := by
      rw [← hv]
      exact pow_padicValNat_dvd (p := 2) (n := 81 * x + 7)
    rcases hd with ⟨q, hq⟩
    refine ⟨q, hq, ?_⟩
    have hnot : ¬2 ^ (bitClock a + 1) ∣ 81 * x + 7 := by
      rw [← hv]
      exact pow_succ_padicValNat_not_dvd
        (p := 2) (n := 81 * x + 7) (by omega)
    have hrem : q % 2 < 2 := Nat.mod_lt q (by omega)
    by_contra hodd
    have heven : q = 2 * (q / 2) := by omega
    apply hnot
    refine ⟨q / 2, ?_⟩
    calc
      81 * x + 7 = 2 ^ bitClock a * q := hq
      _ = 2 ^ bitClock a * (2 * (q / 2)) :=
        congrArg (fun z : ℕ => 2 ^ bitClock a * z) heven
      _ = 2 ^ (bitClock a + 1) * (q / 2) := by
        rw [pow_succ]
        ring

theorem step_eq_of_quotient (a : Letter) (x q : ℕ)
    (hq : 81 * x + 7 = 2 ^ bitClock a * q) :
    step a x = quotientFactor a * q := by
  cases a <;>
    norm_num [step, bitClock, quotientFactor] at hq ⊢ <;>
    omega

theorem native_ge_nine {x : ℕ} (hx : Native x) : 9 ≤ x := by
  unfold Native at hx
  omega

theorem native_step {a : Letter} {x : ℕ}
    (hx : Native x) (hg : Guard a x) : Native (step a x) := by
  rcases hg with ⟨q, hq, hodd⟩
  rw [step_eq_of_quotient a x q hq]
  change x % 10 = 9 at hx
  cases a with
  | A =>
      have hm := congrArg (fun z : ℕ => z % 10) hq
      norm_num [bitClock, Nat.add_mod, Nat.mul_mod, hx] at hm
      change (27 * q) % 10 = 9
      omega
  | B =>
      have hm := congrArg (fun z : ℕ => z % 10) hq
      norm_num [bitClock, Nat.add_mod, Nat.mul_mod, hx] at hm
      change (729 * q) % 10 = 9
      omega

theorem step_equation (a : Letter) (x : ℕ) (hg : Guard a x) :
    2 ^ bitClock a * step a x =
      3 ^ ternaryClock a * x + offset a := by
  rcases hg with ⟨q, hq, _⟩
  rw [step_eq_of_quotient a x q hq]
  cases a <;>
    norm_num [bitClock, ternaryClock, quotientFactor, offset] at hq ⊢ <;>
    omega

theorem guarded_input_lower_bound (a : Letter) (x : ℕ)
    (hg : Guard a x) : 809 ≤ x := by
  rcases hg with ⟨q, hq, _⟩
  cases a <;> norm_num [bitClock] at hq <;> omega

theorem guarded_step_lower_bound (a : Letter) (x : ℕ)
    (hg : Guard a x) : 27 ≤ step a x := by
  rcases hg with ⟨q, hq, hodd⟩
  rw [step_eq_of_quotient a x q hq]
  cases a <;> norm_num [quotientFactor] <;> omega

theorem successful_tail {a : Letter} {w : List Letter} {x : ℕ}
    (h : Successful (a :: w) x) : Successful w (step a x) := by
  exact ⟨native_step h.1 h.2.1, h.2.2⟩

theorem successful_endpoint (w : List Letter) (x : ℕ)
    (h : Successful w x) : Native (walk w x) := by
  induction w generalizing x with
  | nil => exact h.1
  | cons a w ih =>
      exact ih (step a x) (successful_tail h)

theorem successful_input_lower_bound {a : Letter}
    {w : List Letter} {x : ℕ}
    (h : Successful (a :: w) x) : 809 ≤ x :=
  guarded_input_lower_bound a x h.2.1

theorem successful_terminal_lower_bound :
    ∀ (w : List Letter) (x : ℕ),
      Successful w x → w ≠ [] → 27 ≤ walk w x := by
  intro w
  induction w with
  | nil =>
      intro _ _ hne
      exact False.elim (hne rfl)
  | cons a w ih =>
      intro x h _
      cases w with
      | nil =>
          simpa [walk] using guarded_step_lower_bound a x h.2.1
      | cons b w =>
          exact ih (step a x) (successful_tail h) (by simp)

def centerA (z : ℤ) : ℤ := 139 * z + 189
def centerB (z : ℤ) : ℤ := 6487 * z - 5103

def center : Letter → ℤ → ℤ
  | .A, z => centerA z
  | .B, z => centerB z

def scaleL : ℤ := 139 * 6487

def fixedNumerator : Letter → ℤ
  | .A => -189 * 6487
  | .B => 5103 * 139

def scaledCenter (a : Letter) (z : ℤ) : ℤ :=
  scaleL * z - fixedNumerator a

def centerMultiplier : Letter → ℤ
  | .A => 6487
  | .B => 139

theorem scaledCenter_factor (a : Letter) (z : ℤ) :
    scaledCenter a z = centerMultiplier a * center a z := by
  cases a <;>
    norm_num [scaledCenter, scaleL, fixedNumerator,
      centerMultiplier, center, centerA, centerB] <;>
    ring

theorem fixedNumerator_gap :
    fixedNumerator .B - fixedNumerator .A =
      (2 : ℤ) ^ 11 * 3 ^ 3 * 5 * 7 := by
  norm_num [fixedNumerator]

theorem fixedNumerator_gap_value :
    fixedNumerator .B - fixedNumerator .A = 1935360 := by
  norm_num [fixedNumerator]

theorem center_pos (a : Letter) (x : ℕ) (hx : Native x) :
    0 < center a (x : ℤ) := by
  have hx9 : (9 : ℤ) ≤ (x : ℤ) := by
    exact_mod_cast native_ge_nine hx
  cases a <;> dsimp [center, centerA, centerB] <;> omega

theorem centerMultiplier_pos (a : Letter) :
    0 < centerMultiplier a := by
  cases a <;> norm_num [centerMultiplier]

theorem scaledCenter_pos (a : Letter) (x : ℕ) (hx : Native x) :
    0 < scaledCenter a (x : ℤ) := by
  rw [scaledCenter_factor]
  exact mul_pos (centerMultiplier_pos a) (center_pos a x hx)

theorem center_even (a : Letter) (x : ℕ) (hx : Native x) :
    (2 : ℤ) ∣ center a (x : ℤ) := by
  have hxn : x = 10 * (x / 10) + 9 := by
    unfold Native at hx
    omega
  have hxz : (x : ℤ) = 10 * ((x / 10 : ℕ) : ℤ) + 9 := by
    exact_mod_cast hxn
  cases a with
  | A =>
      refine ⟨695 * ((x / 10 : ℕ) : ℤ) + 720, ?_⟩
      dsimp [center, centerA]
      omega
  | B =>
      refine ⟨32435 * ((x / 10 : ℕ) : ℤ) + 26640, ?_⟩
      dsimp [center, centerB]
      omega

theorem scaledCenter_even (a : Letter) (x : ℕ) (hx : Native x) :
    (2 : ℤ) ∣ scaledCenter a (x : ℤ) := by
  rcases center_even a x hx with ⟨j, hj⟩
  rw [scaledCenter_factor, hj]
  refine ⟨centerMultiplier a * j, ?_⟩
  ring

theorem center_step (a : Letter) (x : ℕ) (hg : Guard a x) :
    (2 : ℤ) ^ bitClock a * center a (step a x : ℤ) =
      (3 : ℤ) ^ ternaryClock a * center a (x : ℤ) := by
  have hn := step_equation a x hg
  have hi :
      (2 : ℤ) ^ bitClock a * (step a x : ℤ) =
        (3 : ℤ) ^ ternaryClock a * (x : ℤ) + (offset a : ℤ) := by
    exact_mod_cast hn
  cases a <;>
    norm_num [bitClock, ternaryClock, offset, center,
      centerA, centerB] at hi ⊢ <;>
    nlinarith

theorem scaledCenter_step (a : Letter) (x : ℕ) (hg : Guard a x) :
    (2 : ℤ) ^ bitClock a * scaledCenter a (step a x : ℤ) =
      (3 : ℤ) ^ ternaryClock a * scaledCenter a (x : ℤ) := by
  simp only [scaledCenter_factor]
  calc
    (2 : ℤ) ^ bitClock a *
        (centerMultiplier a * center a (step a x : ℤ)) =
      centerMultiplier a *
        ((2 : ℤ) ^ bitClock a * center a (step a x : ℤ)) := by ring
    _ = centerMultiplier a *
        ((3 : ℤ) ^ ternaryClock a * center a (x : ℤ)) := by
          rw [center_step a x hg]
    _ = (3 : ℤ) ^ ternaryClock a *
        (centerMultiplier a * center a (x : ℤ)) := by ring

theorem run_transport (a : Letter) (C : ℕ → ℤ)
    (hstep : ∀ x, Guard a x →
      (2 : ℤ) ^ bitClock a * C (step a x) =
        (3 : ℤ) ^ ternaryClock a * C x)
    (n x : ℕ) (h : Follows (repeatWord n a) x) :
    (2 : ℤ) ^ (bitClock a * n) * C (walk (repeatWord n a) x) =
      (3 : ℤ) ^ (ternaryClock a * n) * C x := by
  induction n generalizing x with
  | zero => simp [repeatWord, walk]
  | succ n ih =>
      change Guard a x ∧ Follows (repeatWord n a) (step a x) at h
      have hi := ih (step a x) h.2
      have hs := hstep x h.1
      change
        (2 : ℤ) ^ (bitClock a * (n + 1)) *
            C (walk (repeatWord n a) (step a x)) =
          (3 : ℤ) ^ (ternaryClock a * (n + 1)) * C x
      simp only [Nat.mul_succ, pow_add]
      calc
        (2 : ℤ) ^ (bitClock a * n) * (2 : ℤ) ^ bitClock a *
            C (walk (repeatWord n a) (step a x)) =
          (2 : ℤ) ^ bitClock a *
            ((2 : ℤ) ^ (bitClock a * n) *
              C (walk (repeatWord n a) (step a x))) := by ring
        _ = (2 : ℤ) ^ bitClock a *
            ((3 : ℤ) ^ (ternaryClock a * n) * C (step a x)) := by
              rw [hi]
        _ = (3 : ℤ) ^ (ternaryClock a * n) *
            ((2 : ℤ) ^ bitClock a * C (step a x)) := by ring
        _ = (3 : ℤ) ^ (ternaryClock a * n) *
            ((3 : ℤ) ^ ternaryClock a * C x) := by rw [hs]
        _ = (3 : ℤ) ^ (ternaryClock a * n) *
            (3 : ℤ) ^ ternaryClock a * C x := by ring

theorem center_run (a : Letter) (n x : ℕ)
    (h : Follows (repeatWord n a) x) :
    (2 : ℤ) ^ (bitClock a * n) *
        center a (walk (repeatWord n a) x : ℤ) =
      (3 : ℤ) ^ (ternaryClock a * n) * center a (x : ℤ) := by
  exact run_transport a (fun y => center a (y : ℤ))
    (fun y hy => center_step a y hy) n x h

theorem scaledCenter_run (a : Letter) (n x : ℕ)
    (h : Follows (repeatWord n a) x) :
    (2 : ℤ) ^ (bitClock a * n) *
        scaledCenter a (walk (repeatWord n a) x : ℤ) =
      (3 : ℤ) ^ (ternaryClock a * n) * scaledCenter a (x : ℤ) := by
  exact run_transport a (fun y => scaledCenter a (y : ℤ))
    (fun y hy => scaledCenter_step a y hy) n x h

def ExactTwo (z : ℤ) (k : ℕ) : Prop :=
  (2 : ℤ) ^ k ∣ z ∧ ¬(2 : ℤ) ^ (k + 1) ∣ z

theorem exactTwo_iff (z : ℤ) (k : ℕ) :
    ExactTwo z k ↔ z ≠ 0 ∧ padicValInt 2 z = k := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨hd, hnd⟩
    have hz : z ≠ 0 := by
      intro hz
      subst z
      exact hnd (dvd_zero _)
    have hlo : k ≤ padicValInt 2 z :=
      ((padicValInt_dvd_iff (p := 2) k z).mp hd).resolve_left hz
    have hhi : padicValInt 2 z < k + 1 := by
      by_contra hbad
      apply hnd
      exact (padicValInt_dvd_iff (p := 2) (k + 1) z).mpr
        (Or.inr (by omega))
    exact ⟨hz, by omega⟩
  · rintro ⟨hz, hv⟩
    constructor
    · exact (padicValInt_dvd_iff (p := 2) k z).mpr
        (Or.inr (by omega))
    · intro hd
      have hbad :=
        ((padicValInt_dvd_iff (p := 2) (k + 1) z).mp hd).resolve_left hz
      omega

theorem two_pow_value (n : ℕ) :
    padicValInt 2 ((2 : ℤ) ^ n) = n := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp [padicValInt]

theorem three_pow_value (n : ℕ) :
    padicValInt 2 ((3 : ℤ) ^ n) = 0 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hthree : padicValNat 2 3 = 0 :=
    padicValNat.eq_zero_of_not_dvd (by norm_num)
  simpa [padicValInt, hthree] using
    (padicValNat.pow (p := 2) (a := 3) n (by norm_num))

theorem centerMultiplier_value (a : Letter) :
    padicValInt 2 (centerMultiplier a) = 0 := by
  apply padicValInt.eq_zero_of_not_dvd
  cases a <;> norm_num [centerMultiplier]

theorem scaledCenter_value (a : Letter) (x : ℕ) (hx : Native x) :
    padicValInt 2 (scaledCenter a (x : ℤ)) =
      padicValInt 2 (center a (x : ℤ)) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [scaledCenter_factor,
    padicValInt.mul (ne_of_gt (centerMultiplier_pos a))
      (ne_of_gt (center_pos a x hx)),
    centerMultiplier_value, zero_add]

theorem valuation_of_transport {u v : ℤ} {t p : ℕ}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (h : (2 : ℤ) ^ t * v = (3 : ℤ) ^ p * u) :
    padicValInt 2 u = t + padicValInt 2 v := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hh := congrArg (padicValInt 2) h
  rw [padicValInt.mul
      (pow_ne_zero t (by norm_num : (2 : ℤ) ≠ 0)) hv,
    padicValInt.mul
      (pow_ne_zero p (by norm_num : (3 : ℤ) ≠ 0)) hu,
    two_pow_value, three_pow_value, zero_add] at hh
  exact hh.symm

theorem scaledCenter_value_pos (a : Letter) (x : ℕ)
    (hx : Native x) :
    1 ≤ padicValInt 2 (scaledCenter a (x : ℤ)) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : (2 : ℤ) ^ 1 ∣ scaledCenter a (x : ℤ) := by
    simpa using scaledCenter_even a x hx
  exact
    ((padicValInt_dvd_iff (p := 2) 1
      (scaledCenter a (x : ℤ))).mp hd).resolve_left
        (ne_of_gt (scaledCenter_pos a x hx))

theorem scaledCenter_step_value (a : Letter) (x : ℕ)
    (hx : Native x) (hg : Guard a x) :
    padicValInt 2 (scaledCenter a (x : ℤ)) =
      bitClock a + padicValInt 2 (scaledCenter a (step a x : ℤ)) := by
  exact valuation_of_transport
    (ne_of_gt (scaledCenter_pos a x hx))
    (ne_of_gt (scaledCenter_pos a (step a x) (native_step hx hg)))
    (scaledCenter_step a x hg)

theorem scaledCenter_run_value (a : Letter) (n x : ℕ)
    (h : Successful (repeatWord n a) x) :
    padicValInt 2 (scaledCenter a (x : ℤ)) =
      bitClock a * n +
        padicValInt 2 (scaledCenter a (walk (repeatWord n a) x : ℤ)) := by
  exact valuation_of_transport
    (ne_of_gt (scaledCenter_pos a x h.1))
    (ne_of_gt (scaledCenter_pos a (walk (repeatWord n a) x)
      (successful_endpoint (repeatWord n a) x h)))
    (scaledCenter_run a n x h.2)

theorem scaledCenter_run_value_lower (a : Letter) (n x : ℕ)
    (h : Successful (repeatWord n a) x) :
    bitClock a * n + 1 ≤
      padicValInt 2 (scaledCenter a (x : ℤ)) := by
  have he :=
    scaledCenter_value_pos a (walk (repeatWord n a) x)
      (successful_endpoint (repeatWord n a) x h)
  rw [scaledCenter_run_value a n x h]
  omega

theorem scaledCenter_guarded_twelve (a : Letter) (x : ℕ)
    (hx : Native x) (hg : Guard a x) :
    (2 : ℤ) ^ 12 ∣ scaledCenter a (x : ℤ) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv := scaledCenter_step_value a x hx hg
  have he := scaledCenter_value_pos a (step a x) (native_step hx hg)
  have hk : 11 ≤ bitClock a := by
    cases a <;> norm_num [bitClock]
  exact
    (padicValInt_dvd_iff (p := 2) 12
      (scaledCenter a (x : ℤ))).mpr (Or.inr (by omega))

theorem exactTwo_of_gap {u v : ℤ}
    (hd : (2 : ℤ) ^ 12 ∣ v)
    (hgap : u - v = 1935360 ∨ u - v = -1935360) :
    ExactTwo u 11 := by
  rcases hd with ⟨j, hj⟩
  constructor
  · rcases hgap with hgap | hgap
    · refine ⟨2 * j + 945, ?_⟩
      norm_num at hj ⊢
      omega
    · refine ⟨2 * j - 945, ?_⟩
      norm_num at hj ⊢
      omega
  · rintro ⟨k, hk⟩
    norm_num at hj hk
    rcases hgap with hgap | hgap <;> omega

theorem scaledCenter_switch_value (a b : Letter) (x : ℕ)
    (hab : a ≠ b) (hx : Native x) (hg : Guard b x) :
    padicValInt 2 (scaledCenter a (x : ℤ)) = 11 := by
  have hd := scaledCenter_guarded_twelve b x hx hg
  have hgap :
      scaledCenter a (x : ℤ) - scaledCenter b (x : ℤ) = 1935360 ∨
      scaledCenter a (x : ℤ) - scaledCenter b (x : ℤ) = -1935360 := by
    cases a <;> cases b
    · exact False.elim (hab rfl)
    · left
      dsimp [scaledCenter, scaleL, fixedNumerator]
      ring
    · right
      dsimp [scaledCenter, scaleL, fixedNumerator]
      ring
    · exact False.elim (hab rfl)
  exact ((exactTwo_iff _ _).mp (exactTwo_of_gap hd hgap)).2

theorem scaledCenter_run_switch_value (a b : Letter) (n x : ℕ)
    (h : Successful (repeatWord n a) x)
    (hab : a ≠ b)
    (hg : Guard b (walk (repeatWord n a) x)) :
    padicValInt 2 (scaledCenter a (x : ℤ)) =
      bitClock a * n + 11 := by
  rw [scaledCenter_run_value a n x h,
    scaledCenter_switch_value a b (walk (repeatWord n a) x)
      hab (successful_endpoint (repeatWord n a) x h) hg]

theorem pow_two_le_of_dvd_pos {z : ℤ} {t : ℕ}
    (hz : 0 < z) (hd : (2 : ℤ) ^ t ∣ z) :
    (2 : ℤ) ^ t ≤ z := by
  rcases hd with ⟨j, hj⟩
  have hp : 0 < (2 : ℤ) ^ t := pow_pos (by norm_num) t
  have hj1 : 1 ≤ j := by
    by_contra hbad
    have hj0 : j ≤ 0 := by omega
    have hz0 : z ≤ 0 := by
      rw [hj]
      exact mul_nonpos_of_nonneg_of_nonpos hp.le hj0
    omega
  calc
    (2 : ℤ) ^ t = (2 : ℤ) ^ t * 1 := by ring
    _ ≤ (2 : ℤ) ^ t * j := mul_le_mul_of_nonneg_left hj1 hp.le
    _ = z := hj.symm

theorem nonterminal_run_power_bound (a b : Letter) (n x : ℕ)
    (h : Successful (repeatWord n a) x)
    (hab : a ≠ b)
    (hg : Guard b (walk (repeatWord n a) x)) :
    (2 : ℤ) ^ (bitClock a * n + 11) ≤ center a (x : ℤ) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv :
      padicValInt 2 (center a (x : ℤ)) = bitClock a * n + 11 := by
    rw [← scaledCenter_value a x h.1]
    exact scaledCenter_run_switch_value a b n x h hab hg
  have hd : (2 : ℤ) ^ (bitClock a * n + 11) ∣ center a (x : ℤ) := by
    simpa [hv] using (padicValInt_dvd (p := 2) (center a (x : ℤ)))
  exact pow_two_le_of_dvd_pos (center_pos a x h.1) hd

theorem terminal_run_power_bound (a : Letter) (n x : ℕ)
    (h : Successful (repeatWord n a) x) :
    (2 : ℤ) ^ (bitClock a * n + 1) ≤ center a (x : ℤ) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv :
      bitClock a * n + 1 ≤ padicValInt 2 (center a (x : ℤ)) := by
    rw [← scaledCenter_value a x h.1]
    exact scaledCenter_run_value_lower a n x h
  have hd : (2 : ℤ) ^ (bitClock a * n + 1) ∣ center a (x : ℤ) :=
    (padicValInt_dvd_iff (p := 2) (bitClock a * n + 1)
      (center a (x : ℤ))).mpr (Or.inr hv)
  exact pow_two_le_of_dvd_pos (center_pos a x h.1) hd

end StrictBoundedRuns


namespace StrictBoundedRuns

def shift : ℝ := 189 / 139
def alpha : ℝ := 862 / 100000
def beta : ℝ := 937 / 100000
def height (x : ℝ) : ℝ := logTwo (x + shift)

theorem log_two_pos : 0 < Real.log (2 : ℝ) :=
  Real.log_pos (by norm_num)

theorem logTwo_two : logTwo 2 = 1 := by
  unfold logTwo
  exact div_self (ne_of_gt log_two_pos)

theorem logTwo_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logTwo (x * y) = logTwo x + logTwo y := by
  unfold logTwo
  rw [Real.log_mul (ne_of_gt hx) (ne_of_gt hy)]
  ring

theorem logTwo_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logTwo (x / y) = logTwo x - logTwo y := by
  unfold logTwo
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy)]
  ring

theorem logTwo_pow (x : ℝ) (n : ℕ) :
    logTwo (x ^ n) = (n : ℝ) * logTwo x := by
  unfold logTwo
  rw [Real.log_pow]
  ring

theorem logTwo_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    logTwo x ≤ logTwo y := by
  unfold logTwo
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log_two_pos.le

theorem logTwo_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    logTwo x < logTwo y := by
  unfold logTwo
  exact div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log_two_pos

theorem logTwo_pow_lt {x : ℝ} {m n : ℕ} (hx : 0 < x)
    (hp : x ^ m < (2 : ℝ) ^ n) :
    (m : ℝ) * logTwo x < (n : ℝ) := by
  have hh := logTwo_lt (pow_pos hx m) hp
  rw [logTwo_pow, logTwo_pow, logTwo_two] at hh
  simpa only [mul_one] using hh

theorem A_integer_capacity {u t : ℕ}
    (hp : 2 ^ (t + 11) ≤ 139 * u + 189) :
    2 ^ (8 * t + 31) * 139 ^ 8 < (139 * u + 189) ^ 8 := by
  have hc : (139 : ℕ) ^ 8 < 2 ^ 57 := by norm_num
  have hpow : (2 ^ (t + 11)) ^ 8 ≤ (139 * u + 189) ^ 8 :=
    pow_le_pow_left₀ (Nat.zero_le _) hp 8
  calc
    2 ^ (8 * t + 31) * 139 ^ 8 < 2 ^ (8 * t + 31) * 2 ^ 57 :=
      mul_lt_mul_of_pos_left hc (by positivity)
    _ = (2 ^ (t + 11)) ^ 8 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    _ ≤ (139 * u + 189) ^ 8 := hpow

theorem B_integer_capacity {u t : ℕ}
    (hp : 2 ^ (t + 11) ≤ 6487 * u - 5103) :
    2 ^ (4 * t) * 6487 ^ 4 < 2 ^ 7 * (6487 * u - 5103) ^ 4 := by
  have hc : (6487 : ℕ) ^ 4 < 2 ^ 51 := by norm_num
  have hpow : (2 ^ (t + 11)) ^ 4 ≤ (6487 * u - 5103) ^ 4 :=
    pow_le_pow_left₀ (Nat.zero_le _) hp 4
  calc
    2 ^ (4 * t) * 6487 ^ 4 < 2 ^ (4 * t) * 2 ^ 51 :=
      mul_lt_mul_of_pos_left hc (by positivity)
    _ = 2 ^ 7 * (2 ^ (t + 11)) ^ 4 := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ 2 ^ 7 * (6487 * u - 5103) ^ 4 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)

theorem capacityA {u : ℝ} {t k : ℕ} (hu : 809 ≤ u)
    (hp : (2 : ℝ) ^ (t + k) ≤ 139 * u + 189) :
    (t : ℝ) ≤ height u + 57 / 8 - (k : ℝ) := by
  have hu' : 0 < u + shift := by
    dsimp [shift]
    linarith
  have hf : 139 * u + 189 = 139 * (u + shift) := by
    dsimp [shift]
    ring
  have hh := logTwo_mono (by positivity : 0 < (2 : ℝ) ^ (t + k)) hp
  rw [hf, logTwo_pow, logTwo_two,
    logTwo_mul (by norm_num : 0 < (139 : ℝ)) hu'] at hh
  norm_num only [Nat.cast_add, mul_one] at hh
  change (t : ℝ) + (k : ℝ) ≤ logTwo 139 + height u at hh
  have hc := logTwo_pow_lt (by norm_num : 0 < (139 : ℝ))
    (by norm_num : (139 : ℝ) ^ 8 < (2 : ℝ) ^ 57)
  norm_num only [Nat.cast_ofNat] at hc
  linarith only [hh, hc]

theorem capacityB {u : ℝ} {t k : ℕ} (hu : 809 ≤ u)
    (hp : (2 : ℝ) ^ (t + k) ≤ 6487 * u - 5103) :
    (t : ℝ) ≤ height u + 51 / 4 - (k : ℝ) := by
  have hu' : 0 < u + shift := by
    dsimp [shift]
    linarith
  have hp' : (2 : ℝ) ^ (t + k) ≤ 6487 * (u + shift) := by
    calc
      (2 : ℝ) ^ (t + k) ≤ 6487 * u - 5103 := hp
      _ ≤ 6487 * (u + shift) := by
        dsimp [shift]
        linarith
  have hh := logTwo_mono (by positivity : 0 < (2 : ℝ) ^ (t + k)) hp'
  rw [logTwo_pow, logTwo_two,
    logTwo_mul (by norm_num : 0 < (6487 : ℝ)) hu'] at hh
  norm_num only [Nat.cast_add, mul_one] at hh
  change (t : ℝ) + (k : ℝ) ≤ logTwo 6487 + height u at hh
  have hc := logTwo_pow_lt (by norm_num : 0 < (6487 : ℝ))
    (by norm_num : (6487 : ℝ) ^ 4 < (2 : ℝ) ^ 51)
  norm_num only [Nat.cast_ofNat] at hc
  linarith only [hh, hc]

theorem capacityA_nonterminal {u : ℝ} {t : ℕ} (hu : 809 ≤ u)
    (hp : (2 : ℝ) ^ (t + 11) ≤ 139 * u + 189) :
    (t : ℝ) ≤ height u - 31 / 8 := by
  have hh := capacityA hu hp
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh]

theorem capacityB_nonterminal {u : ℝ} {t : ℕ} (hu : 809 ≤ u)
    (hp : (2 : ℝ) ^ (t + 11) ≤ 6487 * u - 5103) :
    (t : ℝ) ≤ height u + 7 / 4 := by
  have hh := capacityB hu hp
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh]

theorem capacityA_terminal {u : ℝ} {t : ℕ} (hu : 809 ≤ u)
    (hp : (2 : ℝ) ^ (t + 1) ≤ 139 * u + 189) :
    (t : ℝ) ≤ height u - 31 / 8 + 10 := by
  have hh := capacityA hu hp
  norm_num only [Nat.cast_one] at hh
  linarith only [hh]

theorem capacityB_terminal {u : ℝ} {t : ℕ} (hu : 809 ≤ u)
    (hp : (2 : ℝ) ^ (t + 1) ≤ 6487 * u - 5103) :
    (t : ℝ) ≤ height u + 7 / 4 + 10 := by
  have hh := capacityB hu hp
  norm_num only [Nat.cast_one] at hh
  linarith only [hh]

theorem three_pow_306_lt : (3 : ℕ) ^ 306 < 2 ^ 485 := by
  rw [show (306 : ℕ) = 153 + 153 from rfl, show (485 : ℕ) = 243 + 242 from rfl, pow_add, pow_add]
  norm_num

theorem three_pow_971_lt : (3 : ℕ) ^ 971 < 2 ^ 1539 := by
  rw [show (971 : ℕ) = 243 + 243 + 243 + 242 from rfl,
    show (1539 : ℕ) = 255 + 255 + 255 + 255 + 255 + 255 + 9 from rfl]
  simp only [pow_add]
  norm_num

theorem logTwo_three_lt_485_306 : logTwo 3 < 485 / 306 := by
  have hh := logTwo_pow_lt (by norm_num : 0 < (3 : ℝ))
    (by exact_mod_cast three_pow_306_lt)
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh]

theorem log_two_gt_two_thirds : (2 : ℝ) / 3 < Real.log 2 := by
  have hp : ((24 : ℝ) / 23) ^ 16 < 2 := by norm_num
  have hh := Real.log_lt_log (by positivity : 0 < ((24 : ℝ) / 23) ^ 16) hp
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hb := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (24 : ℝ) / 23)
  norm_num at hb
  linarith only [hh, hb]

theorem logTwo_A_multiplier_lt : logTwo ((2187 : ℝ) / 2048) < 11 * alpha := by
  have he : logTwo ((2187 : ℝ) / 2048) = 7 * logTwo 3 - 11 := by
    rw [show (2187 : ℝ) / 2048 = (3 : ℝ) ^ 7 / (2 : ℝ) ^ 11 by norm_num,
      logTwo_div (by norm_num) (by norm_num), logTwo_pow, logTwo_pow, logTwo_two]
    push_cast
    ring
  rw [he]
  dsimp [alpha]
  linarith only [logTwo_three_lt_485_306]

theorem logTwo_B_multiplier_lt : logTwo ((1269 : ℝ) / 1408) < -16 * beta := by
  have hp : (3 : ℝ) ^ 971 < (2 : ℝ) ^ 1539 := by
    exact_mod_cast three_pow_971_lt
  have h3 := Real.log_lt_log (by positivity : 0 < (3 : ℝ) ^ 971) hp
  rw [Real.log_pow, Real.log_pow] at h3
  norm_num only [Nat.cast_ofNat] at h3
  have hc := Real.log_lt_sub_one_of_pos
    (by norm_num : 0 < (24064 : ℝ) / 24057)
    (by norm_num : (24064 : ℝ) / 24057 ≠ 1)
  norm_num at hc
  have he : (1269 : ℝ) / 1408 =
      ((3 : ℝ) ^ 10 / (2 : ℝ) ^ 16) * ((24064 : ℝ) / 24057) := by norm_num
  have hl : Real.log ((1269 : ℝ) / 1408) =
      10 * Real.log 3 - 16 * Real.log 2 + Real.log ((24064 : ℝ) / 24057) := by
    rw [he, Real.log_mul (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hb : Real.log ((1269 : ℝ) / 1408) < (-16 * beta) * Real.log 2 := by
    rw [hl]
    dsimp [beta]
    linarith only [h3, hc, log_two_gt_two_thirds]
  unfold logTwo
  exact (div_lt_iff₀ log_two_pos).2 hb

theorem A_shift_eq {u v : ℝ} (he : 2048 * v = 2187 * u + 189) :
    v + shift = ((2187 : ℝ) / 2048) * (u + shift) := by
  dsimp [shift]
  linarith

theorem B_shift_le {u v : ℝ} (hu : 809 ≤ u)
    (he : 65536 * v = 59049 * u + 5103) :
    v + shift ≤ ((1269 : ℝ) / 1408) * (u + shift) := by
  dsimp [shift]
  linarith

theorem A_height_step {u v : ℝ} (hu : 809 ≤ u)
    (he : 2048 * v = 2187 * u + 189) :
    height v - height u ≤ 11 * alpha := by
  have hu' : 0 < u + shift := by
    dsimp [shift]
    linarith
  have hh : height v - height u = logTwo ((2187 : ℝ) / 2048) := by
    unfold height
    rw [A_shift_eq he, logTwo_mul (by norm_num) hu']
    ring
  rw [hh]
  exact logTwo_A_multiplier_lt.le

theorem B_height_step {u v : ℝ} (hu : 809 ≤ u)
    (he : 65536 * v = 59049 * u + 5103) :
    height v - height u ≤ -16 * beta := by
  have hu' : 0 < u + shift := by
    dsimp [shift]
    linarith
  have hv' : 0 < v + shift := by
    dsimp [shift]
    linarith
  have hh := logTwo_mono hv' (B_shift_le hu he)
  rw [logTwo_mul (by norm_num) hu'] at hh
  change height v ≤ logTwo ((1269 : ℝ) / 1408) + height u at hh
  linarith only [hh, logTwo_B_multiplier_lt]

theorem height_lt_one_add_logTwo {x : ℝ} (hx : 809 ≤ x) :
    height x < 1 + logTwo x := by
  have hx' : 0 < x := by linarith
  have hs : 0 < x + shift := by
    dsimp [shift]
    linarith
  have hlt : x + shift < 2 * x := by
    dsimp [shift]
    linarith
  have hh := logTwo_lt hs hlt
  rw [logTwo_mul (by norm_num) hx', logTwo_two] at hh
  exact hh

theorem terminal_height_gt {x : ℝ} (hx : 27 ≤ x) : 31 / 8 < height x := by
  have hp : (2 : ℝ) ^ 31 < (27 : ℝ) ^ 8 := by norm_num
  have hh := logTwo_lt (by positivity : 0 < (2 : ℝ) ^ 31) hp
  rw [logTwo_pow, logTwo_pow, logTwo_two] at hh
  norm_num only [Nat.cast_ofNat, mul_one] at hh
  have hs : (27 : ℝ) ≤ x + shift := by
    dsimp [shift]
    linarith
  have hm := logTwo_mono (by norm_num : 0 < (27 : ℝ)) hs
  change logTwo 27 ≤ height x at hm
  linarith only [hh, hm]

theorem final227 {x K C D : ℝ} (hx : 809 ≤ x)
    (hC0 : 0 ≤ C) (hC : C < 227) (hCD : C + D + 10 < 0)
    (hK : K ≤ C * height x + D + 10) :
    K < 227 * logTwo x := by
  have hlog : 0 < logTwo x := by
    unfold logTwo
    exact div_pos (Real.log_pos (by linarith)) log_two_pos
  have hh := mul_le_mul_of_nonneg_left (height_lt_one_add_logTwo hx).le hC0
  calc
    K ≤ C * height x + D + 10 := hK
    _ ≤ C * (1 + logTwo x) + D + 10 := by linarith
    _ = C * logTwo x + (C + D + 10) := by ring
    _ < C * logTwo x := by linarith
    _ < 227 * logTwo x := mul_lt_mul_of_pos_right hC hlog

def heightRate : Letter → ℝ
  | .A => alpha
  | .B => -beta

theorem guarded_height_step (a : Letter) (x : ℕ) (hg : Guard a x) :
    height (step a x : ℝ) - height (x : ℝ) ≤
      heightRate a * (bitClock a : ℝ) := by
  have hx : (809 : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast guarded_input_lower_bound a x hg
  have hs := step_equation a x hg
  cases a with
  | A =>
      norm_num [bitClock, ternaryClock, offset] at hs
      have he : (2048 : ℝ) * (step Letter.A x : ℝ) =
          2187 * (x : ℝ) + 189 := by
        exact_mod_cast hs
      have hh := A_height_step hx he
      change height (step Letter.A x : ℝ) - height (x : ℝ) ≤ alpha * 11
      linarith only [hh]
  | B =>
      norm_num [bitClock, ternaryClock, offset] at hs
      have he : (65536 : ℝ) * (step Letter.B x : ℝ) =
          59049 * (x : ℝ) + 5103 := by
        exact_mod_cast hs
      have hh := B_height_step hx he
      change height (step Letter.B x : ℝ) - height (x : ℝ) ≤ -beta * 16
      linarith only [hh]

theorem actual_run_height (n : ℕ) (a : Letter) (x : ℕ)
    (h : Follows (repeatWord n a) x) :
    height (walk (repeatWord n a) x : ℝ) - height (x : ℝ) ≤
      heightRate a * ((bitClock a * n : ℕ) : ℝ) := by
  induction n generalizing x with
  | zero => simp [repeatWord, walk]
  | succ n ih =>
      have hh : Guard a x ∧ Follows (repeatWord n a) (step a x) := h
      have hstep := guarded_height_step a x hh.1
      have hrest := ih (step a x) hh.2
      change
        height (walk (repeatWord n a) (step a x) : ℝ) - height (x : ℝ) ≤
          heightRate a * ((bitClock a * (n + 1) : ℕ) : ℝ)
      calc
        height (walk (repeatWord n a) (step a x) : ℝ) - height (x : ℝ) =
            (height (walk (repeatWord n a) (step a x) : ℝ) -
              height (step a x : ℝ)) +
            (height (step a x : ℝ) - height (x : ℝ)) := by ring
        _ ≤ heightRate a * ((bitClock a * n : ℕ) : ℝ) +
            heightRate a * (bitClock a : ℝ) := add_le_add hrest hstep
        _ = heightRate a * ((bitClock a * (n + 1) : ℕ) : ℝ) := by
          push_cast
          ring

end StrictBoundedRuns


namespace StrictBoundedRuns.SlotKernel

def alpha : ℝ := 862 / 100000
def beta : ℝ := 937 / 100000

theorem alpha_nonneg : 0 ≤ alpha := by norm_num [alpha]
theorem beta_nonneg : 0 ≤ beta := by norm_num [beta]

structure AffineBound where
  slope : ℝ
  intercept : ℝ

def value (b : AffineBound) (h : ℝ) : ℝ :=
  b.slope * h + b.intercept

def pushA (b : AffineBound) : AffineBound :=
  { slope := b.slope + (1 + alpha * b.slope)
    intercept := b.intercept - (31 / 8 : ℝ) * (1 + alpha * b.slope) }

def pushB (b : AffineBound) : AffineBound :=
  { slope := b.slope + max (0 : ℝ) (1 - beta * b.slope)
    intercept :=
      b.intercept + (7 / 4 : ℝ) * max (0 : ℝ) (1 - beta * b.slope) }

theorem pushA_slope_nonneg (b : AffineBound)
    (hb : 0 ≤ b.slope) : 0 ≤ (pushA b).slope := by
  have hp : 0 ≤ alpha * b.slope := mul_nonneg alpha_nonneg hb
  change 0 ≤ b.slope + (1 + alpha * b.slope)
  linarith

theorem pushB_slope_nonneg (b : AffineBound)
    (hb : 0 ≤ b.slope) : 0 ≤ (pushB b).slope := by
  exact add_nonneg hb (le_max_left _ _)

theorem pushA_slope_ge (b : AffineBound)
    (hb : 0 ≤ b.slope) : b.slope + 1 ≤ (pushA b).slope := by
  have hp : 0 ≤ alpha * b.slope := mul_nonneg alpha_nonneg hb
  change b.slope + 1 ≤ b.slope + (1 + alpha * b.slope)
  linarith

theorem pushB_slope_ge (b : AffineBound) :
    b.slope ≤ (pushB b).slope := by
  have hz : 0 ≤ max (0 : ℝ) (1 - beta * b.slope) := le_max_left _ _
  change b.slope ≤ b.slope + max (0 : ℝ) (1 - beta * b.slope)
  linarith

theorem pushA_sound (b : AffineBound) (hb : 0 ≤ b.slope)
    (h t h' K : ℝ)
    (hcap : t ≤ h - 31 / 8)
    (hmove : h' ≤ h + alpha * t)
    (hsuffix : K ≤ value b h') :
    t + K ≤ value (pushA b) h := by
  have hmul : b.slope * h' ≤ b.slope * (h + alpha * t) :=
    mul_le_mul_of_nonneg_left hmove hb
  have hz : 0 ≤ 1 + alpha * b.slope := by
    have hp : 0 ≤ alpha * b.slope := mul_nonneg alpha_nonneg hb
    linarith
  have hcapmul :
      (1 + alpha * b.slope) * t ≤
        (1 + alpha * b.slope) * (h - 31 / 8) :=
    mul_le_mul_of_nonneg_left hcap hz
  dsimp [value] at hsuffix
  dsimp [value, pushA]
  nlinarith [hmul, hcapmul]

theorem pushB_sound (b : AffineBound) (hb : 0 ≤ b.slope)
    (h t h' K : ℝ)
    (ht : 0 ≤ t)
    (hcap : t ≤ h + 7 / 4)
    (hmove : h' ≤ h - beta * t)
    (hsuffix : K ≤ value b h') :
    t + K ≤ value (pushB b) h := by
  have hmul : b.slope * h' ≤ b.slope * (h - beta * t) :=
    mul_le_mul_of_nonneg_left hmove hb
  have hz0 : 0 ≤ max (0 : ℝ) (1 - beta * b.slope) := le_max_left _ _
  have hz1 :
      1 - beta * b.slope ≤ max (0 : ℝ) (1 - beta * b.slope) :=
    le_max_right _ _
  have hcoef :
      (1 - beta * b.slope) * t ≤
        max (0 : ℝ) (1 - beta * b.slope) * t :=
    mul_le_mul_of_nonneg_right hz1 ht
  have hcapmul :
      max (0 : ℝ) (1 - beta * b.slope) * t ≤
        max (0 : ℝ) (1 - beta * b.slope) * (h + 7 / 4) :=
    mul_le_mul_of_nonneg_left hcap hz0
  dsimp [value] at hsuffix
  dsimp [value, pushB]
  nlinarith [hmul, hcoef, hcapmul]

def Allows (a : Letter) (h t h' : ℝ) : Prop :=
  match a with
  | .A => 0 ≤ t ∧ t ≤ h - 31 / 8 ∧ h' ≤ h + alpha * t
  | .B => 0 ≤ t ∧ t ≤ h + 7 / 4 ∧ h' ≤ h - beta * t

inductive Trace : List Letter → ℝ → ℝ → ℝ → Prop where
  | nil (h : ℝ) : Trace [] h 0 h
  | cons {a : Letter} {w : List Letter} {h t h' K z : ℝ}
      (head : Allows a h t h')
      (tail : Trace w h' K z) :
      Trace (a :: w) h (t + K) z

def wordBound : List Letter → AffineBound
  | [] => ⟨0, 0⟩
  | .A :: w => pushA (wordBound w)
  | .B :: w => pushB (wordBound w)

theorem wordBound_nonneg (w : List Letter) :
    0 ≤ (wordBound w).slope := by
  induction w with
  | nil => norm_num [wordBound]
  | cons a w ih =>
      cases a with
      | A => exact pushA_slope_nonneg (wordBound w) ih
      | B => exact pushB_slope_nonneg (wordBound w) ih

theorem Trace.bound {w : List Letter} {h K z : ℝ}
    (hw : Trace w h K z) : K ≤ value (wordBound w) h := by
  induction hw with
  | nil h => simp [wordBound, value]
  | @cons a w h t h' K _z hs _htail ih =>
      cases a with
      | A =>
          rcases hs with ⟨_, hcap, hmove⟩
          exact pushA_sound (wordBound w) (wordBound_nonneg w)
            h t h' K hcap hmove ih
      | B =>
          rcases hs with ⟨ht, hcap, hmove⟩
          exact pushB_sound (wordBound w) (wordBound_nonneg w)
            h t h' K ht hcap hmove ih

theorem allows_zero (a : Letter) (h : ℝ)
    (hh : 31 / 8 ≤ h) : Allows a h 0 h := by
  cases a with
  | A =>
      dsimp [Allows]
      refine ⟨le_rfl, ?_, ?_⟩
      · linarith
      · simp
  | B =>
      dsimp [Allows]
      refine ⟨le_rfl, ?_, ?_⟩
      · linarith
      · simp

theorem zero_trace (w : List Letter) (h : ℝ)
    (hh : 31 / 8 ≤ h) : Trace w h 0 h := by
  induction w with
  | nil => exact Trace.nil h
  | cons a w ih =>
      simpa only [zero_add] using
        (Trace.cons (h := h) (t := 0) (h' := h)
          (K := 0) (z := h) (allows_zero a h hh) ih)

def pattern : Nat → List Letter
  | 0 => [.B]
  | r + 1 => .B :: .A :: pattern r

def coeff : Nat → AffineBound
  | 0 => ⟨1, 7 / 4⟩
  | r + 1 => pushB (pushA (coeff r))

theorem wordBound_pattern (r : Nat) :
    wordBound (pattern r) = coeff r := by
  induction r with
  | zero => norm_num [pattern, wordBound, coeff, pushB]
  | succ r ih => simp only [pattern, wordBound, coeff, ih]

theorem coeff_slope_nonneg (r : Nat) : 0 ≤ (coeff r).slope := by
  induction r with
  | zero => norm_num [coeff]
  | succ r ih =>
      exact pushB_slope_nonneg (pushA (coeff r))
        (pushA_slope_nonneg (coeff r) ih)

theorem coeff_slope_ge (r : Nat) :
    (r : ℝ) + 1 ≤ (coeff r).slope := by
  induction r with
  | zero => norm_num [coeff]
  | succ r ih =>
      have ha : (coeff r).slope + 1 ≤ (pushA (coeff r)).slope :=
        pushA_slope_ge (coeff r) (coeff_slope_nonneg r)
      have hb :
          (pushA (coeff r)).slope ≤ (pushB (pushA (coeff r))).slope :=
        pushB_slope_ge (pushA (coeff r))
      simp only [coeff, Nat.cast_succ]
      linarith

theorem coeff_slope_recurrence (r : Nat) :
    (coeff (r + 1)).slope =
      max ((1 + alpha) * (coeff r).slope + 1)
        ((1 - beta) * ((1 + alpha) * (coeff r).slope + 1) + 1) := by
  change
    (coeff r).slope + (1 + alpha * (coeff r).slope) +
      max (0 : ℝ)
        (1 - beta * ((coeff r).slope + (1 + alpha * (coeff r).slope))) =
    max ((1 + alpha) * (coeff r).slope + 1)
      ((1 - beta) * ((1 + alpha) * (coeff r).slope + 1) + 1)
  have hA :
      (coeff r).slope + (1 + alpha * (coeff r).slope) =
        (1 + alpha) * (coeff r).slope + 1 := by ring
  rw [hA]
  by_cases hz : 0 ≤ 1 - beta * ((1 + alpha) * (coeff r).slope + 1)
  · have hR :
        (1 + alpha) * (coeff r).slope + 1 ≤
          (1 - beta) * ((1 + alpha) * (coeff r).slope + 1) + 1 := by
      nlinarith
    rw [max_eq_right hz, max_eq_right hR]
    ring
  · have hz' :
        1 - beta * ((1 + alpha) * (coeff r).slope + 1) ≤ 0 := by linarith
    have hR :
        (1 - beta) * ((1 + alpha) * (coeff r).slope + 1) + 1 ≤
          (1 + alpha) * (coeff r).slope + 1 := by nlinarith
    rw [max_eq_left hz', max_eq_left hR]
    ring

theorem coeff_intercept_step (r : Nat) :
    (coeff (r + 1)).intercept ≤
      (coeff r).intercept - 17 / 8 -
        (31 / 8 : ℝ) * alpha * (coeff r).slope := by
  have hA0 : 0 ≤ (pushA (coeff r)).slope :=
    pushA_slope_nonneg (coeff r) (coeff_slope_nonneg r)
  have hp : 0 ≤ beta * (pushA (coeff r)).slope :=
    mul_nonneg beta_nonneg hA0
  have hz :
      max (0 : ℝ) (1 - beta * (pushA (coeff r)).slope) ≤ 1 := by
    apply max_le
    · norm_num
    · linarith
  change
    (pushA (coeff r)).intercept +
      (7 / 4 : ℝ) * max (0 : ℝ) (1 - beta * (pushA (coeff r)).slope) ≤
      (coeff r).intercept - 17 / 8 -
        (31 / 8 : ℝ) * alpha * (coeff r).slope
  dsimp only [pushA] at hz ⊢
  nlinarith

def dEnvelope (r : Nat) : ℝ :=
  7 / 4 - (17 / 8 : ℝ) * (r : ℝ) -
    (31 / 16 : ℝ) * alpha * (r : ℝ) * ((r : ℝ) + 1)

theorem coeff_intercept_le (r : Nat) :
    (coeff r).intercept ≤ dEnvelope r := by
  induction r with
  | zero => norm_num [coeff, dEnvelope]
  | succ r ih =>
      have hs := coeff_intercept_step r
      have hc := coeff_slope_ge r
      have hm : 0 ≤ (31 / 8 : ℝ) * alpha := by norm_num [alpha]
      have hp :
          (31 / 8 : ℝ) * alpha * ((r : ℝ) + 1) ≤
            (31 / 8 : ℝ) * alpha * (coeff r).slope :=
        mul_le_mul_of_nonneg_left hc hm
      dsimp [dEnvelope] at ih ⊢
      simp only [Nat.cast_succ]
      nlinarith [hs, hp]

theorem intercept104_lt : (coeff 104).intercept < -400 := by
  apply lt_of_le_of_lt (coeff_intercept_le 104)
  norm_num [dEnvelope, alpha]

theorem cap_final_A {h t : ℝ}
    (ht : 0 ≤ t) (hh : 31 / 8 ≤ h)
    (hcap : t ≤ h - 31 / 8 + 10) :
    ∃ c : ℝ,
      0 ≤ c ∧ c ≤ t ∧ t ≤ c + 10 ∧
      Allows .A h c (h + alpha * c) ∧
      31 / 8 ≤ h + alpha * c := by
  let c : ℝ := min t (h - 31 / 8)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    exact le_min ht (sub_nonneg.mpr hh)
  have hct : c ≤ t := min_le_left _ _
  have hccap : c ≤ h - 31 / 8 := min_le_right _ _
  have hcten : t - 10 ≤ c := by
    apply le_min
    · linarith
    · linarith
  have hallow : Allows .A h c (h + alpha * c) :=
    ⟨hc0, hccap, le_rfl⟩
  have hp : 0 ≤ alpha * c := mul_nonneg alpha_nonneg hc0
  refine ⟨c, hc0, hct, ?_, hallow, ?_⟩
  · linarith
  · linarith

theorem cap_final_B {h t h' : ℝ}
    (ht : 0 ≤ t) (hh : 31 / 8 ≤ h)
    (hcap : t ≤ h + 7 / 4 + 10)
    (hmove : h' ≤ h - beta * t) :
    ∃ c : ℝ,
      0 ≤ c ∧ c ≤ t ∧ t ≤ c + 10 ∧ Allows .B h c h' := by
  let c : ℝ := min t (h + 7 / 4)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    apply le_min ht
    linarith
  have hct : c ≤ t := min_le_left _ _
  have hccap : c ≤ h + 7 / 4 := min_le_right _ _
  have hcten : t - 10 ≤ c := by
    apply le_min
    · linarith
    · linarith
  have hp : beta * c ≤ beta * t :=
    mul_le_mul_of_nonneg_left hct beta_nonneg
  have hcmove : h' ≤ h - beta * c := by linarith
  have hallow : Allows .B h c h' := ⟨hc0, hccap, hcmove⟩
  refine ⟨c, hc0, hct, ?_, hallow⟩
  linarith

theorem final_from_slots {h k z K ell : ℝ}
    (htrace : Trace (pattern 104) h k z)
    (hfull : K ≤ k + 10)
    (hheight : h ≤ ell + 1)
    (hell : 0 ≤ ell)
    (hnum : (coeff 104).slope < 227) :
    K < 227 * ell := by
  have hk := htrace.bound
  rw [wordBound_pattern] at hk
  dsimp [value] at hk
  have hC0 := coeff_slope_nonneg 104
  have hD := intercept104_lt
  have hm1 :
      (coeff 104).slope * h ≤ (coeff 104).slope * (ell + 1) :=
    mul_le_mul_of_nonneg_left hheight hC0
  have hm2 : (coeff 104).slope * ell ≤ 227 * ell :=
    mul_le_mul_of_nonneg_right (le_of_lt hnum) hell
  nlinarith

end StrictBoundedRuns.SlotKernel


namespace StrictBoundedRuns.SlotKernel

noncomputable def slopeUpdate (c : ℝ) : ℝ :=
  (1 + (1 + alpha) * c) +
    max 0 (1 - beta * (1 + (1 + alpha) * c))

noncomputable def epsilon : ℝ := beta - alpha + alpha * beta

theorem coeff_slope_succ (n : ℕ) :
    (coeff (n + 1)).slope = slopeUpdate (coeff n).slope := by
  have h : (coeff n).slope + (1 + alpha * (coeff n).slope) =
      1 + (1 + alpha) * (coeff n).slope := by ring
  simpa only [coeff, pushA, pushB, slopeUpdate] using
    congrArg (fun z : ℝ => z + max 0 (1 - beta * z)) h

theorem slopeUpdate_gain (c : ℝ) :
    c + 19 / 10 ≤ slopeUpdate c := by
  by_cases h : 0 ≤ 1 - beta * (1 + (1 + alpha) * c)
  · rw [slopeUpdate, max_eq_right h]
    dsimp [alpha, beta] at *
    nlinarith
  · have h' : 1 - beta * (1 + (1 + alpha) * c) ≤ 0 := by linarith
    rw [slopeUpdate, max_eq_left h']
    dsimp [alpha, beta] at *
    nlinarith

theorem coeff_slope_lower (n : ℕ) :
    1 + (19 / 10 : ℝ) * (n : ℝ) ≤ (coeff n).slope := by
  induction n with
  | zero => norm_num [coeff]
  | succ n ih =>
      have hg := slopeUpdate_gain (coeff n).slope
      rw [← coeff_slope_succ] at hg
      norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_succ]
      linarith

theorem slopeUpdate_active {c : ℝ}
    (h : 0 ≤ 1 - beta * (1 + (1 + alpha) * c)) :
    slopeUpdate c = c + (2 - beta) - epsilon * c := by
  rw [slopeUpdate, max_eq_right h]
  unfold epsilon
  ring

theorem coeff_slope_early (n : ℕ) (hn : n ≤ 53) :
    (coeff n).slope ≤ 1 + (2 - beta) * (n : ℝ) := by
  revert hn
  induction n with
  | zero =>
      intro _
      norm_num [coeff]
  | succ n ih =>
      intro hn
      have hn52 : n ≤ 52 := by omega
      have hp := ih (by omega)
      have hnR : (n : ℝ) ≤ 52 := by exact_mod_cast hn52
      have hc := coeff_slope_nonneg n
      have ha : 0 ≤ 1 - beta * (1 + (1 + alpha) * (coeff n).slope) := by
        dsimp [alpha, beta] at *
        nlinarith
      rw [coeff_slope_succ, slopeUpdate_active ha]
      norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_succ]
      dsimp [alpha, beta, epsilon] at *
      nlinarith

theorem coeff_slope_early_active (n : ℕ) (hn : n ≤ 52) :
    0 ≤ 1 - beta * (1 + (1 + alpha) * (coeff n).slope) := by
  have hp := coeff_slope_early n (by omega)
  have hnR : (n : ℝ) ≤ 52 := by exact_mod_cast hn
  dsimp [alpha, beta] at *
  nlinarith

theorem coeff_slope_early_refined (n : ℕ) (hn : n ≤ 53) :
    (coeff n).slope ≤
      1 + (2 - beta) * (n : ℝ) -
        epsilon * ((19 / 20 : ℝ) * (n : ℝ) ^ 2 + (1 / 20 : ℝ) * (n : ℝ)) := by
  revert hn
  induction n with
  | zero =>
      intro _
      norm_num [coeff]
  | succ n ih =>
      intro hn
      have hp := ih (by omega)
      have hl := coeff_slope_lower n
      have ha := coeff_slope_early_active n (by omega)
      rw [coeff_slope_succ, slopeUpdate_active ha]
      norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_succ]
      dsimp [alpha, beta, epsilon] at *
      nlinarith

theorem coeff_slope_53_lt : (coeff 53).slope < 209 / 2 := by
  apply lt_of_le_of_lt (coeff_slope_early_refined 53 (by norm_num))
  norm_num [alpha, beta, epsilon]

theorem coeff_slope_54_le : (coeff 54).slope ≤ 100000 / 937 := by
  have h53 := coeff_slope_53_lt
  have ha : 0 ≤ 1 - beta * (1 + (1 + alpha) * (coeff 53).slope) := by
    dsimp [alpha, beta] at *
    nlinarith
  change (coeff (53 + 1)).slope ≤ 100000 / 937
  rw [coeff_slope_succ, slopeUpdate, max_eq_right ha]
  dsimp [alpha, beta] at *
  nlinarith

noncomputable def slopeEnvelope (n : ℕ) : ℝ :=
  (1 + alpha) ^ n * ((100000 / 937 : ℝ) + 50000 / 431) - 50000 / 431

theorem slopeEnvelope_zero : slopeEnvelope 0 = 100000 / 937 := by
  norm_num [slopeEnvelope]

theorem slopeEnvelope_succ (n : ℕ) :
    slopeEnvelope (n + 1) = (1 + alpha) * slopeEnvelope n + 1 := by
  unfold slopeEnvelope
  rw [pow_succ]
  dsimp [alpha]
  ring

theorem slopeEnvelope_ge (n : ℕ) : (100000 / 937 : ℝ) ≤ slopeEnvelope n := by
  induction n with
  | zero =>
      simpa only [slopeEnvelope_zero] using (le_refl (100000 / 937 : ℝ))
  | succ n ih =>
      rw [slopeEnvelope_succ]
      dsimp [alpha]
      nlinarith

theorem slopeUpdate_le_envelope {c T : ℝ}
    (hc : c ≤ T) (hT : (100000 / 937 : ℝ) ≤ T) :
    slopeUpdate c ≤ (1 + alpha) * T + 1 := by
  by_cases h : 0 ≤ 1 - beta * (1 + (1 + alpha) * c)
  · rw [slopeUpdate, max_eq_right h]
    dsimp [alpha, beta] at *
    nlinarith
  · have h' : 1 - beta * (1 + (1 + alpha) * c) ≤ 0 := by linarith
    rw [slopeUpdate, max_eq_left h']
    dsimp [alpha, beta] at *
    nlinarith

theorem coeff_slope_envelope (n : ℕ) :
    (coeff (54 + n)).slope ≤ slopeEnvelope n := by
  induction n with
  | zero => simpa only [Nat.add_zero, slopeEnvelope_zero] using coeff_slope_54_le
  | succ n ih =>
      change (coeff ((54 + n) + 1)).slope ≤ slopeEnvelope (n + 1)
      rw [coeff_slope_succ, slopeEnvelope_succ]
      exact slopeUpdate_le_envelope ih (slopeEnvelope_ge n)

theorem coeff_slope_104_lt : (coeff 104).slope < 227 := by
  have hp : (1 + alpha) ^ 50 < (192 / 125 : ℝ) := by
    norm_num [alpha]
  have hn :
      (192 / 125 : ℝ) * ((100000 / 937 : ℝ) + 50000 / 431) -
        50000 / 431 < 227 := by
    norm_num
  have he := coeff_slope_envelope 50
  change (coeff 104).slope ≤ slopeEnvelope 50 at he
  calc
    (coeff 104).slope ≤ slopeEnvelope 50 := he
    _ < (192 / 125 : ℝ) * ((100000 / 937 : ℝ) + 50000 / 431) -
        50000 / 431 := by
      unfold slopeEnvelope
      exact sub_lt_sub_right (mul_lt_mul_of_pos_right hp (by norm_num)) _
    _ < 227 := hn

end StrictBoundedRuns.SlotKernel

namespace StrictBoundedRuns


theorem wordClock_append (u v : List Letter) :
    wordClock (u ++ v) = wordClock u + wordClock v := by
  induction u with
  | nil => simp [wordClock]
  | cons a u ih =>
      simp only [List.cons_append, wordClock, ih]
      omega

theorem wordClock_repeat (n : ℕ) (a : Letter) :
    wordClock (repeatWord n a) = bitClock a * n := by
  induction n with
  | zero => simp [repeatWord, wordClock]
  | succ n ih =>
      simp only [repeatWord, wordClock, ih, Nat.mul_succ]
      omega

theorem walk_append (u v : List Letter) (x : ℕ) :
    walk (u ++ v) x = walk v (walk u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
      exact ih (step a x)

theorem follows_append (u v : List Letter) (x : ℕ) :
    Follows (u ++ v) x ↔ Follows u x ∧ Follows v (walk u x) := by
  induction u generalizing x with
  | nil => simp [Follows, walk]
  | cons a u ih =>
      simp [Follows, walk, ih, and_assoc]

theorem successful_prefix {u v : List Letter} {x : ℕ}
    (h : Successful (u ++ v) x) : Successful u x := by
  exact ⟨h.1, ((follows_append u v x).mp h.2).1⟩

theorem successful_suffix {u v : List Letter} {x : ℕ}
    (h : Successful (u ++ v) x) : Successful v (walk u x) := by
  exact ⟨successful_endpoint u x (successful_prefix h),
    ((follows_append u v x).mp h.2).2⟩

theorem repeatWord_ne_nil {n : ℕ} {a : Letter} (hn : 0 < n) :
    repeatWord n a ≠ [] := by
  cases n with
  | zero => omega
  | succ n => simp [repeatWord]

theorem nonempty_run_input (a : Letter) (n x : ℕ)
    (hn : 0 < n) (h : Successful (repeatWord n a) x) : 809 ≤ x := by
  cases n with
  | zero => omega
  | succ n => exact successful_input_lower_bound h

def capOffset : Letter → ℝ
  | .A => -(31 / 8)
  | .B => 7 / 4

theorem actual_capacity_of_power (a : Letter) (n x k : ℕ)
    (hn : 0 < n) (h : Successful (repeatWord n a) x)
    (hp : (2 : ℤ) ^ (bitClock a * n + k) ≤ center a (x : ℤ)) :
    ((bitClock a * n : ℕ) : ℝ) ≤
      height (x : ℝ) + capOffset a + (11 - (k : ℝ)) := by
  have hx : (809 : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast nonempty_run_input a n x hn h
  cases a with
  | A =>
      change (2 : ℤ) ^ (11 * n + k) ≤ 139 * (x : ℤ) + 189 at hp
      have hpR : (2 : ℝ) ^ (11 * n + k) ≤ 139 * (x : ℝ) + 189 := by
        exact_mod_cast hp
      have hc := capacityA hx hpR
      change ((11 * n : ℕ) : ℝ) ≤
        height (x : ℝ) + -(31 / 8) + (11 - (k : ℝ))
      linarith only [hc]
  | B =>
      change (2 : ℤ) ^ (16 * n + k) ≤ 6487 * (x : ℤ) - 5103 at hp
      have hpR : (2 : ℝ) ^ (16 * n + k) ≤ 6487 * (x : ℝ) - 5103 := by
        exact_mod_cast hp
      have hc := capacityB hx hpR
      change ((16 * n : ℕ) : ℝ) ≤
        height (x : ℝ) + 7 / 4 + (11 - (k : ℝ))
      linarith only [hc]

theorem actual_nonterminal_capacity (a b : Letter) (n x : ℕ)
    (hn : 0 < n) (h : Successful (repeatWord n a) x)
    (hab : a ≠ b) (hg : Guard b (walk (repeatWord n a) x)) :
    ((bitClock a * n : ℕ) : ℝ) ≤ height (x : ℝ) + capOffset a := by
  have hc := actual_capacity_of_power a n x 11 hn h
    (nonterminal_run_power_bound a b n x h hab hg)
  simpa only [Nat.cast_ofNat, sub_self, add_zero] using hc

theorem actual_terminal_capacity (a : Letter) (n x : ℕ)
    (hn : 0 < n) (h : Successful (repeatWord n a) x) :
    ((bitClock a * n : ℕ) : ℝ) ≤ height (x : ℝ) + capOffset a + 10 := by
  have hc := actual_capacity_of_power a n x 1 hn h
    (terminal_run_power_bound a n x h)
  simpa only [Nat.cast_one, show (11 : ℝ) - 1 = 10 by norm_num] using hc

theorem actual_A_integer_capacity (n x : ℕ)
    (h : Successful (repeatWord n .A) x)
    (hg : Guard .B (walk (repeatWord n .A) x)) :
    2 ^ (8 * (11 * n) + 31) * 139 ^ 8 < (139 * x + 189) ^ 8 := by
  have hp := nonterminal_run_power_bound .A .B n x h
    (by intro he; cases he) hg
  change (2 : ℤ) ^ (11 * n + 11) ≤ 139 * (x : ℤ) + 189 at hp
  have hpN : (2 : ℕ) ^ (11 * n + 11) ≤ 139 * x + 189 := by
    exact_mod_cast hp
  exact A_integer_capacity hpN

theorem actual_B_integer_capacity (n x : ℕ)
    (h : Successful (repeatWord n .B) x)
    (hg : Guard .A (walk (repeatWord n .B) x)) :
    2 ^ (4 * (16 * n)) * 6487 ^ 4 <
      2 ^ 7 * (6487 * x - 5103) ^ 4 := by
  have hp := nonterminal_run_power_bound .B .A n x h
    (by intro he; cases he) hg
  change (2 : ℤ) ^ (16 * n + 11) ≤ 6487 * (x : ℤ) - 5103 at hp
  have hx := native_ge_nine h.1
  have hsub : 5103 ≤ 6487 * x := by omega
  have hcast : ((6487 * x - 5103 : ℕ) : ℤ) = 6487 * (x : ℤ) - 5103 := by
    rw [Nat.cast_sub hsub]
    push_cast; ring
  have hpZ : (2 : ℤ) ^ (16 * n + 11) ≤ ((6487 * x - 5103 : ℕ) : ℤ) := by
    rw [hcast]
    exact hp
  have hpN : (2 : ℕ) ^ (16 * n + 11) ≤ 6487 * x - 5103 := by
    exact_mod_cast hpZ
  exact B_integer_capacity hpN

theorem actual_nonterminal_allows (a b : Letter) (n x : ℕ)
    (hn : 0 < n) (h : Successful (repeatWord n a) x)
    (hab : a ≠ b) (hg : Guard b (walk (repeatWord n a) x)) :
    SlotKernel.Allows a
      (height (x : ℝ)) ((bitClock a * n : ℕ) : ℝ)
      (height (walk (repeatWord n a) x : ℝ)) := by
  have hc := actual_nonterminal_capacity a b n x hn h hab hg
  have hm := actual_run_height n a x h.2
  have ht : 0 ≤ ((bitClock a * n : ℕ) : ℝ) := by positivity
  cases a with
  | A =>
      refine ⟨ht, ?_, ?_⟩
      · simpa only [capOffset, sub_eq_add_neg] using hc
      · change height (walk (repeatWord n .A) x : ℝ) ≤
          height (x : ℝ) + alpha * ((11 * n : ℕ) : ℝ)
        change height (walk (repeatWord n .A) x : ℝ) - height (x : ℝ) ≤
          alpha * ((11 * n : ℕ) : ℝ) at hm
        linarith only [hm]
  | B =>
      refine ⟨ht, ?_, ?_⟩
      · exact hc
      · change height (walk (repeatWord n .B) x : ℝ) ≤
          height (x : ℝ) - beta * ((16 * n : ℕ) : ℝ)
        change height (walk (repeatWord n .B) x : ℝ) - height (x : ℝ) ≤
          -beta * ((16 * n : ℕ) : ℝ) at hm
        linarith only [hm]

theorem actual_final_run_capped (a : Letter) (n x : ℕ)
    (hn : 0 < n) (h : Successful (repeatWord n a) x) :
    ∃ c z : ℝ,
      0 ≤ c ∧
      c ≤ ((bitClock a * n : ℕ) : ℝ) ∧
      ((bitClock a * n : ℕ) : ℝ) ≤ c + 10 ∧
      SlotKernel.Allows a (height (x : ℝ)) c z ∧
      31 / 8 ≤ z := by
  have hx : (809 : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast nonempty_run_input a n x hn h
  have hh : (31 / 8 : ℝ) ≤ height (x : ℝ) :=
    (terminal_height_gt (by linarith : (27 : ℝ) ≤ (x : ℝ))).le
  have hyN := successful_terminal_lower_bound
    (repeatWord n a) x h (repeatWord_ne_nil hn)
  have hy : (27 : ℝ) ≤ (walk (repeatWord n a) x : ℝ) := by
    exact_mod_cast hyN
  have ht : 0 ≤ ((bitClock a * n : ℕ) : ℝ) := by positivity
  have hc := actual_terminal_capacity a n x hn h
  cases a with
  | A =>
      have hcA : ((11 * n : ℕ) : ℝ) ≤ height (x : ℝ) - 31 / 8 + 10 := by
        simpa only [capOffset, bitClock, sub_eq_add_neg] using hc
      obtain ⟨c, hc0, hct, hten, hallow, hz⟩ :=
        SlotKernel.cap_final_A ht hh hcA
      exact ⟨c, height (x : ℝ) + SlotKernel.alpha * c,
        hc0, hct, hten, hallow, hz⟩
  | B =>
      have hcB : ((16 * n : ℕ) : ℝ) ≤ height (x : ℝ) + 7 / 4 + 10 := hc
      have hm := actual_run_height n Letter.B x h.2
      change height (walk (repeatWord n .B) x : ℝ) - height (x : ℝ) ≤
        -beta * ((16 * n : ℕ) : ℝ) at hm
      have hmB : height (walk (repeatWord n .B) x : ℝ) ≤
          height (x : ℝ) - SlotKernel.beta * ((16 * n : ℕ) : ℝ) := by
        change height (walk (repeatWord n .B) x : ℝ) ≤
          height (x : ℝ) - beta * ((16 * n : ℕ) : ℝ)
        linarith only [hm]
      obtain ⟨c, hc0, hct, hten, hallow⟩ :=
        SlotKernel.cap_final_B ht hh hcB hmB
      exact ⟨c, height (walk (repeatWord n .B) x : ℝ),
        hc0, hct, hten, hallow, (terminal_height_gt hy).le⟩

def WordSlotCertificate (w : List Letter) (x : ℕ) : Prop :=
  ∃ k z : ℝ,
    SlotKernel.Trace (SlotKernel.pattern 104) (height (x : ℝ)) k z ∧
      (wordClock w : ℝ) ≤ k + 10

theorem bound227_of_wordSlotCertificate {w : List Letter} {x : ℕ}
    (h : Successful w x) (hne : w ≠ [])
    (hcert : WordSlotCertificate w x) :
    (wordClock w : ℝ) < 227 * logTwo (x : ℝ) := by
  have hxN : 809 ≤ x := by
    cases w with
    | nil => exact False.elim (hne rfl)
    | cons a w => exact successful_input_lower_bound h
  have hx : (809 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxN
  obtain ⟨k, z, ht, hk⟩ := hcert
  have hheight : height (x : ℝ) ≤ logTwo (x : ℝ) + 1 := by
    have hh := height_lt_one_add_logTwo hx
    linarith only [hh]
  have hlog : 0 ≤ logTwo (x : ℝ) := by
    unfold logTwo
    exact (div_pos (Real.log_pos (by linarith)) log_two_pos).le
  exact SlotKernel.final_from_slots ht hk hheight hlog
    SlotKernel.coeff_slope_104_lt

def RunBoundary (a : Letter) (v : List Letter) : Prop :=
  v = [] ∨ ∃ b u, v = b :: u ∧ a ≠ b

theorem first_run_decomposition (a : Letter) (w : List Letter) :
    ∃ n v,
      0 < n ∧
      a :: w = repeatWord n a ++ v ∧
      v.length < (a :: w).length ∧
      RunBoundary a v := by
  induction w with
  | nil =>
      refine ⟨1, [], Nat.succ_pos 0, rfl, ?_, Or.inl rfl⟩
      simp
  | cons b w ih =>
      by_cases hab : a = b
      · subst b
        obtain ⟨n, v, _, he, hlen, hv⟩ := ih
        refine ⟨n + 1, v, Nat.succ_pos n, ?_, ?_, hv⟩
        · exact congrArg (List.cons a) he
        · exact lt_trans hlen (by simp)
      · refine ⟨1, b :: w, Nat.succ_pos 0, rfl, ?_,
          Or.inr ⟨b, w, rfl, hab⟩⟩
        simp

theorem aRunsFrom_true_repeatA_append (n : ℕ) (v : List Letter) :
    aRunsFrom true (repeatWord n .A ++ v) = aRunsFrom true v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change
        0 + aRunsFrom true (repeatWord n .A ++ v) = aRunsFrom true v
      exact (Nat.zero_add _).trans ih

theorem aRunsFrom_true_of_boundary {v : List Letter}
    (hv : RunBoundary .A v) :
    aRunsFrom true v = aRuns v := by
  rcases hv with rfl | ⟨b, u, rfl, hab⟩
  · rfl
  · cases b with
    | A => exact False.elim (hab rfl)
    | B => rfl

theorem aRuns_repeatA_boundary (n : ℕ) (v : List Letter)
    (hn : 0 < n) (hv : RunBoundary .A v) :
    aRuns (repeatWord n .A ++ v) = 1 + aRuns v := by
  cases n with
  | zero => omega
  | succ n =>
      change
        1 + aRunsFrom true (repeatWord n .A ++ v) = 1 + aRuns v
      rw [aRunsFrom_true_repeatA_append, aRunsFrom_true_of_boundary hv]

theorem aRuns_repeatB_append (n : ℕ) (v : List Letter) :
    aRuns (repeatWord n .B ++ v) = aRuns v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change aRuns (repeatWord n .B ++ v) = aRuns v
      exact ih

def phaseSlots : Letter → ℕ → List Letter
  | .A, 0 => []
  | .A, r + 1 => .A :: SlotKernel.pattern r
  | .B, r => SlotKernel.pattern r

theorem phaseSlots_B (r : ℕ) :
    phaseSlots .B r = .B :: phaseSlots .A r := by
  cases r <;> rfl

theorem trace_after_final_run (a : Letter) (n x : ℕ)
    (s : List Letter)
    (hn : 0 < n)
    (h : Successful (repeatWord n a) x) :
    ∃ k z : ℝ,
      SlotKernel.Trace (a :: s) (height (x : ℝ)) k z ∧
      (wordClock (repeatWord n a) : ℝ) ≤ k + 10 := by
  obtain ⟨c, z, _, _, hclock, hallow, hz⟩ :=
    actual_final_run_capped a n x hn h
  refine ⟨c, z, ?_, ?_⟩
  · simpa only [add_zero] using
      (SlotKernel.Trace.cons hallow
        (SlotKernel.zero_trace s z hz))
  · simpa only [wordClock_repeat] using hclock

theorem trace_after_nonterminal_run
    (a b : Letter) (n x : ℕ)
    (v s : List Letter) (k z : ℝ)
    (hn : 0 < n)
    (hab : a ≠ b)
    (h : Successful (repeatWord n a ++ b :: v) x)
    (ht :
      SlotKernel.Trace s
        (height (walk (repeatWord n a) x : ℝ)) k z)
    (hk : (wordClock (b :: v) : ℝ) ≤ k + 10) :
    SlotKernel.Trace (a :: s) (height (x : ℝ))
        (((bitClock a * n : ℕ) : ℝ) + k) z ∧
      (wordClock (repeatWord n a ++ b :: v) : ℝ) ≤
        (((bitClock a * n : ℕ) : ℝ) + k) + 10 := by
  have hp : Successful (repeatWord n a) x :=
    successful_prefix h
  have hs :
      Successful (b :: v) (walk (repeatWord n a) x) :=
    successful_suffix h
  have ha :=
    actual_nonterminal_allows a b n x hn hp hab hs.2.1
  refine ⟨SlotKernel.Trace.cons ha ht, ?_⟩
  rw [wordClock_append, wordClock_repeat, Nat.cast_add]
  linarith only [hk]

theorem phase_trace_of_length (m : ℕ) :
    ∀ (a : Letter) (w : List Letter) (x r : ℕ),
      (a :: w).length = m →
      Successful (a :: w) x →
      aRuns (a :: w) ≤ r →
      ∃ k z : ℝ,
        SlotKernel.Trace (phaseSlots a r) (height (x : ℝ)) k z ∧
        (wordClock (a :: w) : ℝ) ≤ k + 10 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro a w x r hlen h hruns
      obtain ⟨n, v, hn, heq, hshort, hv⟩ :=
        first_run_decomposition a w
      have hfull : Successful (repeatWord n a ++ v) x := by
        rw [← heq]
        exact h
      have hp : Successful (repeatWord n a) x :=
        successful_prefix hfull
      have hs : Successful v (walk (repeatWord n a) x) :=
        successful_suffix hfull
      have hvlt : v.length < m := by omega
      cases a with
      | A =>
          cases r with
          | zero =>
              change 1 + aRunsFrom true w ≤ 0 at hruns
              omega
          | succ r =>
              have hcount : aRuns (.A :: w) = 1 + aRuns v := by
                rw [heq]
                exact aRuns_repeatA_boundary n v hn hv
              have htail : aRuns v ≤ r := by omega
              rcases hv with rfl | ⟨b, u, rfl, hab⟩
              · obtain ⟨k, z, ht, hk⟩ :=
                  trace_after_final_run .A n x (SlotKernel.pattern r) hn hp
                refine ⟨k, z, ht, ?_⟩
                rw [heq, List.append_nil]
                exact hk
              · cases b with
                | A => exact False.elim (hab rfl)
                | B =>
                    obtain ⟨k, z, ht, hk⟩ :=
                      ih (Letter.B :: u).length hvlt .B u
                        (walk (repeatWord n .A) x) r rfl hs htail
                    obtain ⟨ht', hk'⟩ :=
                      trace_after_nonterminal_run .A .B n x u
                        (phaseSlots .B r) k z hn hab hfull ht hk
                    refine ⟨((bitClock .A * n : ℕ) : ℝ) + k, z, ht', ?_⟩
                    simpa only [← heq] using hk'
      | B =>
          have hcount : aRuns (.B :: w) = aRuns v := by
            rw [heq, aRuns_repeatB_append]
          have htail : aRuns v ≤ r := by omega
          rcases hv with rfl | ⟨b, u, rfl, hab⟩
          · obtain ⟨k, z, ht, hk⟩ :=
              trace_after_final_run .B n x (phaseSlots .A r) hn hp
            refine ⟨k, z, ?_, ?_⟩
            · rw [phaseSlots_B]
              exact ht
            · rw [heq, List.append_nil]
              exact hk
          · cases b with
            | A =>
                obtain ⟨k, z, ht, hk⟩ :=
                  ih (Letter.A :: u).length hvlt .A u
                    (walk (repeatWord n .B) x) r rfl hs htail
                obtain ⟨ht', hk'⟩ :=
                  trace_after_nonterminal_run .B .A n x u
                    (phaseSlots .A r) k z hn hab hfull ht hk
                refine ⟨((bitClock .B * n : ℕ) : ℝ) + k, z, ?_, ?_⟩
                · rw [phaseSlots_B]
                  exact ht'
                · simpa only [← heq] using hk'
            | B => exact False.elim (hab rfl)

theorem wordSlotCertificate_of_runs {w : List Letter} {x : ℕ}
    (h : Successful w x) (hne : w ≠ [])
    (hruns : aRuns w ≤ 104) :
    WordSlotCertificate w x := by
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons a w =>
      obtain ⟨k, z, ht, hk⟩ :=
        phase_trace_of_length (a :: w).length a w x 104 rfl h hruns
      cases a with
      | A =>
          have hxN : 809 ≤ x := successful_input_lower_bound h
          have hx : (809 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxN
          have hh : (31 / 8 : ℝ) ≤ height (x : ℝ) :=
            (terminal_height_gt (by linarith : (27 : ℝ) ≤ (x : ℝ))).le
          have hzero :=
            SlotKernel.allows_zero .B (height (x : ℝ)) hh
          refine ⟨k, z, ?_, hk⟩
          change SlotKernel.Trace (phaseSlots .B 104)
            (height (x : ℝ)) k z
          rw [phaseSlots_B]
          simpa only [zero_add] using (SlotKernel.Trace.cons hzero ht)
      | B =>
          exact ⟨k, z, ht, hk⟩

theorem bound227_of_runs {w : List Letter} {x : ℕ}
    (h : Successful w x) (hne : w ≠ [])
    (hruns : aRuns w ≤ 104) :
    (wordClock w : ℝ) < 227 * logTwo (x : ℝ) := by
  exact bound227_of_wordSlotCertificate h hne
    (wordSlotCertificate_of_runs h hne hruns)

theorem guard_deterministic {a b : Letter} {x : ℕ}
    (ha : Guard a x) (hb : Guard b x) : a = b := by
  have hclock : bitClock a = bitClock b :=
    ((guard_iff_padic a x).mp ha).symm.trans
      ((guard_iff_padic b x).mp hb)
  cases a <;> cases b
  · rfl
  · norm_num [bitClock] at hclock
  · norm_num [bitClock] at hclock
  · rfl

theorem successful_prefix_of_isPrefix
    {u v : List Letter} {x : ℕ}
    (hp : List.IsPrefix u v)
    (hv : Successful v x) : Successful u x := by
  rcases hp with ⟨t, rfl⟩
  exact successful_prefix hv

theorem follows_prefix_comparable :
    ∀ (u v : List Letter) (x : ℕ),
      Follows u x → Follows v x →
        List.IsPrefix u v ∨ List.IsPrefix v u := by
  intro u
  induction u with
  | nil =>
      intro v _ _ _
      exact Or.inl ⟨v, rfl⟩
  | cons a u ih =>
      intro v x hu hv
      cases v with
      | nil =>
          exact Or.inr ⟨a :: u, rfl⟩
      | cons b v =>
          have hab : a = b := guard_deterministic hu.1 hv.1
          subst b
          rcases ih v (step a x) hu.2 hv.2 with hp | hp
          · left
            rcases hp with ⟨t, ht⟩
            exact ⟨t, congrArg (List.cons a) ht⟩
          · right
            rcases hp with ⟨t, ht⟩
            exact ⟨t, congrArg (List.cons a) ht⟩

theorem successful_prefix_comparable
    {u v : List Letter} {x : ℕ}
    (hu : Successful u x) (hv : Successful v x) :
    List.IsPrefix u v ∨ List.IsPrefix v u := by
  exact follows_prefix_comparable u v x hu.2 hv.2

theorem wordClock_length_bounds (w : List Letter) :
    11 * w.length ≤ wordClock w ∧
      wordClock w ≤ 16 * w.length := by
  induction w with
  | nil =>
      norm_num [wordClock]
  | cons a w ih =>
      rcases ih with ⟨hlo, hhi⟩
      cases a <;>
        simp only [wordClock, bitClock, List.length_cons] <;>
        constructor <;> omega

theorem length_le_wordClock (w : List Letter) :
    w.length ≤ wordClock w := by
  have h := (wordClock_length_bounds w).1
  omega

theorem wordClock_pos {w : List Letter} (hw : w ≠ []) :
    0 < wordClock w := by
  cases w with
  | nil =>
      exact False.elim (hw rfl)
  | cons a w =>
      have hlo := (wordClock_length_bounds (a :: w)).1
      simp only [List.length_cons] at hlo
      omega

/-- The supremum of the clocks of all successful finite words from x. -/
def tau (x : ℕ) : ℕ∞ :=
  ⨆ (w : List Letter), ⨆ (_h : Successful w x), (wordClock w : ℕ∞)

theorem wordClock_le_tau {w : List Letter} {x : ℕ}
    (hw : Successful w x) :
    (wordClock w : ℕ∞) ≤ tau x := by
  unfold tau
  exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)

theorem tau_le_nat_iff (x N : ℕ) :
    tau x ≤ (N : ℕ∞) ↔
      ∀ w, Successful w x → wordClock w ≤ N := by
  constructor
  · intro h w hw
    exact WithTop.coe_le_coe.mp (le_trans (wordClock_le_tau hw) h)
  · intro h
    unfold tau
    refine iSup_le fun w => ?_
    refine iSup_le fun hw => ?_
    exact WithTop.coe_le_coe.mpr (h w hw)

theorem tau_le_floor_iff (x : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    tau x ≤ (Nat.floor b : ℕ∞) ↔
      ∀ w, Successful w x → (wordClock w : ℝ) ≤ b := by
  rw [tau_le_nat_iff]
  constructor
  · intro h w hw
    exact (Nat.le_floor_iff hb).mp (h w hw)
  · intro h w hw
    exact (Nat.le_floor_iff hb).mpr (h w hw)

theorem logTwo_pos_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    0 < logTwo (x : ℝ) := by
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast hx
  have hmono :=
    logTwo_mono (by norm_num : (0 : ℝ) < 2) hxR
  rw [logTwo_two] at hmono
  linarith

/-- A uniform positive exponent bounds every nonempty successful word. -/
def HStar : Prop :=
  ∃ θ : ℝ, 0 < θ ∧
    ∀ (w : List Letter) (x : ℕ),
      w ≠ [] → Successful w x →
        (wordClock w : ℝ) ≤ logTwo (x : ℝ) / θ

/-- The floor expresses a real upper bound on the extended natural clock. -/
def TauLogBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ x : ℕ, Native x → 2 ≤ x →
      tau x ≤ (Nat.floor (C * logTwo (x : ℝ)) : ℕ∞)

theorem hStar_iff_tauLogBound :
    HStar ↔ TauLogBound := by
  constructor
  · rintro ⟨θ, hθ, hbound⟩
    refine ⟨θ⁻¹, inv_pos.mpr hθ, ?_⟩
    intro x _hx hx2
    have hb : 0 ≤ θ⁻¹ * logTwo (x : ℝ) :=
      mul_nonneg (inv_pos.mpr hθ).le
        (logTwo_pos_of_two_le hx2).le
    apply (tau_le_floor_iff x hb).mpr
    intro w hw
    by_cases hnil : w = []
    · subst w
      simpa only [wordClock, Nat.cast_zero] using hb
    · have hclock := hbound w x hnil hw
      simpa only [div_eq_mul_inv, mul_comm] using hclock
  · rintro ⟨C, hC, hbound⟩
    refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
    intro w x _hne hw
    have hx2 : 2 ≤ x :=
      le_trans (by norm_num : (2 : ℕ) ≤ 9)
        (native_ge_nine hw.1)
    have hb : 0 ≤ C * logTwo (x : ℝ) :=
      mul_nonneg hC.le (logTwo_pos_of_two_le hx2).le
    have hclock : (wordClock w : ℝ) ≤ C * logTwo (x : ℝ) :=
      (tau_le_floor_iff x hb).mp
        (hbound x hw.1 hx2) w hw
    simpa only [div_eq_mul_inv, inv_inv, mul_comm] using hclock

theorem tau_lt_top_of_hStar (hH : HStar) {x : ℕ}
    (hx : Native x) :
    tau x < ⊤ := by
  rcases hStar_iff_tauLogBound.mp hH with ⟨C, _hC, hbound⟩
  have hx2 : 2 ≤ x :=
    le_trans (by norm_num : (2 : ℕ) ≤ 9)
      (native_ge_nine hx)
  have hfinite :
      (Nat.floor (C * logTwo (x : ℝ)) : ℕ∞) < ⊤ := by
    simp
  exact lt_of_le_of_lt (hbound x hx hx2) hfinite

theorem tau_eq_top_iff_forall_length (x : ℕ) :
    tau x = ⊤ ↔
      ∀ n : ℕ, ∃ w : List Letter, Successful w x ∧ w.length = n := by
  classical
  constructor
  · intro htop n
    by_contra hnone
    have hbound : tau x ≤ ((16 * n : ℕ) : ℕ∞) := by
      apply (tau_le_nat_iff x (16 * n)).2
      intro w hw
      have hlen : w.length < n := by
        by_contra hlarge
        have hnle : n ≤ w.length := by omega
        apply hnone
        exact ⟨w.take n,
          successful_prefix_of_isPrefix (List.take_prefix n w) hw,
          List.length_take_of_le hnle⟩
      have hclock := (wordClock_length_bounds w).2
      omega
    have hfinite : ((16 * n : ℕ) : ℕ∞) < ⊤ := ENat.coe_lt_top (16 * n)
    have htop_le : (⊤ : ℕ∞) ≤ ((16 * n : ℕ) : ℕ∞) := by
      simpa only [htop] using hbound
    exact (not_le_of_gt hfinite) htop_le
  · intro hlengths
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    obtain ⟨w, hw, hlen⟩ := hlengths n
    have hclock : n ≤ wordClock w := by
      have hlength := length_le_wordClock w
      omega
    have hcast : (n : ℕ∞) ≤ (wordClock w : ℕ∞) := by
      exact_mod_cast hclock
    exact le_trans hcast (wordClock_le_tau hw)

theorem no_infinite_itinerary_of_hStar
    (hH : HStar) {x : ℕ} (hx : Native x) :
    ¬ (∀ n : ℕ, ∃ w : List Letter,
      Successful w x ∧ w.length = n) := by
  intro hlengths
  exact (ne_of_lt (tau_lt_top_of_hStar hH hx))
    ((tau_eq_top_iff_forall_length x).2 hlengths)

def repeatBlock (w : List Letter) : ℕ → List Letter
  | 0 => []
  | n + 1 => w ++ repeatBlock w n

theorem wordClock_repeatBlock (w : List Letter) (n : ℕ) :
    wordClock (repeatBlock w n) = n * wordClock w := by
  induction n with
  | zero =>
      simp [repeatBlock, wordClock]
  | succ n ih =>
      change wordClock (w ++ repeatBlock w n) =
        (n + 1) * wordClock w
      rw [wordClock_append, ih, Nat.succ_mul]
      omega

theorem successful_repeatBlock_of_cycle
    {w : List Letter} {x : ℕ}
    (hw : Successful w x) (hclose : walk w x = x) (n : ℕ) :
    Successful (repeatBlock w n) x := by
  induction n with
  | zero =>
      exact ⟨hw.1, trivial⟩
  | succ n ih =>
      refine ⟨hw.1, ?_⟩
      change Follows (w ++ repeatBlock w n) x
      apply (follows_append w (repeatBlock w n) x).2
      refine ⟨hw.2, ?_⟩
      rw [hclose]
      exact ih.2

theorem tau_eq_top_of_cycle
    {w : List Letter} {x : ℕ}
    (hw : Successful w x) (hne : w ≠ [])
    (hclose : walk w x = x) :
    tau x = ⊤ := by
  apply ENat.eq_top_iff_forall_ge.mpr
  intro n
  have hpositive : 0 < wordClock w := wordClock_pos hne
  have hone : 1 ≤ wordClock w := by omega
  have hclock : n ≤ wordClock (repeatBlock w n) := by
    rw [wordClock_repeatBlock]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hone
  have hcast :
      (n : ℕ∞) ≤ (wordClock (repeatBlock w n) : ℕ∞) := by
    exact_mod_cast hclock
  exact le_trans hcast
    (wordClock_le_tau (successful_repeatBlock_of_cycle hw hclose n))

theorem no_cycle_of_tau_lt_top
    {x : ℕ} (hfinite : tau x < ⊤)
    {w : List Letter} (hw : Successful w x) (hne : w ≠ []) :
    walk w x ≠ x := by
  intro hclose
  exact (ne_of_lt hfinite) (tau_eq_top_of_cycle hw hne hclose)

theorem no_cycle_of_hStar
    (hH : HStar) {w : List Letter} {x : ℕ}
    (hw : Successful w x) (hne : w ≠ []) :
    walk w x ≠ x := by
  exact no_cycle_of_tau_lt_top
    (tau_lt_top_of_hStar hH hw.1) hw hne

theorem hStar_no_native_cycle (hH : HStar) :
    ¬ ∃ (w : List Letter) (x : ℕ),
      w ≠ [] ∧ Successful w x ∧ walk w x = x := by
  rintro ⟨_, _, hne, hw, hclose⟩
  exact (no_cycle_of_hStar hH hw hne) hclose

theorem successful_cylinder_modEq
    {w : List Letter} {x y : ℕ}
    (hx : Successful w x) (hy : Successful w y) :
    Nat.ModEq (10 * 2 ^ wordClock w) x y := by
  induction w generalizing x y with
  | nil =>
      change x % 10 = y % 10
      exact Eq.trans hx.1 (Eq.symm hy.1)
  | cons a w ih =>
      have ht := ih (x := step a x) (y := step a y)
        (successful_tail hx) (successful_tail hy)
      have hm := Nat.ModEq.mul_left' (2 ^ bitClock a) ht
      rw [step_equation a x hx.2.1, step_equation a y hy.2.1] at hm
      have h23 : Nat.Coprime 2 3 := by norm_num
      have h103 : Nat.Coprime 10 3 := by norm_num
      have hc : Nat.Coprime
          (2 ^ bitClock a * (10 * 2 ^ wordClock w)) 3 :=
        (h23.pow_left (bitClock a)).mul_left
          (h103.mul_left (h23.pow_left (wordClock w)))
      have hd := Nat.ModEq.cancel_left_of_coprime
        (hc.pow_right (ternaryClock a))
        (Nat.ModEq.add_right_cancel' (offset a) hm)
      have hmod :
          2 ^ bitClock a * (10 * 2 ^ wordClock w) =
            10 * 2 ^ wordClock (a :: w) := by
        simp only [wordClock, pow_add]
        ring
      rw [hmod] at hd
      exact hd

theorem successful_eq_of_lt_cylinder
    {w : List Letter} {x y : ℕ}
    (hx : Successful w x) (hy : Successful w y)
    (hxm : x < 10 * 2 ^ wordClock w)
    (hym : y < 10 * 2 ^ wordClock w) : x = y := by
  exact (successful_cylinder_modEq hx hy).eq_of_lt_of_lt hxm hym

theorem successful_eq_of_le_of_cylinder_gt
    {w : List Letter} {x y N : ℕ}
    (hx : Successful w x) (hy : Successful w y)
    (hxN : x ≤ N) (hyN : y ≤ N)
    (hmod : N < 10 * 2 ^ wordClock w) : x = y := by
  exact successful_eq_of_lt_cylinder hx hy
    (lt_of_le_of_lt hxN hmod) (lt_of_le_of_lt hyN hmod)

theorem successful_cylinder_card_le_one
    {w : List Letter} {N : ℕ} {s : Finset ℕ}
    (hmod : N < 10 * 2 ^ wordClock w)
    (hs : ∀ x ∈ s, x ≤ N ∧ Successful w x) :
    s.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact successful_eq_of_le_of_cylinder_gt
    (hs x hx).2 (hs y hy).2 (hs x hx).1 (hs y hy).1 hmod

theorem guarded_step_predecessor_unique
    {a b : Letter} {x y : ℕ}
    (hx : Guard a x) (hy : Guard b y)
    (hxy : step a x = step b y) :
    a = b ∧ x = y := by
  have hx' := step_equation a x hx
  have hy' := step_equation b y hy
  rw [hxy] at hx'
  cases a <;> cases b <;>
    norm_num [bitClock, ternaryClock, offset] at hx' hy' ⊢ <;>
    omega

theorem follows_reverse_unique :
    ∀ (u v : List Letter) (x y : ℕ),
      u.length = v.length →
      Follows u x →
      Follows v y →
      walk u x = walk v y →
      u = v ∧ x = y := by
  intro u
  induction u with
  | nil =>
      intro v x y hlen _ _ hxy
      cases v with
      | nil =>
          exact ⟨rfl, hxy⟩
      | cons b v =>
          simp at hlen
  | cons a u ih =>
      intro v x y hlen hu hv hxy
      cases v with
      | nil =>
          simp at hlen
      | cons b v =>
          have hlen' : u.length = v.length := by
            simp only [List.length_cons] at hlen
            omega
          rcases ih v (step a x) (step b y)
              hlen' hu.2 hv.2 hxy with ⟨huv, hstep⟩
          rcases guarded_step_predecessor_unique
              hu.1 hv.1 hstep with ⟨hab, hxy'⟩
          exact ⟨by rw [hab, huv], hxy'⟩

theorem successful_reverse_unique
    {u v : List Letter} {x y : ℕ}
    (hu : Successful u x) (hv : Successful v y)
    (hlen : u.length = v.length)
    (hxy : walk u x = walk v y) :
    u = v ∧ x = y := by
  exact follows_reverse_unique u v x y hlen hu.2 hv.2 hxy

theorem successful_walk_injOn (w : List Letter) :
    Set.InjOn (walk w) {x : ℕ | Successful w x} := by
  intro x hx y hy hxy
  exact (successful_reverse_unique hx hy rfl hxy).2

theorem successful_fixed_length_fiber_subsingleton (n z : ℕ) :
    Set.Subsingleton
      {x : ℕ | ∃ w : List Letter,
        w.length = n ∧ Successful w x ∧ walk w x = z} := by
  rintro x ⟨u, hu, hux, huz⟩ y ⟨v, hv, hvy, hvz⟩
  exact (successful_reverse_unique hux hvy
    (hu.trans hv.symm) (huz.trans hvz.symm)).2

theorem successful_fixed_length_fiber_card_le_one
    {n z : ℕ} {s : Finset ℕ}
    (hs : ∀ x ∈ s, ∃ w : List Letter,
      w.length = n ∧ Successful w x ∧ walk w x = z) :
    s.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact (successful_fixed_length_fiber_subsingleton n z)
    (hs x hx) (hs y hy)

end StrictBoundedRuns

open StrictBoundedRuns in
theorem solution
    {n z : ℕ} {s : Finset ℕ}
    (hs : ∀ x ∈ s, ∃ w : List Letter,
      w.length = n ∧ Successful w x ∧ walk w x = z) :
    s.card ≤ 1 := by
  exact StrictBoundedRuns.successful_fixed_length_fiber_card_le_one hs

end
