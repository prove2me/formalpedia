-- Prove2me | solution 1 for StrictBoundedRuns.periodicWindow_prefix_bound_guarded
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-04T19:36:10.722879+00:00
-- url     : https://prove2.me/submissions/fbf98fa5-ec93-40b2-ab17-e8d39a859714

import Mathlib
import Definitions.hex_c5.hex_c1.Def_collatzStrictBoundedRunsBudget

noncomputable section

namespace StrictBoundedRuns





def quotientFactor : Letter → ℕ
  | .A => 27
  | .B => 729








theorem guard_iff_padic (a : Letter) (x : ℕ) :
    Guard a x ↔ padicValNat 2 (81 * x + 7) = bitClock a := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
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
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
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
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp [padicValInt]

theorem three_pow_value (n : ℕ) :
    padicValInt 2 ((3 : ℤ) ^ n) = 0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValInt, Int.natAbs_pow]
  exact padicValNat.eq_zero_of_not_dvd fun h =>
    absurd (Nat.prime_two.dvd_of_dvd_pow h) (by decide)

theorem centerMultiplier_value (a : Letter) :
    padicValInt 2 (centerMultiplier a) = 0 := by
  apply padicValInt.eq_zero_of_not_dvd
  cases a <;> norm_num [centerMultiplier]

theorem scaledCenter_value (a : Letter) (x : ℕ) (hx : Native x) :
    padicValInt 2 (scaledCenter a (x : ℤ)) =
      padicValInt 2 (center a (x : ℤ)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [scaledCenter_factor,
    padicValInt.mul (ne_of_gt (centerMultiplier_pos a))
      (ne_of_gt (center_pos a x hx)),
    centerMultiplier_value, zero_add]

theorem valuation_of_transport {u v : ℤ} {t p : ℕ}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (h : (2 : ℤ) ^ t * v = (3 : ℤ) ^ p * u) :
    padicValInt 2 u = t + padicValInt 2 v := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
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
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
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
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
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
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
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
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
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
    have hfinite : ((16 * n : ℕ) : ℕ∞) < ⊤ := WithTop.coe_lt_top (16 * n)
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




theorem isClockCutoff_nil_iff (h : ℕ) :
    IsClockCutoff h [] ↔ h = 0 := by
  constructor
  · intro hh
    have hle := hh.1
    change h ≤ 0 at hle
    omega
  · rintro rfl
    exact (isClockCutoff_zero_iff []).2 rfl


theorem mem_clockCutoffWords_cons
    (h : ℕ) (a : Letter) (w : List Letter) :
    a :: w ∈ clockCutoffWords (h + 1) ↔
      w ∈ clockCutoffWords (h + 1 - bitClock a) := by
  cases a <;> simp [clockCutoffWords, bitClock]

theorem mem_clockCutoffWords_iff (h : ℕ) (w : List Letter) :
    w ∈ clockCutoffWords h ↔ IsClockCutoff h w := by
  induction h using Nat.strong_induction_on generalizing w with
  | h h ih =>
      cases h with
      | zero =>
          simp only [clockCutoffWords, Finset.mem_singleton,
            isClockCutoff_zero_iff]
      | succ h =>
          cases w with
          | nil =>
              rw [isClockCutoff_nil_iff]
              simp [clockCutoffWords]
          | cons a w =>
              rw [mem_clockCutoffWords_cons, isClockCutoff_cons_iff]
              have hlt : h + 1 - bitClock a < h + 1 := by
                cases a <;> norm_num [bitClock]
              simpa using ih (h + 1 - bitClock a) hlt (w := w)

theorem clockCutoff_clock_bounds
    {h : ℕ} {w : List Letter} (hw : IsClockCutoff h w) :
    h ≤ wordClock w ∧ wordClock w ≤ h + 15 := by
  refine ⟨hw.1, ?_⟩
  induction w generalizing h with
  | nil =>
      simp [wordClock]
  | cons a w ih =>
      have hh := (isClockCutoff_cons_iff h a w).1 hw
      have hpos := hh.1
      by_cases hsmall : h ≤ bitClock a
      · have hzero : h - bitClock a = 0 := by omega
        have hwzero : IsClockCutoff 0 w := by
          simpa only [hzero] using hh.2
        have hnil := (isClockCutoff_zero_iff w).1 hwzero
        subst w
        have hbit : bitClock a ≤ 16 := by
          cases a <;> norm_num [bitClock]
        change bitClock a + 0 ≤ h + 15
        omega
      · have htail := ih (h := h - bitClock a) hh.2
        change bitClock a + wordClock w ≤ h + 15
        omega

theorem mem_clockCutoffWords_clock_bounds
    {h : ℕ} {w : List Letter} (hw : w ∈ clockCutoffWords h) :
    h ≤ wordClock w ∧ wordClock w ≤ h + 15 :=
  clockCutoff_clock_bounds ((mem_clockCutoffWords_iff h w).1 hw)

theorem clockCutoff_eq_of_prefix
    {h : ℕ} {u v : List Letter}
    (hu : IsClockCutoff h u) (hv : IsClockCutoff h v)
    (hp : List.IsPrefix u v) : u = v := by
  by_contra hne
  have hlo := hu.1
  have hhi := hv.2 u hp hne
  omega

theorem clockCutoffWords_eq_of_prefix
    {h : ℕ} {u v : List Letter}
    (hu : u ∈ clockCutoffWords h) (hv : v ∈ clockCutoffWords h)
    (hp : List.IsPrefix u v) : u = v :=
  clockCutoff_eq_of_prefix
    ((mem_clockCutoffWords_iff h u).1 hu)
    ((mem_clockCutoffWords_iff h v).1 hv) hp

theorem clockCutoff_eq_of_common_prefix
    {h : ℕ} {u v w : List Letter}
    (hu : IsClockCutoff h u) (hv : IsClockCutoff h v)
    (hup : List.IsPrefix u w) (hvp : List.IsPrefix v w) :
    u = v := by
  rcases List.prefix_or_prefix_of_prefix hup hvp with hp | hp
  · exact clockCutoff_eq_of_prefix hu hv hp
  · exact (clockCutoff_eq_of_prefix hv hu hp).symm


theorem existsUnique_clockCutoff_prefix
    {h : ℕ} {w : List Letter} (hw : h ≤ wordClock w) :
    ∃! u : List Letter,
      u ∈ clockCutoffWords h ∧ List.IsPrefix u w := by
  rcases exists_clockCutoff_prefix hw with ⟨u, hu, hup⟩
  refine ⟨u, ⟨(mem_clockCutoffWords_iff h u).2 hu, hup⟩, ?_⟩
  rintro v ⟨hv, hvp⟩
  exact clockCutoff_eq_of_common_prefix
    ((mem_clockCutoffWords_iff h v).1 hv) hu hvp hup

theorem existsUnique_successful_clockCutoff_prefix
    {h x : ℕ} {w : List Letter}
    (hw : Successful w x) (hclock : h ≤ wordClock w) :
    ∃! u : List Letter,
      u ∈ clockCutoffWords h ∧
        List.IsPrefix u w ∧ Successful u x := by
  rcases existsUnique_clockCutoff_prefix hclock with ⟨u, hu, huniq⟩
  refine ⟨u, ⟨hu.1, hu.2, successful_prefix_of_isPrefix hu.2 hw⟩, ?_⟩
  rintro v ⟨hv, hvp, _⟩
  exact huniq v ⟨hv, hvp⟩

theorem existsUnique_successful_clockCutoff
    {h x : ℕ}
    (hex : ∃ w : List Letter, Successful w x ∧ h ≤ wordClock w) :
    ∃! w : List Letter, w ∈ clockCutoffWords h ∧ Successful w x := by
  rcases hex with ⟨v, hv, hclock⟩
  rcases existsUnique_clockCutoff_prefix hclock with ⟨u, ⟨hu, hup⟩, _⟩
  have hux := successful_prefix_of_isPrefix hup hv
  refine ⟨u, ⟨hu, hux⟩, ?_⟩
  rintro w ⟨hw, hwx⟩
  rcases successful_prefix_comparable hwx hux with hp | hp
  · exact clockCutoffWords_eq_of_prefix hw hu hp
  · exact (clockCutoffWords_eq_of_prefix hu hw hp).symm

theorem existsUnique_clockCutoff_of_tau_eq_top
    {h x : ℕ} (ht : tau x = ⊤) :
    ∃! w : List Letter, w ∈ clockCutoffWords h ∧ Successful w x := by
  rcases (tau_eq_top_iff_forall_length x).1 ht h with ⟨w, hw, hlen⟩
  apply existsUnique_successful_clockCutoff
  refine ⟨w, hw, ?_⟩
  have hclock := length_le_wordClock w
  omega

def cutoffWordWeight (a b : ℝ) : List Letter → ℝ
  | [] => 1
  | .A :: w => a * cutoffWordWeight a b w
  | .B :: w => b * cutoffWordWeight a b w

theorem cutoffWordWeight_eq_counts (a b : ℝ) (w : List Letter) :
    cutoffWordWeight a b w =
      a ^ w.count Letter.A * b ^ w.count Letter.B := by
  induction w with
  | nil =>
      simp [cutoffWordWeight]
  | cons e w ih =>
      cases e <;>
        simp [cutoffWordWeight, ih, pow_succ] <;>
        ring

theorem clockCutoff_cons_images_disjoint
    (s t : Finset (List Letter)) :
    Disjoint (s.image (List.cons Letter.A))
      (t.image (List.cons Letter.B)) := by
  apply Finset.disjoint_left.mpr
  intro w hwA hwB
  rcases Finset.mem_image.mp hwA with ⟨u, _, rfl⟩
  rcases Finset.mem_image.mp hwB with ⟨v, _, hv⟩
  have hBA : Letter.B = Letter.A := (List.cons.inj hv).1
  cases hBA

theorem cutoffWordWeight_sum_cons
    (a b : ℝ) (e : Letter) (s : Finset (List Letter)) :
    (∑ w ∈ s.image (List.cons e), cutoffWordWeight a b w) =
      (match e with | .A => a | .B => b) *
        ∑ w ∈ s, cutoffWordWeight a b w := by
  have hinj : Set.InjOn (List.cons e) (s : Set (List Letter)) := by
    intro u _ v _ huv
    exact (List.cons.inj huv).2
  rw [Finset.sum_image hinj]
  cases e <;> simp only [cutoffWordWeight, Finset.mul_sum]

theorem clockCutoff_weight_sum_le_one
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (h : ℕ) :
    (∑ w ∈ clockCutoffWords h, cutoffWordWeight a b w) ≤ 1 := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
      cases h with
      | zero =>
          simp [clockCutoffWords, cutoffWordWeight]
      | succ h =>
          have hA := ih (h + 1 - 11) (by omega)
          have hB := ih (h + 1 - 16) (by omega)
          rw [clockCutoffWords]
          rw [Finset.sum_union (clockCutoff_cons_images_disjoint _ _)]
          rw [cutoffWordWeight_sum_cons, cutoffWordWeight_sum_cons]
          have hA' := mul_le_mul_of_nonneg_left hA ha
          have hB' := mul_le_mul_of_nonneg_left hB hb
          simp only [mul_one] at hA' hB'
          change
            a * (∑ w ∈ clockCutoffWords (h + 1 - 11),
              cutoffWordWeight a b w) +
            b * (∑ w ∈ clockCutoffWords (h + 1 - 16),
              cutoffWordWeight a b w) ≤ 1
          linarith

theorem clockCutoff_count_weight_sum_le_one
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (h : ℕ) :
    (∑ w ∈ clockCutoffWords h,
      a ^ w.count Letter.A * b ^ w.count Letter.B) ≤ 1 := by
  simpa only [cutoffWordWeight_eq_counts] using
    clockCutoff_weight_sum_le_one a b ha hb hab h



theorem cutoffWeightA_nonneg : 0 ≤ cutoffWeightA := by
  norm_num [cutoffWeightA]

theorem cutoffWeightB_nonneg : 0 ≤ cutoffWeightB := by
  norm_num [cutoffWeightB]

theorem cutoffWeight_sum :
    cutoffWeightA + cutoffWeightB = 1999 / 2000 := by
  norm_num [cutoffWeightA, cutoffWeightB]

theorem cutoffWeight_sum_le_one :
    cutoffWeightA + cutoffWeightB ≤ 1 := by
  norm_num [cutoffWeightA, cutoffWeightB]

theorem clockCutoff_rational_weight_sum_le_one (h : ℕ) :
    (∑ w ∈ clockCutoffWords h,
      cutoffWeightA ^ w.count Letter.A *
        cutoffWeightB ^ w.count Letter.B) ≤ 1 := by
  exact clockCutoff_count_weight_sum_le_one
    cutoffWeightA cutoffWeightB cutoffWeightA_nonneg
    cutoffWeightB_nonneg cutoffWeight_sum_le_one h

theorem successful_word_family_card_le
    {N h : ℕ} {s : Finset ℕ} {W : Finset (List Letter)}
    (hmod : N < 10 * 2 ^ h)
    (hW : ∀ w ∈ W, h ≤ wordClock w)
    (hs : ∀ x ∈ s, x ≤ N ∧ ∃ w ∈ W, Successful w x) :
    s.card ≤ W.card := by
  classical
  have hex :
      ∀ x : ℕ, ∃ w : List Letter,
        x ∈ s → w ∈ W ∧ Successful w x := by
    intro x
    by_cases hx : x ∈ s
    · rcases (hs x hx).2 with ⟨w, hw, hsuccess⟩
      exact ⟨w, fun _ => ⟨hw, hsuccess⟩⟩
    · exact ⟨[], fun h => False.elim (hx h)⟩
  choose f hf using hex
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    exact (hf x hx).1
  · intro x hx y hy hxy
    have hy' : Successful (f x) y := by
      rw [hxy]
      exact (hf y hy).2
    have hclock : h ≤ wordClock (f x) :=
      hW (f x) (hf x hx).1
    have hpow : 2 ^ h ≤ 2 ^ wordClock (f x) :=
      Nat.pow_le_pow_of_le (by norm_num : 1 < (2 : ℕ)) hclock
    have hmod' : N < 10 * 2 ^ wordClock (f x) := by
      omega
    exact successful_eq_of_le_of_cylinder_gt
      (hf x hx).2 hy' (hs x hx).1 (hs y hy).1 hmod'

def clockCutoffStarts (N h : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter
    (fun x => ∃ w ∈ clockCutoffWords h, Successful w x)

theorem mem_clockCutoffStarts {N h x : ℕ} :
    x ∈ clockCutoffStarts N h ↔
      x ≤ N ∧ ∃ w ∈ clockCutoffWords h, Successful w x := by
  classical
  simp only [clockCutoffStarts, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]

theorem clockCutoffStarts_card_le (N h : ℕ)
    (hmod : N < 10 * 2 ^ h) :
    (clockCutoffStarts N h).card ≤ (clockCutoffWords h).card := by
  apply successful_word_family_card_le hmod
  · intro w hw
    exact (mem_clockCutoffWords_clock_bounds hw).1
  · intro x hx
    exact mem_clockCutoffStarts.mp hx

theorem le_two_pow_ceil_logTwo (N : ℝ) :
    N ≤ (2 : ℝ) ^ Nat.ceil (logTwo N) := by
  by_contra hN
  have hlt : (2 : ℝ) ^ Nat.ceil (logTwo N) < N :=
    lt_of_not_ge hN
  have hlog := logTwo_lt
    (by positivity : 0 < (2 : ℝ) ^ Nat.ceil (logTwo N)) hlt
  rw [logTwo_pow, logTwo_two, mul_one] at hlog
  have hceil := Nat.le_ceil (logTwo N)
  exact (not_lt_of_ge hceil) hlog

theorem nat_le_two_pow_ceil_logTwo (N : ℕ) :
    N ≤ 2 ^ Nat.ceil (logTwo (N : ℝ)) := by
  have h := le_two_pow_ceil_logTwo (N : ℝ)
  exact_mod_cast h

theorem nat_lt_cylinder_at_ceil_logTwo (N : ℕ) :
    N < 10 * 2 ^ Nat.ceil (logTwo (N : ℝ)) := by
  have hN := nat_le_two_pow_ceil_logTwo N
  have hp : 0 < (2 : ℕ) ^ Nat.ceil (logTwo (N : ℝ)) := by
    positivity
  omega

theorem clockCutoffStarts_card_le_nat_ceil_logTwo (N : ℕ) :
    (clockCutoffStarts N (Nat.ceil (logTwo (N : ℝ)))).card ≤
      (clockCutoffWords (Nat.ceil (logTwo (N : ℝ)))).card := by
  exact clockCutoffStarts_card_le N _
    (nat_lt_cylinder_at_ceil_logTwo N)

theorem floor_lt_cylinder_at_ceil_logTwo
    {N : ℝ} (hN : 0 ≤ N) :
    Nat.floor N < 10 * 2 ^ Nat.ceil (logTwo N) := by
  have hfloor : (Nat.floor N : ℝ) ≤ N := Nat.floor_le hN
  have hpow := le_two_pow_ceil_logTwo N
  have hp : 0 < (2 : ℝ) ^ Nat.ceil (logTwo N) := by
    positivity
  have hlt :
      (Nat.floor N : ℝ) < 10 * (2 : ℝ) ^ Nat.ceil (logTwo N) := by
    linarith
  exact_mod_cast hlt

theorem mem_clockCutoffStarts_floor
    {N : ℝ} (hN : 0 ≤ N) {h x : ℕ} :
    x ∈ clockCutoffStarts (Nat.floor N) h ↔
      (x : ℝ) ≤ N ∧
        ∃ w ∈ clockCutoffWords h, Successful w x := by
  rw [mem_clockCutoffStarts, Nat.le_floor_iff hN]

theorem clockCutoffStarts_card_le_ceil_logTwo
    {N : ℝ} (hN : 0 ≤ N) :
    (clockCutoffStarts (Nat.floor N) (Nat.ceil (logTwo N))).card ≤
      (clockCutoffWords (Nat.ceil (logTwo N))).card := by
  exact clockCutoffStarts_card_le _ _
    (floor_lt_cylinder_at_ceil_logTwo hN)

def ReachesHeight (H : ℝ) (x : ℕ) : Prop :=
  ∃ w : List Letter, Successful w x ∧ H ≤ (walk w x : ℝ)



theorem reachesHeight_native {H : ℝ} {x : ℕ}
    (hx : ReachesHeight H x) : Native x := by
  rcases hx with ⟨w, hw, _⟩
  exact hw.1

theorem escapesStrict_native {x : ℕ}
    (hx : EscapesStrict x) : Native x := by
  rcases (tau_eq_top_iff_forall_length x).1 hx.1 0 with ⟨w, hw, _⟩
  exact hw.1

theorem reachesHeight_mono_height {H₁ H₂ : ℝ} {x : ℕ}
    (hH : H₁ ≤ H₂) (hx : ReachesHeight H₂ x) :
    ReachesHeight H₁ x := by
  rcases hx with ⟨w, hw, hreach⟩
  exact ⟨w, hw, le_trans hH hreach⟩

theorem reachesHeight_prepend
    {H : ℝ} {u : List Letter} {x : ℕ}
    (hu : Successful u x)
    (hhit : ReachesHeight H (walk u x)) :
    ReachesHeight H x := by
  rcases hhit with ⟨v, hv, hreach⟩
  refine ⟨u ++ v, ⟨hu.1, (follows_append u v x).2 ⟨hu.2, hv.2⟩⟩, ?_⟩
  simpa only [walk_append] using hreach

theorem reachesHeight_of_successful_prefix
    {H : ℝ} {u : List Letter} {x : ℕ}
    (hu : Successful u x)
    (hbefore : ∀ v : List Letter,
      List.IsPrefix v u → (walk v x : ℝ) < H)
    (hhit : ReachesHeight H x) :
    ReachesHeight H (walk u x) := by
  rcases hhit with ⟨v, hv, hreach⟩
  rcases successful_prefix_comparable hu hv with hp | hp
  · rcases hp with ⟨t, rfl⟩
    refine ⟨t, successful_suffix hv, ?_⟩
    simpa only [walk_append] using hreach
  · have hsmall := hbefore v hp
    linarith

theorem tau_eq_top_of_successful_prefix
    {u : List Letter} {x : ℕ}
    (hu : Successful u x) (hx : tau x = ⊤) :
    tau (walk u x) = ⊤ := by
  apply (tau_eq_top_iff_forall_length (walk u x)).2
  intro n
  rcases (tau_eq_top_iff_forall_length x).1 hx (u.length + n + 1)
      with ⟨v, hv, hlen⟩
  have hp : List.IsPrefix u v := by
    rcases successful_prefix_comparable hu hv with hp | hp
    · exact hp
    · have hle := hp.length_le
      omega
  rcases hp with ⟨t, rfl⟩
  have ht : Successful t (walk u x) := successful_suffix hv
  have hn : n ≤ t.length := by
    simp only [List.length_append] at hlen
    omega
  exact ⟨t.take n,
    successful_prefix_of_isPrefix (List.take_prefix n t) ht,
    List.length_take_of_le hn⟩

theorem strictWord_eq_append_singleton :
    ∀ w : List Letter, w ≠ [] →
      ∃ (u : List Letter) (a : Letter), w = u ++ [a] := by
  intro w
  induction w with
  | nil =>
      intro h
      exact False.elim (h rfl)
  | cons a w ih =>
      intro _
      cases w with
      | nil =>
          exact ⟨[], a, rfl⟩
      | cons b w =>
          rcases ih (by simp) with ⟨u, c, hu⟩
          refine ⟨a :: u, c, ?_⟩
          simpa only [List.cons_append] using congrArg (List.cons a) hu

theorem onStrictCycle_of_guarded_step
    {a : Letter} {x : ℕ}
    (hx : Native x) (hg : Guard a x)
    (hc : OnStrictCycle (step a x)) :
    OnStrictCycle x := by
  rcases hc with ⟨v, hvne, hv, hclose⟩
  rcases strictWord_eq_append_singleton v hvne with ⟨u, b, rfl⟩
  have hu := successful_prefix hv
  have hb := successful_suffix hv
  have hlast :
      step b (walk u (step a x)) = step a x := by
    simpa only [walk_append, walk] using hclose
  have hstate :
      walk u (step a x) = x :=
    (guarded_step_predecessor_unique hb.2.1 hg hlast).2
  refine ⟨a :: u, by simp, ⟨hx, hg, hu.2⟩, ?_⟩
  exact hstate

theorem onStrictCycle_of_successful_endpoint
    {u : List Letter} {x : ℕ}
    (hu : Successful u x) (hc : OnStrictCycle (walk u x)) :
    OnStrictCycle x := by
  induction u generalizing x with
  | nil =>
      exact hc
  | cons a u ih =>
      exact onStrictCycle_of_guarded_step hu.1 hu.2.1
        (ih (x := step a x) (successful_tail hu) hc)

theorem escapesStrict_of_successful_prefix
    {u : List Letter} {x : ℕ}
    (hu : Successful u x) (hx : EscapesStrict x) :
    EscapesStrict (walk u x) := by
  refine ⟨tau_eq_top_of_successful_prefix hu hx.1, ?_⟩
  intro hc
  exact hx.2 (onStrictCycle_of_successful_endpoint hu hc)

def heightHitStarts (N H : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (Nat.floor N + 1)).filter (ReachesHeight H)


def heightHitCount (N H : ℝ) : ℕ :=
  (heightHitStarts N H).card


theorem mem_heightHitStarts {N H : ℝ} {x : ℕ} :
    x ∈ heightHitStarts N H ↔
      x ≤ Nat.floor N ∧ ReachesHeight H x := by
  classical
  simp only [heightHitStarts, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]

theorem mem_escapingStarts {N : ℝ} {x : ℕ} :
    x ∈ escapingStarts N ↔
      x ≤ Nat.floor N ∧ EscapesStrict x := by
  classical
  simp only [escapingStarts, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]

theorem mem_heightHitStarts_real
    {N H : ℝ} (hN : 0 ≤ N) {x : ℕ} :
    x ∈ heightHitStarts N H ↔
      (x : ℝ) ≤ N ∧ ReachesHeight H x := by
  rw [mem_heightHitStarts, Nat.le_floor_iff hN]

theorem mem_escapingStarts_real
    {N : ℝ} (hN : 0 ≤ N) {x : ℕ} :
    x ∈ escapingStarts N ↔
      (x : ℝ) ≤ N ∧ EscapesStrict x := by
  rw [mem_escapingStarts, Nat.le_floor_iff hN]

theorem heightHitStarts_mono_bound {N₁ N₂ H : ℝ}
    (hN : N₁ ≤ N₂) :
    heightHitStarts N₁ H ⊆ heightHitStarts N₂ H := by
  intro x hx
  rcases mem_heightHitStarts.mp hx with ⟨hxN, hhit⟩
  exact mem_heightHitStarts.mpr
    ⟨le_trans hxN (Nat.floor_mono hN), hhit⟩

theorem escapingStarts_mono_bound {N₁ N₂ : ℝ}
    (hN : N₁ ≤ N₂) :
    escapingStarts N₁ ⊆ escapingStarts N₂ := by
  intro x hx
  rcases mem_escapingStarts.mp hx with ⟨hxN, hesc⟩
  exact mem_escapingStarts.mpr
    ⟨le_trans hxN (Nat.floor_mono hN), hesc⟩

theorem heightHitStarts_antitone_height {N H₁ H₂ : ℝ}
    (hH : H₁ ≤ H₂) :
    heightHitStarts N H₂ ⊆ heightHitStarts N H₁ := by
  intro x hx
  rcases mem_heightHitStarts.mp hx with ⟨hxN, hhit⟩
  exact mem_heightHitStarts.mpr
    ⟨hxN, reachesHeight_mono_height hH hhit⟩

theorem heightHitCount_mono_bound {N₁ N₂ H : ℝ}
    (hN : N₁ ≤ N₂) :
    heightHitCount N₁ H ≤ heightHitCount N₂ H :=
  Finset.card_le_card (heightHitStarts_mono_bound hN)

theorem escapingCount_mono_bound {N₁ N₂ : ℝ}
    (hN : N₁ ≤ N₂) :
    escapingCount N₁ ≤ escapingCount N₂ :=
  Finset.card_le_card (escapingStarts_mono_bound hN)

theorem heightHitCount_antitone_height {N H₁ H₂ : ℝ}
    (hH : H₁ ≤ H₂) :
    heightHitCount N H₂ ≤ heightHitCount N H₁ :=
  Finset.card_le_card (heightHitStarts_antitone_height hH)

theorem escapingStarts_subset_clockCutoffStarts (N : ℝ) (h : ℕ) :
    escapingStarts N ⊆ clockCutoffStarts (Nat.floor N) h := by
  intro x hx
  rcases mem_escapingStarts.mp hx with ⟨hxN, hesc⟩
  rcases existsUnique_clockCutoff_of_tau_eq_top (h := h) hesc.1
      with ⟨w, hw, _⟩
  exact mem_clockCutoffStarts.mpr ⟨hxN, w, hw.1, hw.2⟩

theorem escapingCount_le_clockCutoffStarts (N : ℝ) (h : ℕ) :
    escapingCount N ≤ (clockCutoffStarts (Nat.floor N) h).card :=
  Finset.card_le_card (escapingStarts_subset_clockCutoffStarts N h)

theorem escapingCount_le_cutoff_card
    {N : ℝ} (hN : 0 ≤ N) :
    escapingCount N ≤
      (clockCutoffWords (Nat.ceil (logTwo N))).card := by
  exact le_trans
    (escapingCount_le_clockCutoffStarts N (Nat.ceil (logTwo N)))
    (clockCutoffStarts_card_le_ceil_logTwo hN)

theorem reachesHeight_has_clockCutoff
    {H : ℝ} {h x : ℕ}
    (hhit : ReachesHeight H x)
    (hshort : ∀ w : List Letter, Successful w x →
      wordClock w < h → (walk w x : ℝ) < H) :
    ∃ w : List Letter, w ∈ clockCutoffWords h ∧ Successful w x := by
  rcases hhit with ⟨v, hv, hreach⟩
  have hclock : h ≤ wordClock v := by
    by_contra hbelow
    have hsmall := hshort v hv (by omega)
    linarith
  rcases existsUnique_successful_clockCutoff ⟨v, hv, hclock⟩
      with ⟨w, hw, _⟩
  exact ⟨w, hw⟩

theorem native_finset_card_le
    {N : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, Native x ∧ x ≤ N) :
    S.card ≤ N := by
  classical
  have hcard : S.card ≤ (Finset.range N).card := by
    apply Finset.card_le_card_of_injOn (fun x : ℕ => x - 1)
    · intro x hx
      apply Finset.mem_range.mpr
      change x - 1 < N
      have hx9 := native_ge_nine (hS x hx).1
      have hxN := (hS x hx).2
      omega
    · intro x hx y hy hxy
      change x - 1 = y - 1 at hxy
      have hx9 := native_ge_nine (hS x hx).1
      have hy9 := native_ge_nine (hS y hy).1
      omega
  simpa only [Finset.card_range] using hcard

theorem heightHitCount_le_floor (N H : ℝ) :
    heightHitCount N H ≤ Nat.floor N := by
  apply native_finset_card_le
  intro x hx
  rcases mem_heightHitStarts.mp hx with ⟨hbound, hhit⟩
  exact ⟨reachesHeight_native hhit, hbound⟩

theorem escapingCount_le_floor (N : ℝ) :
    escapingCount N ≤ Nat.floor N := by
  apply native_finset_card_le
  intro x hx
  rcases mem_escapingStarts.mp hx with ⟨hbound, hescape⟩
  exact ⟨escapesStrict_native hescape, hbound⟩

theorem heightHitCount_le_real
    {N H : ℝ} (hN : 0 ≤ N) :
    (heightHitCount N H : ℝ) ≤ N := by
  have hcount : (heightHitCount N H : ℝ) ≤ (Nat.floor N : ℝ) := by
    exact_mod_cast heightHitCount_le_floor N H
  exact hcount.trans (Nat.floor_le hN)

theorem escapingCount_le_real
    {N : ℝ} (hN : 0 ≤ N) :
    (escapingCount N : ℝ) ≤ N := by
  have hcount : (escapingCount N : ℝ) ≤ (Nat.floor N : ℝ) := by
    exact_mod_cast escapingCount_le_floor N
  exact hcount.trans (Nat.floor_le hN)

theorem cutoffWordWeight_nonneg
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (w : List Letter) :
    0 ≤ cutoffWordWeight a b w := by
  induction w with
  | nil =>
      norm_num [cutoffWordWeight]
  | cons e w ih =>
      cases e with
      | A => exact mul_nonneg ha ih
      | B => exact mul_nonneg hb ih

theorem cutoffWordWeight_pos
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : List Letter) :
    0 < cutoffWordWeight a b w := by
  induction w with
  | nil =>
      norm_num [cutoffWordWeight]
  | cons e w ih =>
      cases e with
      | A => exact mul_pos ha ih
      | B => exact mul_pos hb ih

theorem clockCutoff_weighted_subfamily_card_le
    {h : ℕ} {W : Finset (List Letter)} {δ : ℝ}
    (hW : W ⊆ clockCutoffWords h) (hδ : 0 < δ)
    (hweight : ∀ w ∈ W,
      δ ≤ cutoffWordWeight cutoffWeightA cutoffWeightB w) :
    (W.card : ℝ) ≤ 1 / δ := by
  have hcharge :
      (W.card : ℝ) * δ ≤
        ∑ w ∈ W, cutoffWordWeight cutoffWeightA cutoffWeightB w := by
    calc
      (W.card : ℝ) * δ = ∑ _w ∈ W, δ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ W, cutoffWordWeight cutoffWeightA cutoffWeightB w :=
        Finset.sum_le_sum hweight
  have hsum :
      (∑ w ∈ W, cutoffWordWeight cutoffWeightA cutoffWeightB w) ≤
        ∑ w ∈ clockCutoffWords h,
          cutoffWordWeight cutoffWeightA cutoffWeightB w :=
    Finset.sum_le_sum_of_subset_of_nonneg hW
      (fun w _ _ => cutoffWordWeight_nonneg
        cutoffWeightA_nonneg cutoffWeightB_nonneg w)
  have hmass := clockCutoff_weight_sum_le_one
    cutoffWeightA cutoffWeightB cutoffWeightA_nonneg
    cutoffWeightB_nonneg cutoffWeight_sum_le_one h
  exact (le_div_iff₀ hδ).2 (hcharge.trans (hsum.trans hmass))

theorem successful_cutoff_weighted_card_le
    {N h : ℕ} {S : Finset ℕ} {δ : ℝ}
    (hmod : N < 10 * 2 ^ h) (hδ : 0 < δ)
    (hS : ∀ x ∈ S, x ≤ N ∧
      ∃ w ∈ clockCutoffWords h, Successful w x ∧
        δ ≤ cutoffWordWeight cutoffWeightA cutoffWeightB w) :
    (S.card : ℝ) ≤ 1 / δ := by
  classical
  let W := (clockCutoffWords h).filter
    (fun w => δ ≤ cutoffWordWeight cutoffWeightA cutoffWeightB w)
  have hW : W ⊆ clockCutoffWords h := by
    intro w hw
    exact (Finset.mem_filter.mp hw).1
  have hcard : S.card ≤ W.card := by
    apply successful_word_family_card_le hmod
    · intro w hw
      exact (mem_clockCutoffWords_clock_bounds (hW hw)).1
    · intro x hx
      rcases hS x hx with ⟨hxN, w, hw, hsuccess, hweight⟩
      exact ⟨hxN, w, Finset.mem_filter.mpr ⟨hw, hweight⟩, hsuccess⟩
  have hcardReal : (S.card : ℝ) ≤ (W.card : ℝ) := by
    exact_mod_cast hcard
  have hbound : (W.card : ℝ) ≤ 1 / δ :=
    clockCutoff_weighted_subfamily_card_le hW hδ
      (fun w hw => (Finset.mem_filter.mp hw).2)
  exact hcardReal.trans hbound

theorem logTwo_rpow {x : ℝ} (hx : 0 < x) (t : ℝ) :
    logTwo (x ^ (t : ℝ)) = t * logTwo x := by
  unfold logTwo
  rw [Real.log_rpow hx]
  ring

theorem logTwo_two_rpow (t : ℝ) :
    logTwo ((2 : ℝ) ^ (t : ℝ)) = t := by
  rw [logTwo_rpow (by norm_num : 0 < (2 : ℝ)), logTwo_two, mul_one]

theorem two_rpow_le_of_le_logTwo {x t : ℝ}
    (hx : 0 < x) (ht : t ≤ logTwo x) :
    (2 : ℝ) ^ (t : ℝ) ≤ x := by
  apply (Real.rpow_le_iff_le_log (by norm_num : 0 < (2 : ℝ)) hx).2
  change t ≤ Real.log x / Real.log 2 at ht
  exact (le_div_iff₀ log_two_pos).mp ht

theorem one_div_two_rpow_neg (t : ℝ) :
    1 / ((2 : ℝ) ^ (-t : ℝ)) = (2 : ℝ) ^ (t : ℝ) := by
  rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)) t]
  simp only [one_div, inv_inv]

theorem two_rpow_mul_logTwo {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (2 : ℝ) ^ (t * logTwo x) = x ^ (t : ℝ) := by
  rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)),
    Real.rpow_def_of_pos hx]
  congr 1
  unfold logTwo
  field_simp [ne_of_gt log_two_pos]


def r17Tilt : ℝ := 6 / 5


def r17LetterWeight : Letter → ℝ
  | .A => cutoffWeightA
  | .B => cutoffWeightB

def r17LogError (Y : ℝ) : ℝ :=
  ((7 : ℝ) / 81 / Y) / Real.log 2

theorem r17Exponent_pos : 0 < r17Exponent := by
  norm_num [r17Exponent]

theorem r17Exponent_nonneg : 0 ≤ r17Exponent := by
  norm_num [r17Exponent]

theorem r17Tilt_pos : 0 < r17Tilt := by
  norm_num [r17Tilt]

theorem r17Tilt_nonneg : 0 ≤ r17Tilt := by
  norm_num [r17Tilt]

theorem r17Multiplier_pos (a : Letter) :
    0 < r17Multiplier a := by
  cases a <;> norm_num [r17Multiplier]

theorem r17LetterWeight_pos (a : Letter) :
    0 < r17LetterWeight a := by
  cases a <;>
    norm_num [r17LetterWeight, cutoffWeightA, cutoffWeightB]

theorem r17LogError_nonneg {Y : ℝ} (hY : 0 < Y) :
    0 ≤ r17LogError Y := by
  unfold r17LogError
  exact div_nonneg
    (div_nonneg (by norm_num : 0 ≤ (7 : ℝ) / 81) hY.le)
    log_two_pos.le

theorem r17WeightA_small_power :
    (1 : ℝ) < cutoffWeightA ^ 197 * (2 : ℝ) ^ 139 := by
  norm_num [cutoffWeightA]

theorem r17WeightB_small_power :
    (1 : ℝ) < cutoffWeightB ^ 94 * (2 : ℝ) ^ 129 := by
  norm_num [cutoffWeightB]

theorem r17_logTwo_one : logTwo 1 = 0 := by
  norm_num [logTwo]

theorem r17LogWeightA_lower :
    -(139 : ℝ) / 197 < logTwo cutoffWeightA := by
  have hq : 0 < cutoffWeightA := by norm_num [cutoffWeightA]
  have hh := logTwo_lt (by norm_num : 0 < (1 : ℝ))
    r17WeightA_small_power
  rw [r17_logTwo_one, logTwo_mul (pow_pos hq 197)
      (by positivity : 0 < (2 : ℝ) ^ 139),
    logTwo_pow, logTwo_pow, logTwo_two] at hh
  norm_num only [Nat.cast_ofNat, mul_one] at hh
  linarith only [hh]

theorem r17LogWeightB_lower :
    -(129 : ℝ) / 94 < logTwo cutoffWeightB := by
  have hq : 0 < cutoffWeightB := by norm_num [cutoffWeightB]
  have hh := logTwo_lt (by norm_num : 0 < (1 : ℝ))
    r17WeightB_small_power
  rw [r17_logTwo_one, logTwo_mul (pow_pos hq 94)
      (by positivity : 0 < (2 : ℝ) ^ 129),
    logTwo_pow, logTwo_pow, logTwo_two] at hh
  norm_num only [Nat.cast_ofNat, mul_one] at hh
  linarith only [hh]

theorem r17Multiplier_log (a : Letter) :
    logTwo (r17Multiplier a) =
      (ternaryClock a : ℝ) * logTwo 3 - (bitClock a : ℝ) := by
  have hm :
      r17Multiplier a =
        (3 : ℝ) ^ ternaryClock a / (2 : ℝ) ^ bitClock a := by
    cases a <;>
      norm_num [r17Multiplier, ternaryClock, bitClock]
  rw [hm, logTwo_div
      (by positivity : 0 < (3 : ℝ) ^ ternaryClock a)
      (by positivity : 0 < (2 : ℝ) ^ bitClock a),
    logTwo_pow, logTwo_pow, logTwo_two, mul_one]

theorem r17_branch_log_weight (a : Letter) :
    r17Tilt * logTwo (r17Multiplier a) ≤
      logTwo (r17LetterWeight a) +
        r17Exponent * (bitClock a : ℝ) := by
  cases a with
  | A =>
      have hm := logTwo_A_multiplier_lt
      have hq := r17LogWeightA_lower
      norm_num [r17Tilt, r17Multiplier, r17LetterWeight,
        r17Exponent, bitClock, alpha] at hm hq ⊢
      linarith only [hm, hq]
  | B =>
      have hm := logTwo_three_lt_485_306
      have hq := r17LogWeightB_lower
      rw [r17Multiplier_log]
      norm_num [r17Tilt, r17LetterWeight, r17Exponent,
        ternaryClock, bitClock]
      linarith only [hm, hq]

theorem r17_step_real
    {a : Letter} {x : ℕ} (hg : Guard a x) :
    (step a x : ℝ) =
      r17Multiplier a * ((x : ℝ) + (7 : ℝ) / 81) := by
  have hstep := step_equation a x hg
  have hr :
      (2 : ℝ) ^ bitClock a * (step a x : ℝ) =
        (3 : ℝ) ^ ternaryClock a * (x : ℝ) + (offset a : ℝ) := by
    exact_mod_cast hstep
  cases a <;>
    norm_num [bitClock, ternaryClock, offset, r17Multiplier] at hr ⊢ <;>
    linarith only [hr]

theorem r17_step_log_bound
    {a : Letter} {x : ℕ} {Y : ℝ}
    (hg : Guard a x) (hY : 0 < Y) (hxy : Y < (x : ℝ)) :
    logTwo (step a x : ℝ) - logTwo (x : ℝ) ≤
      logTwo (r17Multiplier a) + r17LogError Y := by
  have hx : 0 < (x : ℝ) := lt_trans hY hxy
  have hz : 0 < (x : ℝ) + (7 : ℝ) / 81 := by linarith
  have hlog :
      Real.log ((x : ℝ) + (7 : ℝ) / 81) - Real.log (x : ℝ) ≤
        (7 : ℝ) / 81 / (x : ℝ) := by
    have hh := Real.log_le_sub_one_of_pos (div_pos hz hx)
    rw [Real.log_div (ne_of_gt hz) (ne_of_gt hx)] at hh
    have he :
        ((x : ℝ) + (7 : ℝ) / 81) / (x : ℝ) - 1 =
          (7 : ℝ) / 81 / (x : ℝ) := by
      rw [add_div, div_self (ne_of_gt hx)]
      ring
    rw [he] at hh
    exact hh
  have hrecip :
      (7 : ℝ) / 81 / (x : ℝ) ≤ (7 : ℝ) / 81 / Y := by
    apply (div_le_div_iff₀ hx hY).2
    linarith
  have hcorr :
      logTwo ((x : ℝ) + (7 : ℝ) / 81) - logTwo (x : ℝ) ≤
        r17LogError Y := by
    unfold logTwo r17LogError
    rw [← sub_div]
    exact div_le_div_of_nonneg_right
      (le_trans hlog hrecip) log_two_pos.le
  rw [r17_step_real hg, logTwo_mul (r17Multiplier_pos a) hz]
  linarith only [hcorr]

theorem r17_analytic_weight_le (a : Letter) :
    (2 : ℝ) ^ (-r17Exponent * (bitClock a : ℝ)) *
        (r17Multiplier a) ^ (r17Tilt : ℝ) ≤
      r17LetterWeight a := by
  by_contra h
  have hlt := logTwo_lt (r17LetterWeight_pos a) (lt_of_not_ge h)
  rw [logTwo_mul
      (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _)
      (Real.rpow_pos_of_pos (r17Multiplier_pos a) _),
    logTwo_two_rpow, logTwo_rpow (r17Multiplier_pos a)] at hlt
  have hb := r17_branch_log_weight a
  linarith only [hlt, hb]

def StaysAbove (Y : ℝ) (w : List Letter) (x : ℕ) : Prop :=
  ∀ u : List Letter, List.IsPrefix u w → Y < (walk u x : ℝ)

theorem staysAbove_initial
    {Y : ℝ} {w : List Letter} {x : ℕ}
    (hstay : StaysAbove Y w x) : Y < (x : ℝ) := by
  simpa only [walk] using hstay [] List.nil_prefix

theorem staysAbove_endpoint
    {Y : ℝ} {w : List Letter} {x : ℕ}
    (hstay : StaysAbove Y w x) : Y < (walk w x : ℝ) :=
  hstay w List.prefix_rfl

theorem staysAbove_tail
    {Y : ℝ} {a : Letter} {w : List Letter} {x : ℕ}
    (hstay : StaysAbove Y (a :: w) x) :
    StaysAbove Y w (step a x) := by
  intro u hu
  exact hstay (a :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)

theorem r17_wordWeight_cons (a : Letter) (w : List Letter) :
    cutoffWordWeight cutoffWeightA cutoffWeightB (a :: w) =
      r17LetterWeight a * cutoffWordWeight cutoffWeightA cutoffWeightB w := by
  cases a <;> rfl

theorem r17_weighted_log_growth
    {Y : ℝ} {w : List Letter} {x : ℕ}
    (hY : 0 < Y) (hw : Successful w x) (hstay : StaysAbove Y w x) :
    r17Tilt * (logTwo (walk w x : ℝ) - logTwo (x : ℝ)) ≤
      logTwo (cutoffWordWeight cutoffWeightA cutoffWeightB w) +
        r17Exponent * (wordClock w : ℝ) +
        r17Tilt * (w.length : ℝ) * r17LogError Y := by
  induction w generalizing x with
  | nil =>
      simp [walk, cutoffWordWeight, wordClock, logTwo]
  | cons a w ih =>
      have htail := ih (x := step a x)
        (successful_tail hw) (staysAbove_tail hstay)
      have hstep := r17_step_log_bound hw.2.1 hY
        (staysAbove_initial hstay)
      have hstepMul := mul_le_mul_of_nonneg_left hstep r17Tilt_nonneg
      have hbranch := r17_branch_log_weight a
      have hweightPos :
          0 < cutoffWordWeight cutoffWeightA cutoffWeightB w :=
        cutoffWordWeight_pos
          (by norm_num [cutoffWeightA]) (by norm_num [cutoffWeightB]) w
      have hlogWeight :
          logTwo (cutoffWordWeight cutoffWeightA cutoffWeightB (a :: w)) =
            logTwo (r17LetterWeight a) +
              logTwo (cutoffWordWeight cutoffWeightA cutoffWeightB w) := by
        rw [r17_wordWeight_cons,
          logTwo_mul (r17LetterWeight_pos a) hweightPos]
      simp only [walk, wordClock, List.length_cons, Nat.cast_add,
        Nat.cast_one, hlogWeight]
      nlinarith only [htail, hstepMul, hbranch]

def r17NoDropExponent (N Y : ℝ) (h : ℕ) : ℝ :=
  r17Exponent * ((h : ℝ) + 15) + r17Tilt +
    r17Tilt * (logTwo N - logTwo Y)

theorem r17_noDrop_log_weight_lower
    {N Y : ℝ} {h x : ℕ} {w : List Letter}
    (hY : 0 < Y) (hxN : (x : ℝ) ≤ N)
    (hcut : w ∈ clockCutoffWords h)
    (hw : Successful w x) (hstay : StaysAbove Y w x)
    (hbudget : ((h : ℝ) + 15) * r17LogError Y ≤ 11) :
    -r17NoDropExponent N Y h ≤
      logTwo (cutoffWordWeight cutoffWeightA cutoffWeightB w) := by
  have hxPos : 0 < (x : ℝ) := lt_trans hY (staysAbove_initial hstay)
  have hlow := logTwo_mono hY (staysAbove_endpoint hstay).le
  have hhigh := logTwo_mono hxPos hxN
  have hgrowth := r17_weighted_log_growth hY hw hstay
  have hclockNat := (mem_clockCutoffWords_clock_bounds hcut).2
  have hclock : (wordClock w : ℝ) ≤ (h : ℝ) + 15 := by
    exact_mod_cast hclockNat
  have hlenNat : 11 * w.length ≤ h + 15 :=
    le_trans (wordClock_length_bounds w).1 hclockNat
  have hlen : 11 * (w.length : ℝ) ≤ (h : ℝ) + 15 := by
    exact_mod_cast hlenNat
  have hlenError := mul_le_mul_of_nonneg_right hlen
    (r17LogError_nonneg hY)
  have herror : (w.length : ℝ) * r17LogError Y ≤ 1 := by
    nlinarith only [hlenError, hbudget]
  have hclockTerm := mul_le_mul_of_nonneg_left hclock r17Exponent_nonneg
  have hgap :
      logTwo Y - logTwo N ≤
        logTwo (walk w x : ℝ) - logTwo (x : ℝ) := by
    linarith only [hlow, hhigh]
  have hgapTerm := mul_le_mul_of_nonneg_left hgap r17Tilt_nonneg
  have herrorTerm := mul_le_mul_of_nonneg_left herror r17Tilt_nonneg
  dsimp [r17NoDropExponent]
  nlinarith only [hgrowth, hclockTerm, hgapTerm, herrorTerm]

theorem r17_noDrop_weight_lower
    {N Y : ℝ} {h x : ℕ} {w : List Letter}
    (hY : 0 < Y) (hxN : (x : ℝ) ≤ N)
    (hcut : w ∈ clockCutoffWords h)
    (hw : Successful w x) (hstay : StaysAbove Y w x)
    (hbudget : ((h : ℝ) + 15) * r17LogError Y ≤ 11) :
    (2 : ℝ) ^ (-r17NoDropExponent N Y h) ≤
      cutoffWordWeight cutoffWeightA cutoffWeightB w := by
  apply two_rpow_le_of_le_logTwo
    (cutoffWordWeight_pos
      (by norm_num [cutoffWeightA]) (by norm_num [cutoffWeightB]) w)
  exact r17_noDrop_log_weight_lower hY hxN hcut hw hstay hbudget

def noDropCutoffStarts (N h : ℕ) (Y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter
    (fun x => ∃ w ∈ clockCutoffWords h,
      Successful w x ∧ StaysAbove Y w x)

theorem mem_noDropCutoffStarts {N h x : ℕ} {Y : ℝ} :
    x ∈ noDropCutoffStarts N h Y ↔
      x ≤ N ∧ ∃ w ∈ clockCutoffWords h,
        Successful w x ∧ StaysAbove Y w x := by
  classical
  simp only [noDropCutoffStarts, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]

theorem noDropCutoffStarts_card_le
    {N Y : ℝ} {h : ℕ}
    (hN : 0 < N) (hY : 0 < Y)
    (hmod : Nat.floor N < 10 * 2 ^ h)
    (hbudget : ((h : ℝ) + 15) * r17LogError Y ≤ 11) :
    ((noDropCutoffStarts (Nat.floor N) h Y).card : ℝ) ≤
      (2 : ℝ) ^ (r17NoDropExponent N Y h) := by
  have hδ : 0 < (2 : ℝ) ^ (-r17NoDropExponent N Y h) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hbound :
      ((noDropCutoffStarts (Nat.floor N) h Y).card : ℝ) ≤
        1 / ((2 : ℝ) ^ (-r17NoDropExponent N Y h)) := by
    apply successful_cutoff_weighted_card_le hmod hδ
    intro x hx
    rcases mem_noDropCutoffStarts.mp hx with
      ⟨hxN, w, hcut, hw, hstay⟩
    refine ⟨hxN, w, hcut, hw, ?_⟩
    have hxNReal : (x : ℝ) ≤ N := (Nat.le_floor_iff hN.le).mp hxN
    exact r17_noDrop_weight_lower hY hxNReal hcut hw hstay hbudget
  simpa only [one_div_two_rpow_neg] using hbound

theorem r17_noDrop_bound
    {N Y : ℝ} (hN : 2 ≤ N) (hY : 0 < Y)
    (hbudget :
      ((Nat.ceil (logTwo N) : ℝ) + 15) * r17LogError Y ≤ 11) :
    ((noDropCutoffStarts (Nat.floor N)
        (Nat.ceil (logTwo N)) Y).card : ℝ) ≤
      8 * N ^ (r17Exponent : ℝ) * (N / Y) ^ (r17Tilt : ℝ) := by
  have hNpos : 0 < N := by linarith
  have hL : 1 ≤ logTwo N := by
    simpa only [logTwo_two] using
      logTwo_mono (by norm_num : 0 < (2 : ℝ)) hN
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ logTwo N by linarith)
  have hexp :
      r17NoDropExponent N Y (Nat.ceil (logTwo N)) ≤
        3 + r17Exponent * logTwo N +
          r17Tilt * logTwo (N / Y) := by
    rw [logTwo_div hNpos hY]
    unfold r17NoDropExponent r17Exponent r17Tilt
    linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le
    (by norm_num : 1 ≤ (2 : ℝ)) hexp
  have hfactor :
      (2 : ℝ) ^
          (3 + r17Exponent * logTwo N +
            r17Tilt * logTwo (N / Y)) =
        8 * N ^ (r17Exponent : ℝ) * (N / Y) ^ (r17Tilt : ℝ) := by
    rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ))
        (3 + r17Exponent * logTwo N) (r17Tilt * logTwo (N / Y)),
      Real.rpow_add (by norm_num : 0 < (2 : ℝ))
        3 (r17Exponent * logTwo N),
      two_rpow_mul_logTwo hNpos r17Exponent,
      two_rpow_mul_logTwo (div_pos hNpos hY) r17Tilt]
    norm_num
  have hraw := noDropCutoffStarts_card_le
    (N := N) (Y := Y) (h := Nat.ceil (logTwo N))
    hNpos hY (floor_lt_cylinder_at_ceil_logTwo hNpos.le) hbudget
  exact hraw.trans (hpow.trans_eq hfactor)

theorem r17_noDrop_bound_scale
    {N : ℝ} (hN : 2 ≤ N)
    (hbudget :
      ((Nat.ceil (logTwo N) : ℝ) + 15) *
        r17LogError (N / (logTwo N) ^ (27 : ℕ)) ≤ 11) :
    ((noDropCutoffStarts (Nat.floor N) (Nat.ceil (logTwo N))
        (N / (logTwo N) ^ (27 : ℕ))).card : ℝ) ≤
      8 * N ^ (r17Exponent : ℝ) *
        (logTwo N) ^ (162 / 5 : ℝ) := by
  have hNpos : 0 < N := by linarith
  have hL : 1 ≤ logTwo N := by
    simpa only [logTwo_two] using
      logTwo_mono (by norm_num : 0 < (2 : ℝ)) hN
  have hLpos : 0 < logTwo N := by linarith
  have hY : 0 < N / (logTwo N) ^ (27 : ℕ) :=
    div_pos hNpos (pow_pos hLpos _)
  have hraw := r17_noDrop_bound hN hY hbudget
  have hquot :
      N / (N / (logTwo N) ^ (27 : ℕ)) =
        (logTwo N) ^ (27 : ℕ) := by
    field_simp [ne_of_gt hNpos]
  have hscale :
      (N / (N / (logTwo N) ^ (27 : ℕ))) ^ (r17Tilt : ℝ) =
        (logTwo N) ^ (162 / 5 : ℝ) := by
    rw [hquot, ← Real.rpow_natCast_mul hLpos.le 27 r17Tilt]
    norm_num [r17Tilt]
  simpa only [hscale] using hraw

theorem r17LogError_budget_of_scale
    {h : ℕ} {Y : ℝ} (hscale : (h : ℝ) + 15 ≤ Y) :
    ((h : ℝ) + 15) * r17LogError Y ≤ 11 := by
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hscale
  have hratio :
      ((h : ℝ) + 15) * ((7 : ℝ) / 81) / Y ≤ (7 : ℝ) / 81 := by
    apply (div_le_iff₀ hY).2
    linarith only [hscale]
  have hcorr := div_le_div_of_nonneg_right hratio log_two_pos.le
  have hconstant : ((7 : ℝ) / 81) / Real.log 2 ≤ 11 := by
    apply (div_le_iff₀ log_two_pos).2
    linarith only [log_two_gt_two_thirds]
  calc
    ((h : ℝ) + 15) * r17LogError Y =
        (((h : ℝ) + 15) * ((7 : ℝ) / 81) / Y) / Real.log 2 := by
          unfold r17LogError
          ring
    _ ≤ ((7 : ℝ) / 81) / Real.log 2 := hcorr
    _ ≤ 11 := hconstant

theorem successful_bounded_length_preimage_card_le
    {m : ℕ} {s T : Finset ℕ}
    (hs : ∀ x ∈ s, ∃ w : List Letter,
      Successful w x ∧ w.length ≤ m ∧ walk w x ∈ T) :
    s.card ≤ (m + 1) * T.card := by
  classical
  have hex :
      ∀ x : ℕ, ∃ w : List Letter,
        x ∈ s → Successful w x ∧ w.length ≤ m ∧ walk w x ∈ T := by
    intro x
    by_cases hx : x ∈ s
    · rcases hs x hx with ⟨w, hw, hlen, hend⟩
      exact ⟨w, fun _ => ⟨hw, hlen, hend⟩⟩
    · exact ⟨[], fun h => False.elim (hx h)⟩
  choose f hf using hex
  let tag : ℕ → ℕ × ℕ := fun x => ((f x).length, walk (f x) x)
  have hcard :
      s.card ≤ ((Finset.range (m + 1)).product T).card := by
    apply Finset.card_le_card_of_injOn tag
    · intro x hx
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hf x hx).2.1),
          (hf x hx).2.2⟩
    · intro x hx y hy hxy
      have hlen : (f x).length = (f y).length :=
        congrArg Prod.fst hxy
      have hend : walk (f x) x = walk (f y) y :=
        congrArg Prod.snd hxy
      exact (successful_reverse_unique
        (hf x hx).1 (hf y hy).1 hlen hend).2
  calc
    s.card ≤ ((Finset.range (m + 1)).product T).card := hcard
    _ = (m + 1) * T.card := by
      calc
        ((Finset.range (m + 1)).product T).card =
            (Finset.range (m + 1)).card * T.card :=
          Finset.card_product _ _
        _ = (m + 1) * T.card := by rw [Finset.card_range]

theorem clockCutoff_prefix_length_le
    {h : ℕ} {w u : List Letter}
    (hw : w ∈ clockCutoffWords h) (hp : List.IsPrefix u w) :
    u.length ≤ (h + 15) / 11 := by
  have hprefix := hp.length_le
  have hclock := (mem_clockCutoffWords_clock_bounds hw).2
  have hlength := (wordClock_length_bounds w).1
  omega

theorem successful_cutoff_drop_card_le
    {h : ℕ} {s T : Finset ℕ}
    (hs : ∀ x ∈ s, ∃ w ∈ clockCutoffWords h,
      Successful w x ∧
        ∃ u : List Letter, List.IsPrefix u w ∧ walk u x ∈ T) :
    s.card ≤ ((h + 15) / 11 + 1) * T.card := by
  apply successful_bounded_length_preimage_card_le
  intro x hx
  rcases hs x hx with ⟨w, hw, hsuccess, u, hup, htarget⟩
  exact ⟨u, successful_prefix_of_isPrefix hup hsuccess,
    clockCutoff_prefix_length_le hw hup, htarget⟩

def cutoffDropStarts (N h : ℕ) (T : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter (fun x =>
    ∃ w ∈ clockCutoffWords h, Successful w x ∧
      ∃ u : List Letter, List.IsPrefix u w ∧ walk u x ∈ T)

theorem mem_cutoffDropStarts {N h x : ℕ} {T : Finset ℕ} :
    x ∈ cutoffDropStarts N h T ↔
      x ≤ N ∧ ∃ w ∈ clockCutoffWords h, Successful w x ∧
        ∃ u : List Letter, List.IsPrefix u w ∧ walk u x ∈ T := by
  classical
  simp only [cutoffDropStarts, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]

theorem cutoffDropStarts_card_le (N h : ℕ) (T : Finset ℕ) :
    (cutoffDropStarts N h T).card ≤
      ((h + 15) / 11 + 1) * T.card := by
  apply successful_cutoff_drop_card_le
  intro x hx
  exact (mem_cutoffDropStarts.mp hx).2

theorem cutoff_drop_multiplicity_le
    {N : ℝ} (hN : 2 ≤ N) :
    (((Nat.ceil (logTwo N) + 15) / 11 + 1 : ℕ) : ℝ) ≤
      3 * logTwo N := by
  have hL : 1 ≤ logTwo N := by
    simpa only [logTwo_two] using
      (logTwo_mono (by norm_num : 0 < (2 : ℝ)) hN)
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ logTwo N by linarith)
  have hq :
      11 * ((Nat.ceil (logTwo N) + 15) / 11) ≤
        Nat.ceil (logTwo N) + 15 := by
    omega
  have hqr :
      11 * (((Nat.ceil (logTwo N) + 15) / 11 : ℕ) : ℝ) ≤
        (Nat.ceil (logTwo N) : ℝ) + 15 := by
    exact_mod_cast hq
  norm_num only [Nat.cast_add, Nat.cast_one]
  linarith only [hL, hceil, hqr]

theorem cutoffDropStarts_card_le_log
    {N : ℝ} (hN : 2 ≤ N) (T : Finset ℕ) :
    ((cutoffDropStarts (Nat.floor N) (Nat.ceil (logTwo N)) T).card : ℝ) ≤
      3 * logTwo N * (T.card : ℝ) := by
  have hnat := cutoffDropStarts_card_le
    (Nat.floor N) (Nat.ceil (logTwo N)) T
  have hreal :
      ((cutoffDropStarts (Nat.floor N) (Nat.ceil (logTwo N)) T).card : ℝ) ≤
        (((Nat.ceil (logTwo N) + 15) / 11 + 1 : ℕ) : ℝ) *
          (T.card : ℝ) := by
    exact_mod_cast hnat
  exact hreal.trans
    (mul_le_mul_of_nonneg_right (cutoff_drop_multiplicity_le hN)
      (by positivity))

theorem escapingStarts_subset_cutoff_split
    {N Y : ℝ} (h : ℕ) (hY : 0 ≤ Y) :
    escapingStarts N ⊆
      noDropCutoffStarts (Nat.floor N) h Y ∪
        cutoffDropStarts (Nat.floor N) h (escapingStarts Y) := by
  classical
  intro x hx
  rcases mem_escapingStarts.mp hx with ⟨hxN, hescape⟩
  rcases existsUnique_clockCutoff_of_tau_eq_top
      (h := h) hescape.1 with ⟨w, ⟨hw, hsuccess⟩, _⟩
  by_cases hstay : StaysAbove Y w x
  · apply Finset.mem_union.mpr
    left
    exact mem_noDropCutoffStarts.mpr
      ⟨hxN, w, hw, hsuccess, hstay⟩
  · unfold StaysAbove at hstay
    obtain ⟨u, hup, hsmall⟩ :
        ∃ u : List Letter, List.IsPrefix u w ∧ (walk u x : ℝ) ≤ Y := by
      by_contra hcon
      exact hstay fun u hu => not_le.mp fun hle => hcon ⟨u, hu, hle⟩
    have htarget : walk u x ∈ escapingStarts Y := by
      apply (mem_escapingStarts_real hY).mpr
      exact ⟨hsmall, escapesStrict_of_successful_prefix
        (successful_prefix_of_isPrefix hup hsuccess) hescape⟩
    apply Finset.mem_union.mpr
    right
    exact mem_cutoffDropStarts.mpr
      ⟨hxN, w, hw, hsuccess, u, hup, htarget⟩

theorem escapingCount_le_cutoff_split
    {N Y : ℝ} (h : ℕ) (hY : 0 ≤ Y) :
    escapingCount N ≤
      (noDropCutoffStarts (Nat.floor N) h Y).card +
        (cutoffDropStarts (Nat.floor N) h (escapingStarts Y)).card := by
  unfold escapingCount
  exact (Finset.card_le_card
    (escapingStarts_subset_cutoff_split (N := N) h hY)).trans
      (Finset.card_union_le _ _)

theorem escapingCount_le_noDrop_add_log_drop
    {N Y : ℝ} (hN : 2 ≤ N) (hY : 0 ≤ Y) :
    (escapingCount N : ℝ) ≤
      ((noDropCutoffStarts (Nat.floor N)
        (Nat.ceil (logTwo N)) Y).card : ℝ) +
        3 * logTwo N * (escapingCount Y : ℝ) := by
  have hnat := escapingCount_le_cutoff_split
    (N := N) (Y := Y) (Nat.ceil (logTwo N)) hY
  have hreal :
      (escapingCount N : ℝ) ≤
        ((noDropCutoffStarts (Nat.floor N)
          (Nat.ceil (logTwo N)) Y).card : ℝ) +
        ((cutoffDropStarts (Nat.floor N)
          (Nat.ceil (logTwo N)) (escapingStarts Y)).card : ℝ) := by
    exact_mod_cast hnat
  have hdrop :
      ((cutoffDropStarts (Nat.floor N)
        (Nat.ceil (logTwo N)) (escapingStarts Y)).card : ℝ) ≤
        3 * logTwo N * (escapingCount Y : ℝ) := by
    simpa only [escapingCount] using
      cutoffDropStarts_card_le_log hN (escapingStarts Y)
  linarith only [hreal, hdrop]

theorem r17_escape_recursion
    {N Y : ℝ} (hN : 2 ≤ N) (hY : 0 < Y)
    (hbudget :
      ((Nat.ceil (logTwo N) : ℝ) + 15) * r17LogError Y ≤ 11) :
    (escapingCount N : ℝ) ≤
      8 * N ^ (r17Exponent : ℝ) * (N / Y) ^ (r17Tilt : ℝ) +
        3 * logTwo N * (escapingCount Y : ℝ) := by
  have hsplit := escapingCount_le_noDrop_add_log_drop hN hY.le
  have hno := r17_noDrop_bound hN hY hbudget
  linarith only [hsplit, hno]

theorem r17_escape_recursion_scale
    {N : ℝ} (hN : 2 ≤ N)
    (hbudget :
      ((Nat.ceil (logTwo N) : ℝ) + 15) *
        r17LogError (N / (logTwo N) ^ (27 : ℕ)) ≤ 11) :
    (escapingCount N : ℝ) ≤
      8 * N ^ (r17Exponent : ℝ) *
          (logTwo N) ^ (162 / 5 : ℝ) +
        3 * logTwo N *
          (escapingCount (N / (logTwo N) ^ (27 : ℕ)) : ℝ) := by
  have hNpos : 0 < N := by linarith
  have hL : 1 ≤ logTwo N := by
    simpa only [logTwo_two] using
      logTwo_mono (by norm_num : 0 < (2 : ℝ)) hN
  have hLpos : 0 < logTwo N := by linarith
  have hY : 0 < N / (logTwo N) ^ (27 : ℕ) :=
    div_pos hNpos (pow_pos hLpos _)
  have hsplit := escapingCount_le_noDrop_add_log_drop hN hY.le
  have hno := r17_noDrop_bound_scale hN hbudget
  linarith only [hsplit, hno]

theorem r17_escape_recursion_of_large_scale
    {N Y : ℝ} (hN : 2 ≤ N)
    (hscale : (Nat.ceil (logTwo N) : ℝ) + 15 ≤ Y) :
    (escapingCount N : ℝ) ≤
      8 * N ^ (r17Exponent : ℝ) * (N / Y) ^ (r17Tilt : ℝ) +
        3 * logTwo N * (escapingCount Y : ℝ) := by
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hscale
  exact r17_escape_recursion hN hY (r17LogError_budget_of_scale hscale)

theorem r17_logTwo_le_div_thirty_two
    {L : ℝ} (hL : 256 ≤ L) :
    logTwo L ≤ L / 32 := by
  have hLpos : 0 < L := by linarith
  have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num,
      Real.log_pow]
    norm_num
  have ht := Real.log_le_sub_one_of_pos
    (div_pos hLpos (by norm_num : 0 < (256 : ℝ)))
  rw [Real.log_div (ne_of_gt hLpos)
    (by norm_num : (256 : ℝ) ≠ 0), hlog256] at ht
  have hmul : 0 ≤ (L - 256) * (8 * Real.log 2 - 1) :=
    mul_nonneg (by linarith)
      (by linarith [log_two_gt_two_thirds])
  unfold logTwo
  apply (div_le_iff₀ log_two_pos).2
  nlinarith only [ht, hmul]

theorem r17_logTwo_ge_256
    {N : ℝ} (hN : (2 : ℝ) ^ (256 : ℕ) ≤ N) :
    256 ≤ logTwo N := by
  have hh := logTwo_mono
    (pow_pos (by norm_num : 0 < (2 : ℝ)) 256) hN
  rw [logTwo_pow, logTwo_two] at hh
  norm_num at hh
  exact hh

theorem r17_scale_ge_ceil_logTwo_add_fifteen
    {N : ℝ} (hN : (2 : ℝ) ^ (256 : ℕ) ≤ N) :
    (Nat.ceil (logTwo N) : ℝ) + 15 ≤
      N / (logTwo N) ^ (27 : ℕ) := by
  let L := logTwo N
  have hNpos : 0 < N :=
    lt_of_lt_of_le (pow_pos (by norm_num : 0 < (2 : ℝ)) 256) hN
  have hL : 256 ≤ L := r17_logTwo_ge_256 hN
  have hLpos : 0 < L := by linarith
  have hlogL := r17_logTwo_le_div_thirty_two hL
  have hpowlog : logTwo (2 * L ^ (28 : ℕ)) ≤ logTwo N := by
    rw [logTwo_mul (by norm_num : 0 < (2 : ℝ)) (pow_pos hLpos 28),
      logTwo_two, logTwo_pow]
    norm_num only [Nat.cast_ofNat]
    change 1 + 28 * logTwo L ≤ L
    linarith
  have hpow : 2 * L ^ (28 : ℕ) ≤ N := by
    by_contra hnot
    exact (not_lt_of_ge hpowlog)
      (logTwo_lt hNpos (lt_of_not_ge hnot))
  have hY : 2 * L ≤ N / L ^ (27 : ℕ) := by
    apply (le_div_iff₀ (pow_pos hLpos 27)).2
    calc
      (2 * L) * L ^ (27 : ℕ) = 2 * L ^ (28 : ℕ) := by ring
      _ ≤ N := hpow
  have hceil := Nat.ceil_lt_add_one hLpos.le
  change (Nat.ceil L : ℝ) + 15 ≤ N / L ^ (27 : ℕ)
  linarith only [hceil, hY, hL]

theorem r17_scale_budget
    {N : ℝ} (hN : (2 : ℝ) ^ (256 : ℕ) ≤ N) :
    ((Nat.ceil (logTwo N) : ℝ) + 15) *
      r17LogError (N / (logTwo N) ^ (27 : ℕ)) ≤ 11 := by
  exact r17LogError_budget_of_scale
    (r17_scale_ge_ceil_logTwo_add_fifteen hN)

theorem r17_noDrop_bound_large
    {N : ℝ} (hN : (2 : ℝ) ^ (256 : ℕ) ≤ N) :
    ((noDropCutoffStarts (Nat.floor N) (Nat.ceil (logTwo N))
        (N / (logTwo N) ^ (27 : ℕ))).card : ℝ) ≤
      8 * N ^ (r17Exponent : ℝ) *
        (logTwo N) ^ (162 / 5 : ℝ) := by
  have hNtwo : 2 ≤ N :=
    le_trans (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (256 : ℕ)) hN
  exact r17_noDrop_bound_scale hNtwo (r17_scale_budget hN)

theorem r17_escape_recursion_large
    {N : ℝ} (hN : (2 : ℝ) ^ (256 : ℕ) ≤ N) :
    (escapingCount N : ℝ) ≤
      8 * N ^ (r17Exponent : ℝ) *
          (logTwo N) ^ (162 / 5 : ℝ) +
        3 * logTwo N *
          (escapingCount (N / (logTwo N) ^ (27 : ℕ)) : ℝ) := by
  have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ (256 : ℕ) := by norm_num
  exact r17_escape_recursion_scale (htwo.trans hN)
    (r17_scale_budget hN)

theorem r17_base_bound
    {N : ℝ} (hN : 2 ≤ N) (hupper : N ≤ (2 : ℝ) ^ (256 : ℕ)) :
    N ≤ (2 : ℝ) ^ (237 : ℕ) * N ^ (r17Exponent : ℝ) *
      (logTwo N) ^ (162 / 5 : ℝ) := by
  have hNpos : 0 < N := by linarith
  have hLlow : 1 ≤ logTwo N := by
    simpa only [logTwo_two] using
      logTwo_mono (by norm_num : 0 < (2 : ℝ)) hN
  have hLhigh : logTwo N ≤ 256 := by
    have hh := logTwo_mono hNpos hupper
    rw [logTwo_pow, logTwo_two] at hh
    norm_num only [Nat.cast_ofNat, mul_one] at hh
    exact hh
  have hfactorPos :
      0 < (2 : ℝ) ^ (237 : ℕ) * N ^ (r17Exponent : ℝ) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hNpos _)
  have hmain :
      N ≤ (2 : ℝ) ^ (237 : ℕ) * N ^ (r17Exponent : ℝ) := by
    by_contra h
    have hh := logTwo_lt hfactorPos (lt_of_not_ge h)
    rw [logTwo_mul (by positivity)
        (Real.rpow_pos_of_pos hNpos r17Exponent),
      logTwo_pow, logTwo_two, logTwo_rpow hNpos] at hh
    norm_num only [Nat.cast_ofNat, mul_one] at hh
    dsimp [r17Exponent] at hh
    linarith only [hh, hLhigh]
  have hlogPow : 1 ≤ (logTwo N) ^ (162 / 5 : ℝ) :=
    Real.one_le_rpow hLlow (by norm_num)
  have hfinish := mul_le_mul_of_nonneg_left hlogPow hfactorPos.le
  exact hmain.trans (by simpa only [mul_one] using hfinish)

def r17Scale (N : ℝ) : ℝ :=
  N / (logTwo N) ^ 27

def r17Profile (N : ℝ) : ℝ :=
  N ^ (r17Exponent : ℝ) *
    (logTwo N) ^ (162 / 5 : ℝ)

theorem r17Profile_nonneg
    {N : ℝ} (hN : 2 ≤ N) :
    0 ≤ r17Profile N := by
  have hL : 1 ≤ logTwo N := by
    simpa only [logTwo_two] using
      (logTwo_mono (by norm_num : 0 < (2 : ℝ)) hN)
  unfold r17Profile
  exact mul_nonneg
    (Real.rpow_nonneg (by linarith : 0 ≤ N) _)
    (Real.rpow_nonneg (by linarith : 0 ≤ logTwo N) _)

theorem r17Scale_bounds
    {N : ℝ} (hN : (2 : ℝ) ^ (256 : ℕ) ≤ N) :
    2 ≤ r17Scale N ∧ r17Scale N ≤ N / 2 := by
  have hL := r17_logTwo_ge_256 hN
  have hY : 2 ≤ r17Scale N := by
    have hs := r17_scale_ge_ceil_logTwo_add_fifteen hN
    have hc := Nat.le_ceil (logTwo N)
    change 2 ≤ N / (logTwo N) ^ 27
    linarith
  have hden : (2 : ℝ) ≤ (logTwo N) ^ (27 : ℕ) := by
    calc
      (2 : ℝ) ≤ logTwo N := by linarith
      _ = (logTwo N) ^ (1 : ℝ) :=
        (Real.rpow_one _).symm
      _ ≤ (logTwo N) ^ ((27 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le
          (by linarith : 1 ≤ logTwo N) (by norm_num)
      _ = (logTwo N) ^ (27 : ℕ) :=
        Real.rpow_natCast _ _
  have hdenpos : 0 < (logTwo N) ^ (27 : ℕ) :=
    pow_pos (by linarith : 0 < logTwo N) 27
  have hprod : r17Scale N * (logTwo N) ^ (27 : ℕ) = N := by
    unfold r17Scale
    exact div_mul_cancel₀ _ (ne_of_gt hdenpos)
  have hmul := mul_le_mul_of_nonneg_left hden
    (show 0 ≤ r17Scale N by linarith)
  rw [hprod] at hmul
  exact ⟨hY, by linarith only [hmul]⟩

theorem r17Scale_floor_lt
    {N : ℝ} (hN : (2 : ℝ) ^ (256 : ℕ) ≤ N) :
    Nat.floor (r17Scale N) < Nat.floor N := by
  rcases r17Scale_bounds hN with ⟨hY, hhalf⟩
  have hf := Nat.lt_floor_add_one N
  apply (Nat.floor_lt
    (show 0 ≤ r17Scale N by linarith)).2
  linarith only [hY, hhalf, hf]

theorem r17Profile_scale_contract
    {N : ℝ} (hN : (2 : ℝ) ^ (256 : ℕ) ≤ N) :
    3 * logTwo N * r17Profile (r17Scale N) ≤
      r17Profile N / 2 := by
  have hL := r17_logTwo_ge_256 hN
  have hL0 : 0 ≤ logTwo N := by linarith
  have hL1 : 1 ≤ logTwo N := by linarith
  rcases r17Scale_bounds hN with ⟨hY2, hYhalf⟩
  have hY0 : 0 ≤ r17Scale N := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hYN : r17Scale N ≤ N := by linarith
  have hlogY : 1 ≤ logTwo (r17Scale N) := by
    simpa only [logTwo_two] using
      (logTwo_mono (by norm_num : 0 < (2 : ℝ)) hY2)
  have hlogYN : logTwo (r17Scale N) ≤ logTwo N :=
    logTwo_mono (by linarith : 0 < r17Scale N) hYN
  have hdenpos : 0 < (logTwo N) ^ (27 : ℕ) :=
    pow_pos (by linarith : 0 < logTwo N) 27
  have hprod : r17Scale N * (logTwo N) ^ (27 : ℕ) = N := by
    unfold r17Scale
    exact div_mul_cancel₀ _ (ne_of_gt hdenpos)
  have hpow :
      (logTwo N) ^ (2 : ℕ) ≤
        ((logTwo N) ^ (27 : ℕ)) ^ (r17Exponent : ℝ) := by
    calc
      (logTwo N) ^ (2 : ℕ) =
          (logTwo N) ^ ((2 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ ≤ (logTwo N) ^ ((27 : ℝ) * r17Exponent) :=
        Real.rpow_le_rpow_of_exponent_le hL1
          (by norm_num [r17Exponent])
      _ = ((logTwo N) ^ (27 : ℕ)) ^ (r17Exponent : ℝ) :=
        Real.rpow_natCast_mul hL0 27 r17Exponent
  have hidentity :
      (r17Scale N) ^ (r17Exponent : ℝ) *
        ((logTwo N) ^ (27 : ℕ)) ^ (r17Exponent : ℝ) =
          N ^ (r17Exponent : ℝ) := by
    calc
      _ = (r17Scale N * (logTwo N) ^ (27 : ℕ)) ^
          (r17Exponent : ℝ) :=
        (Real.mul_rpow hY0 (pow_nonneg hL0 27)).symm
      _ = N ^ (r17Exponent : ℝ) := by rw [hprod]
  have hpower :
      (r17Scale N) ^ (r17Exponent : ℝ) *
        (logTwo N) ^ (2 : ℕ) ≤
          N ^ (r17Exponent : ℝ) := by
    calc
      _ ≤ (r17Scale N) ^ (r17Exponent : ℝ) *
          ((logTwo N) ^ (27 : ℕ)) ^ (r17Exponent : ℝ) :=
        mul_le_mul_of_nonneg_left hpow
          (Real.rpow_nonneg hY0 _)
      _ = N ^ (r17Exponent : ℝ) := hidentity
  have hlogfactor :
      (logTwo (r17Scale N)) ^ (162 / 5 : ℝ) ≤
        (logTwo N) ^ (162 / 5 : ℝ) :=
    Real.rpow_le_rpow (by linarith : 0 ≤ logTwo (r17Scale N))
      hlogYN (by norm_num)
  have hprofile :
      r17Profile (r17Scale N) * (logTwo N) ^ (2 : ℕ) ≤
        r17Profile N := by
    unfold r17Profile
    calc
      _ = ((r17Scale N) ^ (r17Exponent : ℝ) *
          (logTwo N) ^ (2 : ℕ)) *
            (logTwo (r17Scale N)) ^ (162 / 5 : ℝ) := by
        ring
      _ ≤ N ^ (r17Exponent : ℝ) *
          (logTwo N) ^ (162 / 5 : ℝ) :=
        mul_le_mul hpower hlogfactor
          (Real.rpow_nonneg
            (by linarith : 0 ≤ logTwo (r17Scale N)) _)
          (Real.rpow_nonneg hN0 _)
  have hcoef :
      6 * logTwo N ≤ (logTwo N) ^ (2 : ℕ) := by
    simpa only [pow_two] using
      (mul_le_mul_of_nonneg_right
        (show (6 : ℝ) ≤ logTwo N by linarith) hL0)
  have hweighted := mul_le_mul_of_nonneg_right hcoef
    (r17Profile_nonneg hY2)
  nlinarith only [hweighted, hprofile]

theorem escapingCount_explicit_bound
    {N : ℝ} (hN : 2 ≤ N) :
    (escapingCount N : ℝ) ≤
      (2 : ℝ) ^ (237 : ℕ) *
        N ^ (r17Exponent : ℝ) *
          (logTwo N) ^ (162 / 5 : ℝ) := by
  have hmain :
      ∀ n : ℕ, ∀ X : ℝ, Nat.floor X = n → 2 ≤ X →
        (escapingCount X : ℝ) ≤
          (2 : ℝ) ^ (237 : ℕ) * r17Profile X := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro X hx hX
        by_cases hsmall : X ≤ (2 : ℝ) ^ (256 : ℕ)
        · have hc := escapingCount_le_real
            (show 0 ≤ X by linarith)
          have hb := r17_base_bound hX hsmall
          simpa only [r17Profile, mul_assoc] using hc.trans hb
        · have hlarge : (2 : ℝ) ^ (256 : ℕ) ≤ X :=
            le_of_lt (lt_of_not_ge hsmall)
          have hY := (r17Scale_bounds hlarge).1
          have hfloor : Nat.floor (r17Scale X) < n := by
            rw [← hx]
            exact r17Scale_floor_lt hlarge
          have hIH := ih (Nat.floor (r17Scale X)) hfloor
            (r17Scale X) rfl hY
          have hrec :
              (escapingCount X : ℝ) ≤
                8 * r17Profile X +
                  3 * logTwo X * (escapingCount (r17Scale X) : ℝ) := by
            simpa only [r17Profile, r17Scale, mul_assoc] using
              r17_escape_recursion_large hlarge
          have hL := r17_logTwo_ge_256 hlarge
          have hIHmul := mul_le_mul_of_nonneg_left hIH
            (show 0 ≤ 3 * logTwo X by linarith)
          have hC0 : 0 ≤ (2 : ℝ) ^ (237 : ℕ) := by
            positivity
          have hcontract := mul_le_mul_of_nonneg_left
            (r17Profile_scale_contract hlarge) hC0
          have hC : (16 : ℝ) ≤ (2 : ℝ) ^ (237 : ℕ) := by
            norm_num
          have hallow := mul_le_mul_of_nonneg_right hC
            (r17Profile_nonneg hX)
          nlinarith only [hrec, hIHmul, hcontract, hallow]
  simpa only [r17Profile, mul_assoc] using
    hmain (Nat.floor N) N rfl hN



theorem oneOrbit_take_add_of_prefix :
    ∀ (w : List Letter) (i : ℕ) (u : List Letter),
      i ≤ w.length → List.IsPrefix u (w.drop i) →
        w.take (i + u.length) = w.take i ++ u := by
  intro w i
  induction i generalizing w with
  | zero =>
      intro u _ hp
      rcases hp with ⟨t, rfl⟩
      simp
  | succ i ih =>
      intro u hi hp
      cases w with
      | nil =>
          simp at hi
      | cons a w =>
          have hi' : i ≤ w.length := by
            simpa using hi
          have hp' : List.IsPrefix u (w.drop i) := by
            simpa using hp
          have hrec := ih (w := w) (u := u) hi' hp'
          simp [Nat.succ_add, hrec]

theorem oneOrbit_cutClock_strict
    {w : List Letter} {i j : ℕ}
    (hij : i < j) (hj : j ≤ w.length) :
    wordClock (w.take i) < wordClock (w.take j) := by
  let u := (w.drop i).take (j - i)
  have hrem : j - i ≤ (w.drop i).length := by
    simp only [List.length_drop]
    omega
  have hprefix : List.IsPrefix u (w.drop i) := by
    exact List.take_prefix (j - i) (w.drop i)
  have hlen : u.length = j - i := by
    unfold u
    exact List.length_take_of_le hrem
  have hune : u ≠ [] := by
    intro hu
    have : u.length = 0 := by simp [hu]
    omega
  have htake := oneOrbit_take_add_of_prefix w i u (by omega) hprefix
  have hsum : i + u.length = j := by
    omega
  have htake' : w.take j = w.take i ++ u := by
    rw [← hsum]
    exact htake
  rw [htake', wordClock_append]
  have hpos := wordClock_pos hune
  omega

theorem oneOrbit_cutClock_injective
    {w : List Letter} {i j : ℕ}
    (hi : i ≤ w.length) (hj : j ≤ w.length)
    (heq : wordClock (w.take i) = wordClock (w.take j)) :
    i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((ne_of_lt (oneOrbit_cutClock_strict hij hj)) heq)
  · exact hij
  · exact False.elim ((ne_of_gt (oneOrbit_cutClock_strict hij hi)) heq)

theorem oneOrbit_cutClock_add_remaining (w : List Letter) (i : ℕ) :
    wordClock (w.take i) + wordClock (w.drop i) = wordClock w := by
  calc
    wordClock (w.take i) + wordClock (w.drop i) =
        wordClock (w.take i ++ w.drop i) := by
          rw [wordClock_append]
    _ = wordClock w := by rw [List.take_append_drop]

theorem oneOrbit_remainingClock_strict
    {w : List Letter} {i j : ℕ}
    (hij : i < j) (hj : j ≤ w.length) :
    wordClock (w.drop j) < wordClock (w.drop i) := by
  have hcut := oneOrbit_cutClock_strict hij hj
  have hi := oneOrbit_cutClock_add_remaining w i
  have hj' := oneOrbit_cutClock_add_remaining w j
  omega

def oneOrbitCutoffWord (h : ℕ) (w : List Letter) (i : ℕ) : List Letter :=
  if hi : i ≤ w.length ∧ h ≤ wordClock (w.drop i) then
    Classical.choose (existsUnique_clockCutoff_prefix hi.2)
  else
    []

theorem oneOrbitCutoffWord_spec
    {h : ℕ} {w : List Letter} {i : ℕ}
    (hi : i ≤ w.length) (hfuture : h ≤ wordClock (w.drop i)) :
    oneOrbitCutoffWord h w i ∈ clockCutoffWords h ∧
      List.IsPrefix (oneOrbitCutoffWord h w i) (w.drop i) := by
  unfold oneOrbitCutoffWord
  rw [dif_pos ⟨hi, hfuture⟩]
  exact (Classical.choose_spec
    (existsUnique_clockCutoff_prefix hfuture)).1

def oneOrbitCutoffEnd (h : ℕ) (w : List Letter) (i : ℕ) : ℕ :=
  i + (oneOrbitCutoffWord h w i).length

theorem oneOrbitCutoffEnd_le
    {h : ℕ} {w : List Letter} {i : ℕ}
    (hi : i ≤ w.length) (hfuture : h ≤ wordClock (w.drop i)) :
    oneOrbitCutoffEnd h w i ≤ w.length := by
  have hp := (oneOrbitCutoffWord_spec hi hfuture).2.length_le
  simp only [List.length_drop] at hp
  unfold oneOrbitCutoffEnd
  omega

theorem oneOrbitCutState_cutoffEnd
    {h : ℕ} {w : List Letter} {x i : ℕ}
    (hi : i ≤ w.length) (hfuture : h ≤ wordClock (w.drop i)) :
    oneOrbitCutState w x (oneOrbitCutoffEnd h w i) =
      walk (oneOrbitCutoffWord h w i) (oneOrbitCutState w x i) := by
  have hp := (oneOrbitCutoffWord_spec hi hfuture).2
  unfold oneOrbitCutState oneOrbitCutoffEnd
  rw [oneOrbit_take_add_of_prefix w i
      (oneOrbitCutoffWord h w i) hi hp,
    walk_append]

theorem oneOrbit_cutClock_cutoffEnd
    {h : ℕ} {w : List Letter} {i : ℕ}
    (hi : i ≤ w.length) (hfuture : h ≤ wordClock (w.drop i)) :
    wordClock (w.take (oneOrbitCutoffEnd h w i)) =
      wordClock (w.take i) + wordClock (oneOrbitCutoffWord h w i) := by
  have hp := (oneOrbitCutoffWord_spec hi hfuture).2
  unfold oneOrbitCutoffEnd
  rw [oneOrbit_take_add_of_prefix w i
      (oneOrbitCutoffWord h w i) hi hp,
    wordClock_append]

theorem oneOrbit_suffix_successful
    {w : List Letter} {x i : ℕ}
    (hw : Successful w x) :
    Successful (w.drop i) (oneOrbitCutState w x i) := by
  have hall : Successful (w.take i ++ w.drop i) x := by
    simpa only [List.take_append_drop] using hw
  simpa only [oneOrbitCutState] using successful_suffix hall

theorem oneOrbit_cutoff_successful
    {h : ℕ} {w : List Letter} {x i : ℕ}
    (hw : Successful w x) (hi : i ≤ w.length)
    (hfuture : h ≤ wordClock (w.drop i)) :
    Successful (oneOrbitCutoffWord h w i) (oneOrbitCutState w x i) := by
  exact successful_prefix_of_isPrefix
    (oneOrbitCutoffWord_spec hi hfuture).2
    (oneOrbit_suffix_successful (w := w) (x := x) (i := i) hw)


theorem mem_oneOrbitLowCuts
    {H : ℝ} {w : List Letter} {x i : ℕ} :
    i ∈ oneOrbitLowCuts H w x ↔
      i ≤ w.length ∧ (oneOrbitCutState w x i : ℝ) ≤ H := by
  classical
  simp [oneOrbitLowCuts]

def oneOrbitLowStates (H : ℝ) (w : List Letter) (x : ℕ) : Finset ℕ := by
  classical
  exact (oneOrbitLowCuts H w x).image (oneOrbitCutState w x)

theorem oneOrbitLowStates_card
    {H : ℝ} {w : List Letter} {x : ℕ}
    (hdist : OneOrbitCutStatesDistinct w x) :
    (oneOrbitLowStates H w x).card = (oneOrbitLowCuts H w x).card := by
  classical
  unfold oneOrbitLowStates
  apply Finset.card_image_of_injOn
  intro i hi j hj heq
  exact hdist
    (mem_oneOrbitLowCuts.mp hi).1
    (mem_oneOrbitLowCuts.mp hj).1 heq

def oneOrbitInteriorCuts (h : ℕ) (H : ℝ)
    (w : List Letter) (x : ℕ) : Finset ℕ := by
  classical
  exact (oneOrbitLowCuts H w x).filter
    (fun i => h ≤ wordClock (w.drop i))

def oneOrbitTerminalCuts (h : ℕ) (H : ℝ)
    (w : List Letter) (x : ℕ) : Finset ℕ := by
  classical
  exact (oneOrbitLowCuts H w x).filter
    (fun i => wordClock (w.drop i) < h)

def oneOrbitHeightScale : ℝ := (2 : ℝ) ^ (80 : ℕ)

def oneOrbitGoodCuts (h : ℕ) (H : ℝ)
    (w : List Letter) (x : ℕ) : Finset ℕ := by
  classical
  exact (oneOrbitInteriorCuts h H w x).filter (fun i =>
    H / oneOrbitHeightScale <
      (oneOrbitCutState w x (oneOrbitCutoffEnd h w i) : ℝ))

def oneOrbitBadCuts (h : ℕ) (H : ℝ)
    (w : List Letter) (x : ℕ) : Finset ℕ := by
  classical
  exact (oneOrbitInteriorCuts h H w x).filter (fun i =>
    (oneOrbitCutState w x (oneOrbitCutoffEnd h w i) : ℝ) ≤
      H / oneOrbitHeightScale)

theorem mem_oneOrbitInteriorCuts
    {h : ℕ} {H : ℝ} {w : List Letter} {x i : ℕ} :
    i ∈ oneOrbitInteriorCuts h H w x ↔
      i ≤ w.length ∧ (oneOrbitCutState w x i : ℝ) ≤ H ∧
        h ≤ wordClock (w.drop i) := by
  classical
  simp only [oneOrbitInteriorCuts, Finset.mem_filter, mem_oneOrbitLowCuts]
  tauto

theorem mem_oneOrbitTerminalCuts
    {h : ℕ} {H : ℝ} {w : List Letter} {x i : ℕ} :
    i ∈ oneOrbitTerminalCuts h H w x ↔
      i ≤ w.length ∧ (oneOrbitCutState w x i : ℝ) ≤ H ∧
        wordClock (w.drop i) < h := by
  classical
  simp only [oneOrbitTerminalCuts, Finset.mem_filter, mem_oneOrbitLowCuts]
  tauto

theorem mem_oneOrbitGoodCuts
    {h : ℕ} {H : ℝ} {w : List Letter} {x i : ℕ} :
    i ∈ oneOrbitGoodCuts h H w x ↔
      i ≤ w.length ∧ (oneOrbitCutState w x i : ℝ) ≤ H ∧
        h ≤ wordClock (w.drop i) ∧
        H / oneOrbitHeightScale <
          (oneOrbitCutState w x (oneOrbitCutoffEnd h w i) : ℝ) := by
  classical
  simp only [oneOrbitGoodCuts, Finset.mem_filter, mem_oneOrbitInteriorCuts]
  tauto

theorem mem_oneOrbitBadCuts
    {h : ℕ} {H : ℝ} {w : List Letter} {x i : ℕ} :
    i ∈ oneOrbitBadCuts h H w x ↔
      i ≤ w.length ∧ (oneOrbitCutState w x i : ℝ) ≤ H ∧
        h ≤ wordClock (w.drop i) ∧
        (oneOrbitCutState w x (oneOrbitCutoffEnd h w i) : ℝ) ≤
          H / oneOrbitHeightScale := by
  classical
  simp only [oneOrbitBadCuts, Finset.mem_filter, mem_oneOrbitInteriorCuts]
  tauto

theorem oneOrbitTerminalCuts_card_le
    (h : ℕ) (H : ℝ) (w : List Letter) (x : ℕ) :
    (oneOrbitTerminalCuts h H w x).card ≤ h := by
  classical
  let f : ℕ → ℕ := fun i => wordClock (w.drop i)
  have hmaps : Set.MapsTo f
      (oneOrbitTerminalCuts h H w x) (Finset.range h) := by
    intro i hi
    change wordClock (w.drop i) ∈ Finset.range h
    exact Finset.mem_range.mpr (mem_oneOrbitTerminalCuts.mp hi).2.2
  have hinj : Set.InjOn f (oneOrbitTerminalCuts h H w x) := by
    intro i hi j hj heq
    change wordClock (w.drop i) = wordClock (w.drop j) at heq
    rcases lt_trichotomy i j with hij | hij | hij
    · have hs := oneOrbit_remainingClock_strict hij
        (mem_oneOrbitTerminalCuts.mp hj).1
      omega
    · exact hij
    · have hs := oneOrbit_remainingClock_strict hij
        (mem_oneOrbitTerminalCuts.mp hi).1
      omega
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simpa only [Finset.card_range] using hcard

theorem occupation_log_two_gt_seventeen_twentyfive :
    (17 : ℝ) / 25 < Real.log 2 := by
  have hp : ((50 : ℝ) / 49) ^ (34 : ℕ) < 2 := by
    norm_num
  have hh := Real.log_lt_log
    (by positivity : 0 < ((50 : ℝ) / 49) ^ (34 : ℕ)) hp
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hb := Real.one_sub_inv_le_log_of_pos
    (by norm_num : 0 < (50 : ℝ) / 49)
  norm_num at hb
  nlinarith only [hh, hb]

theorem occupation_three_pow_971_lt_two_pow_1539 :
    (3 : ℕ) ^ (971 : ℕ) < 2 ^ (1539 : ℕ) := by
  rw [show (971 : ℕ) = 256 + 256 + 256 + 203 by norm_num,
    show (1539 : ℕ) = 256 + 256 + 256 + 256 + 256 + 256 + 3 by norm_num]
  simp only [pow_add]
  norm_num

theorem occupation_logTwo_three_lt_1539_971 :
    logTwo 3 < (1539 : ℝ) / 971 := by
  have hp : (3 : ℝ) ^ (971 : ℕ) < (2 : ℝ) ^ (1539 : ℕ) := by
    exact_mod_cast occupation_three_pow_971_lt_two_pow_1539
  have hh := logTwo_pow_lt (by norm_num : 0 < (3 : ℝ)) hp
  norm_num only [Nat.cast_ofNat] at hh
  nlinarith only [hh]

theorem occupation_weightB_sharp_power :
    (1 : ℝ) < cutoffWeightB ^ (180 : ℕ) * (2 : ℝ) ^ (247 : ℕ) := by
  norm_num [cutoffWeightB]

theorem occupation_logWeightB_lower :
    -(247 : ℝ) / 180 < logTwo cutoffWeightB := by
  have hq : 0 < cutoffWeightB := by
    norm_num [cutoffWeightB]
  have hh := logTwo_lt (by norm_num : 0 < (1 : ℝ))
    occupation_weightB_sharp_power
  rw [r17_logTwo_one,
    logTwo_mul (pow_pos hq 180) (by positivity : 0 < (2 : ℝ) ^ (247 : ℕ)),
    logTwo_pow, logTwo_pow, logTwo_two] at hh
  norm_num only [Nat.cast_ofNat, mul_one] at hh
  linarith only [hh]

def occupationLogError : ℝ := r17LogError 808

theorem occupationLogError_small :
    r17Tilt * occupationLogError < (19 : ℝ) / 100000 := by
  have hlog := occupation_log_two_gt_seventeen_twentyfive
  unfold occupationLogError r17LogError r17Tilt
  rw [show
      (6 / 5 : ℝ) * ((((7 : ℝ) / 81) / 808) / Real.log 2) =
        (((6 / 5 : ℝ) * (((7 : ℝ) / 81) / 808)) / Real.log 2) by ring]
  apply (div_lt_iff₀ log_two_pos).2
  nlinarith only [hlog]

theorem occupation_step_log_bound
    {a : Letter} {x : ℕ} (hg : Guard a x) :
    logTwo (step a x : ℝ) - logTwo (x : ℝ) ≤
      logTwo (r17Multiplier a) + occupationLogError := by
  have hx := guarded_input_lower_bound a x hg
  exact r17_step_log_bound hg (by norm_num)
    (by exact_mod_cast (show (808 : ℕ) < x by omega))

theorem occupation_branch_slack (a : Letter) :
    r17Tilt * logTwo (r17Multiplier a) + (19 : ℝ) / 100000 ≤
      logTwo (r17LetterWeight a) +
        r17Exponent * (bitClock a : ℝ) := by
  cases a with
  | A =>
      have h3 := logTwo_three_lt_485_306
      have hq := r17LogWeightA_lower
      rw [r17Multiplier_log]
      norm_num [r17Tilt, r17LetterWeight, r17Exponent,
        ternaryClock, bitClock] at hq ⊢
      linarith only [h3, hq]
  | B =>
      have h3 := occupation_logTwo_three_lt_1539_971
      have hq := occupation_logWeightB_lower
      rw [r17Multiplier_log]
      norm_num [r17Tilt, r17LetterWeight, r17Exponent,
        ternaryClock, bitClock] at hq ⊢
      linarith only [h3, hq]

theorem occupation_branch_log_weight
    {a : Letter} {x : ℕ} (hg : Guard a x) :
    r17Tilt * (logTwo (step a x : ℝ) - logTwo (x : ℝ)) ≤
      logTwo (r17LetterWeight a) +
        r17Exponent * (bitClock a : ℝ) := by
  have hs := occupation_step_log_bound hg
  have hsmul := mul_le_mul_of_nonneg_left hs r17Tilt_nonneg
  have herr := occupationLogError_small
  have hslack := occupation_branch_slack a
  nlinarith only [hsmul, herr, hslack]

theorem occupation_word_log_weight
    {w : List Letter} {x : ℕ} (hw : Successful w x) :
    r17Tilt * (logTwo (walk w x : ℝ) - logTwo (x : ℝ)) ≤
      logTwo (cutoffWordWeight cutoffWeightA cutoffWeightB w) +
        r17Exponent * (wordClock w : ℝ) := by
  induction w generalizing x with
  | nil =>
      simp [walk, cutoffWordWeight, wordClock, logTwo]
  | cons a w ih =>
      have ht := ih (x := step a x) (successful_tail hw)
      have hb := occupation_branch_log_weight hw.2.1
      have hweightPos :
          0 < cutoffWordWeight cutoffWeightA cutoffWeightB w :=
        cutoffWordWeight_pos
          (by norm_num [cutoffWeightA])
          (by norm_num [cutoffWeightB]) w
      have hlogWeight :
          logTwo (cutoffWordWeight cutoffWeightA cutoffWeightB (a :: w)) =
            logTwo (r17LetterWeight a) +
              logTwo (cutoffWordWeight cutoffWeightA cutoffWeightB w) := by
        rw [r17_wordWeight_cons,
          logTwo_mul (r17LetterWeight_pos a) hweightPos]
      simp only [walk, wordClock, Nat.cast_add, hlogWeight]
      nlinarith only [ht, hb]

theorem oneOrbitHeightScale_pos : 0 < oneOrbitHeightScale := by
  norm_num [oneOrbitHeightScale]

theorem logTwo_oneOrbitHeightScale : logTwo oneOrbitHeightScale = 80 := by
  unfold oneOrbitHeightScale
  rw [logTwo_pow, logTwo_two]
  norm_num

theorem oneOrbit_good_cutoff_weight_lower
    {H : ℝ} {h y : ℕ} {u : List Letter}
    (hH : 1 ≤ H) (hy : (y : ℝ) ≤ H)
    (hh : h = Nat.ceil (logTwo H))
    (hu : u ∈ clockCutoffWords h)
    (hs : Successful u y)
    (hend : H / oneOrbitHeightScale < (walk u y : ℝ)) :
    (2 : ℝ) ^ (-98 - r17Exponent * logTwo H) ≤
      cutoffWordWeight cutoffWeightA cutoffWeightB u := by
  have hHpos : 0 < H := by linarith
  have hypos : 0 < (y : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < (9 : ℕ))
      (native_ge_nine hs.1))
  have hendpos : 0 < (walk u y : ℝ) := by
    have hn := native_ge_nine (successful_endpoint u y hs)
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < (9 : ℕ)) hn)
  have hlogEnd := logTwo_lt
    (div_pos hHpos oneOrbitHeightScale_pos) hend
  rw [logTwo_div hHpos oneOrbitHeightScale_pos,
    logTwo_oneOrbitHeightScale] at hlogEnd
  have hlogStart := logTwo_mono hypos hy
  have hgap :
      -80 < logTwo (walk u y : ℝ) - logTwo (y : ℝ) := by
    linarith only [hlogEnd, hlogStart]
  have hgrowth := occupation_word_log_weight hs
  have hclockNat := (mem_clockCutoffWords_clock_bounds hu).2
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ logTwo H by
      rw [← r17_logTwo_one]
      exact logTwo_mono (by norm_num) hH)
  have hclockR : (wordClock u : ℝ) ≤ (h : ℝ) + 15 := by
    exact_mod_cast hclockNat
  rw [hh] at hclockR
  have hclock : (wordClock u : ℝ) < logTwo H + 16 := by
    linarith only [hclockR, hceil]
  have hgapMul := mul_lt_mul_of_pos_left hgap r17Tilt_pos
  have hclockMul := mul_lt_mul_of_pos_left hclock r17Exponent_pos
  have hconst :
      16 * r17Exponent + 80 * r17Tilt < 98 := by
    norm_num [r17Exponent, r17Tilt]
  apply two_rpow_le_of_le_logTwo
    (cutoffWordWeight_pos
      (by norm_num [cutoffWeightA])
      (by norm_num [cutoffWeightB]) u)
  nlinarith only [hgrowth, hgapMul, hclockMul, hconst]

theorem oneOrbitGoodCuts_card_le
    {H : ℝ} {w : List Letter} {x : ℕ}
    (hH : 1 ≤ H) (hw : Successful w x)
    (hdist : OneOrbitCutStatesDistinct w x) :
    ((oneOrbitGoodCuts (Nat.ceil (logTwo H)) H w x).card : ℝ) ≤
      (2 : ℝ) ^ (98 : ℕ) * H ^ (r17Exponent : ℝ) := by
  classical
  let h := Nat.ceil (logTwo H)
  let G := oneOrbitGoodCuts h H w x
  let S := G.image (oneOrbitCutState w x)
  let δ : ℝ := (2 : ℝ) ^ (-98 - r17Exponent * logTwo H)
  have hHpos : 0 < H := by linarith
  have hδ : 0 < δ := by
    unfold δ
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hSCard : S.card = G.card := by
    unfold S
    apply Finset.card_image_of_injOn
    intro i hi j hj heq
    exact hdist
      (mem_oneOrbitGoodCuts.mp hi).1
      (mem_oneOrbitGoodCuts.mp hj).1 heq
  have hbound : (S.card : ℝ) ≤ 1 / δ := by
    apply successful_cutoff_weighted_card_le
      (N := Nat.floor H) (h := h) (S := S)
      (floor_lt_cylinder_at_ceil_logTwo hHpos.le) hδ
    intro y hyS
    rcases Finset.mem_image.mp hyS with ⟨i, hiG, rfl⟩
    rcases mem_oneOrbitGoodCuts.mp hiG with
      ⟨hi, hlow, hfuture, hhigh⟩
    have hspec := oneOrbitCutoffWord_spec hi hfuture
    have hsuccess := oneOrbit_cutoff_successful hw hi hfuture
    refine ⟨(Nat.le_floor_iff hHpos.le).2 hlow,
      oneOrbitCutoffWord h w i, hspec.1, hsuccess, ?_⟩
    apply oneOrbit_good_cutoff_weight_lower hH hlow rfl hspec.1 hsuccess
    rw [← oneOrbitCutState_cutoffEnd hi hfuture]
    exact hhigh
  have hrecip :
      1 / δ = (2 : ℝ) ^ (98 : ℕ) * H ^ (r17Exponent : ℝ) := by
    unfold δ
    rw [show -98 - r17Exponent * logTwo H =
        -(98 + r17Exponent * logTwo H) by ring,
      one_div_two_rpow_neg,
      Real.rpow_add (by norm_num : 0 < (2 : ℝ))
        98 (r17Exponent * logTwo H),
      two_rpow_mul_logTwo hHpos r17Exponent]
    norm_num
  calc
    ((oneOrbitGoodCuts (Nat.ceil (logTwo H)) H w x).card : ℝ) =
        (S.card : ℝ) := by
          change (G.card : ℝ) = (S.card : ℝ)
          exact_mod_cast hSCard.symm
    _ ≤ 1 / δ := hbound
    _ = (2 : ℝ) ^ (98 : ℕ) * H ^ (r17Exponent : ℝ) := hrecip

def oneOrbitBadTag (h : ℕ) (w : List Letter) (x i : ℕ) : ℕ × ℕ :=
  (wordClock (oneOrbitCutoffWord h w i) - h,
    oneOrbitCutState w x (oneOrbitCutoffEnd h w i))

theorem oneOrbitBadCuts_card_le
    {h : ℕ} {H : ℝ} {w : List Letter} {x : ℕ}
    (_hw : Successful w x) (hdist : OneOrbitCutStatesDistinct w x) :
    (oneOrbitBadCuts h H w x).card ≤
      16 * (oneOrbitLowCuts (H / oneOrbitHeightScale) w x).card := by
  classical
  let T := (Finset.range 16).product
    (oneOrbitLowStates (H / oneOrbitHeightScale) w x)
  have hmaps : Set.MapsTo (oneOrbitBadTag h w x)
      (oneOrbitBadCuts h H w x) T := by
    intro i hiBad
    rcases mem_oneOrbitBadCuts.mp hiBad with
      ⟨hi, _, hfuture, hend⟩
    have hspec := oneOrbitCutoffWord_spec hi hfuture
    have hbounds := mem_clockCutoffWords_clock_bounds hspec.1
    change oneOrbitBadTag h w x i ∈ T
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_range.mpr
      unfold oneOrbitBadTag
      dsimp
      omega
    · apply Finset.mem_image.mpr
      refine ⟨oneOrbitCutoffEnd h w i, ?_, rfl⟩
      apply mem_oneOrbitLowCuts.mpr
      exact ⟨oneOrbitCutoffEnd_le hi hfuture, hend⟩
  have hinj : Set.InjOn (oneOrbitBadTag h w x)
      (oneOrbitBadCuts h H w x) := by
    intro i hiBad j hjBad htag
    rcases mem_oneOrbitBadCuts.mp hiBad with
      ⟨hi, _, hfuturei, _⟩
    rcases mem_oneOrbitBadCuts.mp hjBad with
      ⟨hj, _, hfuturej, _⟩
    have hsI := oneOrbitCutoffWord_spec hi hfuturei
    have hsJ := oneOrbitCutoffWord_spec hj hfuturej
    have hbI := mem_clockCutoffWords_clock_bounds hsI.1
    have hbJ := mem_clockCutoffWords_clock_bounds hsJ.1
    have hfirst := congrArg Prod.fst htag
    have hsecond := congrArg Prod.snd htag
    simp only [oneOrbitBadTag] at hfirst hsecond
    have hclockWord :
        wordClock (oneOrbitCutoffWord h w i) =
          wordClock (oneOrbitCutoffWord h w j) := by
      omega
    have hendi := oneOrbitCutoffEnd_le hi hfuturei
    have hendj := oneOrbitCutoffEnd_le hj hfuturej
    have hendEq : oneOrbitCutoffEnd h w i = oneOrbitCutoffEnd h w j :=
      hdist hendi hendj hsecond
    have hclockI := oneOrbit_cutClock_cutoffEnd hi hfuturei
    have hclockJ := oneOrbit_cutClock_cutoffEnd hj hfuturej
    have hstartClock : wordClock (w.take i) = wordClock (w.take j) := by
      rw [hendEq] at hclockI
      omega
    exact oneOrbit_cutClock_injective hi hj hstartClock
  have hcard := Finset.card_le_card_of_injOn
    (oneOrbitBadTag h w x) hmaps hinj
  calc
    (oneOrbitBadCuts h H w x).card ≤ T.card := hcard
    _ = 16 * (oneOrbitLowStates
        (H / oneOrbitHeightScale) w x).card := by
          simp [T]
    _ = 16 * (oneOrbitLowCuts
        (H / oneOrbitHeightScale) w x).card := by
          rw [oneOrbitLowStates_card hdist]

theorem oneOrbitLowCuts_subset_split
    (h : ℕ) (H : ℝ) (w : List Letter) (x : ℕ) :
    oneOrbitLowCuts H w x ⊆
      oneOrbitTerminalCuts h H w x ∪
        (oneOrbitGoodCuts h H w x ∪ oneOrbitBadCuts h H w x) := by
  classical
  intro i hi
  rcases mem_oneOrbitLowCuts.mp hi with ⟨hibound, hilow⟩
  by_cases hfuture : h ≤ wordClock (w.drop i)
  · by_cases hhigh :
        H / oneOrbitHeightScale <
          (oneOrbitCutState w x (oneOrbitCutoffEnd h w i) : ℝ)
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_union.mpr
      left
      exact mem_oneOrbitGoodCuts.mpr
        ⟨hibound, hilow, hfuture, hhigh⟩
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_union.mpr
      right
      exact mem_oneOrbitBadCuts.mpr
        ⟨hibound, hilow, hfuture, le_of_not_gt hhigh⟩
  · apply Finset.mem_union.mpr
    left
    exact mem_oneOrbitTerminalCuts.mpr
      ⟨hibound, hilow, Nat.lt_of_not_ge hfuture⟩

theorem oneOrbitLowCuts_card_split
    (h : ℕ) (H : ℝ) (w : List Letter) (x : ℕ) :
    (oneOrbitLowCuts H w x).card ≤
      (oneOrbitTerminalCuts h H w x).card +
        (oneOrbitGoodCuts h H w x).card +
          (oneOrbitBadCuts h H w x).card := by
  have hsub := Finset.card_le_card
    (oneOrbitLowCuts_subset_split h H w x)
  have houter := Finset.card_union_le
    (oneOrbitTerminalCuts h H w x)
    (oneOrbitGoodCuts h H w x ∪ oneOrbitBadCuts h H w x)
  have hinner := Finset.card_union_le
    (oneOrbitGoodCuts h H w x) (oneOrbitBadCuts h H w x)
  omega

theorem oneOrbit_ceil_logTwo_le
    {H : ℝ} (hH : 1 ≤ H) :
    (Nat.ceil (logTwo H) : ℝ) ≤
      32 * H ^ (r17Exponent : ℝ) := by
  have hH0 : 0 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  have hpow0 : 0 ≤ H ^ (r17Exponent : ℝ) :=
    Real.rpow_nonneg hH0 _
  have hpow1 : 1 ≤ H ^ (r17Exponent : ℝ) :=
    Real.one_le_rpow hH (by norm_num [r17Exponent])
  have hraw := Real.log_le_rpow_div hH0 r17Exponent_pos
  have hlogmul := mul_le_mul_of_nonneg_right
    occupation_log_two_gt_seventeen_twentyfive.le hpow0
  have hL : logTwo H ≤ 20 * H ^ (r17Exponent : ℝ) := by
    unfold logTwo
    apply (div_le_iff₀ log_two_pos).2
    simp only [r17Exponent] at hraw hlogmul hpow0 ⊢
    linarith only [hraw, hlogmul, hpow0]
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ logTwo H by
      rw [← r17_logTwo_one]
      exact logTwo_mono (by norm_num) hH)
  nlinarith only [hL, hceil, hpow1]

theorem oneOrbitLowCuts_eq_empty_of_lt_nine
    {H : ℝ} {w : List Letter} {x : ℕ}
    (hw : Successful w x) (hH : H < 9) :
    oneOrbitLowCuts H w x = ∅ := by
  classical
  ext i
  constructor
  · intro hi
    rcases mem_oneOrbitLowCuts.mp hi with ⟨_, hilow⟩
    have hp := successful_prefix_of_isPrefix (List.take_prefix i w) hw
    have hn := native_ge_nine (successful_endpoint (w.take i) x hp)
    have hnR : (9 : ℝ) ≤ (oneOrbitCutState w x i : ℝ) := by
      unfold oneOrbitCutState
      exact_mod_cast hn
    exact False.elim (by linarith)
  · intro hi
    simp at hi

theorem oneOrbit_occupation_recursion
    {H : ℝ} {w : List Letter} {x : ℕ}
    (hH : 1 ≤ H) (hw : Successful w x)
    (hdist : OneOrbitCutStatesDistinct w x) :
    ((oneOrbitLowCuts H w x).card : ℝ) ≤
      ((2 : ℝ) ^ (98 : ℕ) + 32) * H ^ (r17Exponent : ℝ) +
        16 * ((oneOrbitLowCuts (H / oneOrbitHeightScale) w x).card : ℝ) := by
  let h := Nat.ceil (logTwo H)
  have hsplit := oneOrbitLowCuts_card_split h H w x
  have hterm := oneOrbitTerminalCuts_card_le h H w x
  have hgood := oneOrbitGoodCuts_card_le hH hw hdist
  have hbad := oneOrbitBadCuts_card_le
    (h := h) (H := H) hw hdist
  have hceil := oneOrbit_ceil_logTwo_le hH
  have hsplitR :
      ((oneOrbitLowCuts H w x).card : ℝ) ≤
        ((oneOrbitTerminalCuts h H w x).card : ℝ) +
          ((oneOrbitGoodCuts h H w x).card : ℝ) +
            ((oneOrbitBadCuts h H w x).card : ℝ) := by
    exact_mod_cast hsplit
  have htermR :
      ((oneOrbitTerminalCuts h H w x).card : ℝ) ≤ h := by
    exact_mod_cast hterm
  have hbadR :
      ((oneOrbitBadCuts h H w x).card : ℝ) ≤
        16 * ((oneOrbitLowCuts (H / oneOrbitHeightScale) w x).card : ℝ) := by
    exact_mod_cast hbad
  change ((oneOrbitLowCuts H w x).card : ℝ) ≤ _
  nlinarith only [hsplitR, htermR, hgood, hbadR, hceil]

theorem oneOrbitHeightScale_ge_two : (2 : ℝ) ≤ oneOrbitHeightScale := by
  norm_num [oneOrbitHeightScale]

theorem oneOrbitHeightScale_rpow_ge_thirty_two :
    (32 : ℝ) ≤ oneOrbitHeightScale ^ (r17Exponent : ℝ) := by
  unfold oneOrbitHeightScale
  calc
    (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    _ = (2 : ℝ) ^ (5 : ℝ) :=
      (Real.rpow_natCast (2 : ℝ) 5).symm
    _ ≤ (2 : ℝ) ^ ((80 : ℝ) * r17Exponent) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by norm_num [r17Exponent])
    _ = ((2 : ℝ) ^ (80 : ℕ)) ^ (r17Exponent : ℝ) :=
      Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ))
        80 r17Exponent

theorem oneOrbit_scale_contraction
    {H : ℝ} (hH : 0 ≤ H) :
    16 * (H / oneOrbitHeightScale) ^ (r17Exponent : ℝ) ≤
      H ^ (r17Exponent : ℝ) / 2 := by
  have hscale0 : 0 ≤ oneOrbitHeightScale := oneOrbitHeightScale_pos.le
  have hpowH : 0 ≤ H ^ (r17Exponent : ℝ) :=
    Real.rpow_nonneg hH _
  have hpowScale : 0 < oneOrbitHeightScale ^ (r17Exponent : ℝ) :=
    Real.rpow_pos_of_pos oneOrbitHeightScale_pos _
  have hdiv := div_le_div_of_nonneg_left hpowH
    (by norm_num : 0 < (32 : ℝ))
    oneOrbitHeightScale_rpow_ge_thirty_two
  rw [Real.div_rpow hH hscale0] at ⊢
  have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : 0 ≤ (16 : ℝ))
  nlinarith only [hmul]


theorem oneOrbit_local_charge_le_half
    {H : ℝ} (hH : 1 ≤ H) :
    ((2 : ℝ) ^ (98 : ℕ) + 32) * H ^ (r17Exponent : ℝ) ≤
      oneOrbitOccupationConstant * H ^ (r17Exponent : ℝ) / 2 := by
  have hpow : 0 ≤ H ^ (r17Exponent : ℝ) :=
    Real.rpow_nonneg (by linarith) _
  have hc :
      (2 : ℝ) ^ (98 : ℕ) + 32 ≤ oneOrbitOccupationConstant / 2 := by
    norm_num [oneOrbitOccupationConstant]
  nlinarith only [hpow, hc]

theorem one_orbit_occupation_bound
    {H : ℝ} {w : List Letter} {x : ℕ}
    (hH : 1 ≤ H) (hw : Successful w x)
    (hdist : OneOrbitCutStatesDistinct w x) :
    ((oneOrbitLowCuts H w x).card : ℝ) ≤
      oneOrbitOccupationConstant * H ^ (r17Exponent : ℝ) := by
  have hmain :
      ∀ n : ℕ, ∀ Y : ℝ, Nat.floor Y = n → 1 ≤ Y →
        ((oneOrbitLowCuts Y w x).card : ℝ) ≤
          oneOrbitOccupationConstant * Y ^ (r17Exponent : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro Y hfloor hY
        have hrec := oneOrbit_occupation_recursion hY hw hdist
        have hlocal := oneOrbit_local_charge_le_half hY
        by_cases hsmall : Y / oneOrbitHeightScale < 1
        · have hempty := oneOrbitLowCuts_eq_empty_of_lt_nine
            (w := w) (x := x) hw (by linarith)
          rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hrec
          have hpow : 0 ≤ Y ^ (r17Exponent : ℝ) :=
            Real.rpow_nonneg (by linarith) _
          have hprofile :
              0 ≤ oneOrbitOccupationConstant * Y ^ (r17Exponent : ℝ) :=
            mul_nonneg (by norm_num [oneOrbitOccupationConstant]) hpow
          have hhalf :
              oneOrbitOccupationConstant * Y ^ (r17Exponent : ℝ) / 2 ≤
                oneOrbitOccupationConstant * Y ^ (r17Exponent : ℝ) := by
            linarith only [hprofile]
          exact hrec.trans (hlocal.trans hhalf)
        · have hnext : 1 ≤ Y / oneOrbitHeightScale := le_of_not_gt hsmall
          have hY0 : 0 ≤ Y := by linarith
          have hdiv0 : 0 ≤ Y / oneOrbitHeightScale :=
            div_nonneg hY0 oneOrbitHeightScale_pos.le
          have hhalf : Y / oneOrbitHeightScale ≤ Y / 2 := by
            exact div_le_div_of_nonneg_left hY0
              (by norm_num : 0 < (2 : ℝ)) oneOrbitHeightScale_ge_two
          have hfloorNext : Nat.floor (Y / oneOrbitHeightScale) < n := by
            rw [← hfloor]
            have hf := Nat.lt_floor_add_one Y
            apply (Nat.floor_lt hdiv0).2
            linarith only [hnext, hhalf, hf]
          have hih := ih (Nat.floor (Y / oneOrbitHeightScale))
            hfloorNext (Y / oneOrbitHeightScale) rfl hnext
          have hihmul := mul_le_mul_of_nonneg_left hih
            (by norm_num : 0 ≤ (16 : ℝ))
          have hC0 : 0 ≤ oneOrbitOccupationConstant := by
            norm_num [oneOrbitOccupationConstant]
          have hcontract := mul_le_mul_of_nonneg_left
            (oneOrbit_scale_contraction hY0) hC0
          nlinarith only [hrec, hlocal, hihmul, hcontract]
  exact hmain (Nat.floor H) H rfl hH







theorem itineraryPrefix_length (e : ℕ → Letter) (n : ℕ) :
    (itineraryPrefix e n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [itineraryPrefix, ih]

theorem itinerarySegment_length (e : ℕ → Letter) (m n : ℕ) :
    (itinerarySegment e m n).length = n := by
  exact itineraryPrefix_length (fun i => e (m + i)) n

theorem itineraryPrefix_add (e : ℕ → Letter) (m n : ℕ) :
    itineraryPrefix e (m + n) =
      itineraryPrefix e m ++ itinerarySegment e m n := by
  induction n with
  | zero =>
      simp [itinerarySegment, itineraryPrefix]
  | succ n ih =>
      calc
        itineraryPrefix e (m + (n + 1)) =
            itineraryPrefix e (m + n) ++ [e (m + n)] := by
              rw [show m + (n + 1) = (m + n) + 1 by omega,
                itineraryPrefix]
        _ = (itineraryPrefix e m ++ itinerarySegment e m n) ++
            [e (m + n)] := by rw [ih]
        _ = itineraryPrefix e m ++
            (itinerarySegment e m n ++ [e (m + n)]) := by
              rw [List.append_assoc]
        _ = itineraryPrefix e m ++ itinerarySegment e m (n + 1) := by
              rfl

theorem itineraryState_add (e : ℕ → Letter) (x m n : ℕ) :
    itineraryState e x (m + n) =
      walk (itinerarySegment e m n) (itineraryState e x m) := by
  unfold itineraryState
  rw [itineraryPrefix_add, walk_append]

theorem itineraryState_succ (e : ℕ → Letter) (x n : ℕ) :
    itineraryState e x (n + 1) = step (e n) (itineraryState e x n) := by
  simpa [itinerarySegment, itineraryPrefix, walk] using
    (itineraryState_add e x n 1)

theorem follows_word_eq_of_length :
    ∀ (u v : List Letter) (x : ℕ),
      u.length = v.length →
      Follows u x → Follows v x → u = v := by
  intro u
  induction u with
  | nil =>
      intro v x hlen _ _
      cases v with
      | nil => rfl
      | cons b v => simp at hlen
  | cons a u ih =>
      intro v x hlen hu hv
      cases v with
      | nil => simp at hlen
      | cons b v =>
          have hab : a = b := guard_deterministic hu.1 hv.1
          subst b
          have hlen' : u.length = v.length := by
            simpa using hlen
          have huv : u = v :=
            ih v (step a x) hlen' hu.2 hv.2
          exact congrArg (List.cons a) huv

theorem infiniteItinerary_guard
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e) (n : ℕ) :
    Guard (e n) (itineraryState e x n) := by
  have hfull :
      Successful (itineraryPrefix e n ++ [e n]) x := by
    simpa only [itineraryPrefix] using hinf (n + 1)
  have hs :
      Successful [e n] (walk (itineraryPrefix e n) x) :=
    successful_suffix hfull
  simpa [itineraryState] using hs.2.1

theorem infiniteItinerary_segment
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e) (m n : ℕ) :
    Successful (itinerarySegment e m n) (itineraryState e x m) := by
  have hfull :
      Successful
        (itineraryPrefix e m ++ itinerarySegment e m n) x := by
    simpa only [itineraryPrefix_add] using hinf (m + n)
  simpa [itineraryState] using (successful_suffix hfull)

theorem infiniteItinerary_shift
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e) (m : ℕ) :
    InfiniteItinerary (itineraryState e x m) (fun n => e (m + n)) := by
  intro n
  simpa [itinerarySegment] using
    (infiniteItinerary_segment hinf m n)

theorem tau_eq_top_of_infiniteItinerary
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e) :
    tau x = ⊤ := by
  apply (tau_eq_top_iff_forall_length x).2
  intro n
  exact ⟨itineraryPrefix e n, hinf n, itineraryPrefix_length e n⟩

theorem infiniteItinerary_unique
    {x : ℕ} {e f : ℕ → Letter}
    (he : InfiniteItinerary x e)
    (hf : InfiniteItinerary x f) :
    e = f := by
  funext n
  have hlen :
      (itineraryPrefix e n).length = (itineraryPrefix f n).length := by
    simp only [itineraryPrefix_length]
  have hp : itineraryPrefix e n = itineraryPrefix f n :=
    follows_word_eq_of_length
      (itineraryPrefix e n) (itineraryPrefix f n) x
      hlen (he n).2 (hf n).2
  have hs : itineraryState e x n = itineraryState f x n := by
    unfold itineraryState
    rw [hp]
  have hgf : Guard (f n) (itineraryState e x n) := by
    rw [hs]
    exact infiniteItinerary_guard hf n
  exact guard_deterministic (infiniteItinerary_guard he n) hgf

theorem infiniteItinerary_state_unique
    {x y : ℕ} {e : ℕ → Letter}
    (hx : InfiniteItinerary x e)
    (hy : InfiniteItinerary y e) :
    x = y := by
  let n := max x y
  let w := itineraryPrefix e n
  have hxw : Successful w x := by
    simpa [w] using hx n
  have hyw : Successful w y := by
    simpa [w] using hy n
  have hlen : w.length = n := by
    simpa [w] using itineraryPrefix_length e n
  have hclock : n ≤ wordClock w := by
    have hw := length_le_wordClock w
    omega
  have hxc : x ≤ wordClock w := by
    have hxn : x ≤ n := by
      dsimp [n]
      exact Nat.le_max_left x y
    exact le_trans hxn hclock
  have hyc : y ≤ wordClock w := by
    have hyn : y ≤ n := by
      dsimp [n]
      exact Nat.le_max_right x y
    exact le_trans hyn hclock
  have hxpow : x < 2 ^ wordClock w :=
    lt_of_lt_of_le x.lt_two_pow_self
      (Nat.pow_le_pow_of_le (by norm_num : 1 < (2 : ℕ)) hxc)
  have hypow : y < 2 ^ wordClock w :=
    lt_of_lt_of_le y.lt_two_pow_self
      (Nat.pow_le_pow_of_le (by norm_num : 1 < (2 : ℕ)) hyc)
  have hpos : 0 < 2 ^ wordClock w := by positivity
  have hxm : x < 10 * 2 ^ wordClock w := by omega
  have hym : y < 10 * 2 ^ wordClock w := by omega
  exact successful_eq_of_lt_cylinder hxw hyw hxm hym

theorem itineraryState_repeat_imp_cycle
    {x i j : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e)
    (hij : i < j)
    (hstate : itineraryState e x i = itineraryState e x j) :
    ∃ w : List Letter,
      w ≠ [] ∧ Successful w x ∧ walk w x = x := by
  induction i generalizing j with
  | zero =>
      have hne : itineraryPrefix e j ≠ [] := by
        intro hnil
        have hlen := itineraryPrefix_length e j
        rw [hnil] at hlen
        simp at hlen
        omega
      have hclose : walk (itineraryPrefix e j) x = x := hstate.symm
      exact ⟨itineraryPrefix e j, hne, hinf j, hclose⟩
  | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
          have hstep :
              step (e i) (itineraryState e x i) =
                step (e j) (itineraryState e x j) := by
            simpa only [itineraryState_succ] using hstate
          have hpred := guarded_step_predecessor_unique
            (infiniteItinerary_guard hinf i)
            (infiniteItinerary_guard hinf j) hstep
          exact ih (j := j) (by omega) hpred.2

theorem eventually_periodic_itinerary_state_eq
    {x m p : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e)
    (hperiod : ∀ n, e (m + p + n) = e (m + n)) :
    itineraryState e x m = itineraryState e x (m + p) := by
  let f : ℕ → Letter := fun n => e (m + n)
  let g : ℕ → Letter := fun n => e (m + p + n)
  have hleft : InfiniteItinerary (itineraryState e x m) f := by
    simpa [f] using infiniteItinerary_shift hinf m
  have hright : InfiniteItinerary (itineraryState e x (m + p)) g := by
    simpa [g] using infiniteItinerary_shift hinf (m + p)
  have hfg : g = f := by
    funext n
    simpa [f, g] using hperiod n
  rw [hfg] at hright
  exact infiniteItinerary_state_unique hleft hright

theorem eventually_periodic_itinerary_imp_cycle
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e)
    (hperiodic : EventuallyPeriodicItinerary e) :
    ∃ w : List Letter,
      w ≠ [] ∧ Successful w x ∧ walk w x = x := by
  rcases hperiodic with ⟨m, p, hp, hperiod⟩
  have hstate :
      itineraryState e x m = itineraryState e x (m + p) :=
    eventually_periodic_itinerary_state_eq hinf hperiod
  exact itineraryState_repeat_imp_cycle hinf (by omega) hstate

theorem bounded_orbit_imp_cycle
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e)
    (hbounded : ∃ N : ℕ, ∀ n, itineraryState e x n ≤ N) :
    ∃ w : List Letter,
      w ≠ [] ∧ Successful w x ∧ walk w x = x := by
  classical
  rcases hbounded with ⟨N, hN⟩
  let f : Fin (N + 2) → Fin (N + 1) := fun i =>
    ⟨itineraryState e x i.val, Nat.lt_succ_of_le (hN i.val)⟩
  have hnotinj : ¬ Function.Injective f :=
    Fintype.not_injective_of_card_lt f (by
      simp only [Fintype.card_fin]
      omega)
  rcases Function.not_injective_iff.mp hnotinj with
    ⟨i, j, hfij, hij⟩
  have hstate :
      itineraryState e x i.val = itineraryState e x j.val := by
    have hval := congrArg (fun q : Fin (N + 1) => q.val) hfij
    simpa [f] using hval
  have hne : i.val ≠ j.val := by
    intro h
    exact hij (Fin.ext h)
  by_cases hlt : i.val < j.val
  · exact itineraryState_repeat_imp_cycle hinf hlt hstate
  · have hgt : j.val < i.val := by omega
    exact itineraryState_repeat_imp_cycle hinf hgt hstate.symm



theorem clockWindowSignature_spec
    {k : ℕ} {v : List Letter} (h : k ≤ wordClock v) :
    clockWindowSignature k v ∈ clockCutoffWords k ∧
      List.IsPrefix (clockWindowSignature k v) v := by
  rw [clockWindowSignature, dif_pos h]
  have hs :=
    Classical.choose_spec
      (exists_clockCutoff_prefix (h := k) (w := v) h)
  exact ⟨(mem_clockCutoffWords_iff k _).2 hs.1, hs.2⟩




theorem mem_lowClockWindowCuts
    {w : List Letter} {x k H i : ℕ} :
    i ∈ lowClockWindowCuts w x k H ↔
      i ≤ w.length ∧
        k ≤ wordClock (w.drop i) ∧
          orbitCutState w x i ≤ H := by
  simp only [lowClockWindowCuts, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]

theorem successful_drop_at_cut
    {w : List Letter} {x i : ℕ} (hw : Successful w x) :
    Successful (w.drop i) (orbitCutState w x i) := by
  change Successful (w.drop i) (walk (w.take i) x)
  have hsplit : Successful (w.take i ++ w.drop i) x := by
    simpa only [List.take_append_drop] using hw
  exact successful_suffix hsplit

theorem successful_orbitClockWindowSignature
    {w : List Letter} {x k i : ℕ}
    (hw : Successful w x)
    (hk : k ≤ wordClock (w.drop i)) :
    Successful (orbitClockWindowSignature w k i)
      (orbitCutState w x i) := by
  unfold orbitClockWindowSignature
  exact successful_prefix_of_isPrefix
    (clockWindowSignature_spec hk).2
    (successful_drop_at_cut hw)

theorem orbitClockWindowSignature_clock_ge
    {w : List Letter} {k i : ℕ}
    (hk : k ≤ wordClock (w.drop i)) :
    k ≤ wordClock (orbitClockWindowSignature w k i) := by
  unfold orbitClockWindowSignature
  exact
    (mem_clockCutoffWords_clock_bounds
      (clockWindowSignature_spec hk).1).1

/-- Equal clock-window signatures force the two cut states into the
same residue class modulo `10 * 2^k`. -/
theorem orbitCutState_modEq_of_same_clockWindowSignature
    {w : List Letter} {x k i j : ℕ}
    (hw : Successful w x)
    (hi : k ≤ wordClock (w.drop i))
    (hj : k ≤ wordClock (w.drop j))
    (hsig : orbitClockWindowSignature w k i =
      orbitClockWindowSignature w k j) :
    Nat.ModEq (10 * 2 ^ k)
      (orbitCutState w x i) (orbitCutState w x j) := by
  have hsi := successful_orbitClockWindowSignature hw hi
  have hsj := successful_orbitClockWindowSignature hw hj
  have hsi' :
      Successful (orbitClockWindowSignature w k j)
        (orbitCutState w x i) := by
    rw [← hsig]
    exact hsi
  have hfull := successful_cylinder_modEq hsi' hsj
  have hclock := orbitClockWindowSignature_clock_ge hj
  exact hfull.of_dvd
    (mul_dvd_mul_left 10 (pow_dvd_pow 2 hclock))

/-- A finite pigeonhole lemma for signatures whose equal fibers lie in
one residue class modulo `M`.  The quotient by `M` supplies at most
`H / M + 1` positions in each signature fiber. -/
theorem finset_card_le_image_mul_div_add_one
    {α σ : Type*} [DecidableEq σ]
    (s : Finset α) (signature : α → σ) (state : α → ℕ)
    (H M : ℕ)
    (hstate : ∀ i ∈ s, state i ≤ H)
    (hinj : ∀ i ∈ s, ∀ j ∈ s,
      state i = state j → i = j)
    (hmod : ∀ i ∈ s, ∀ j ∈ s,
      signature i = signature j →
        Nat.ModEq M (state i) (state j)) :
    s.card ≤ (s.image signature).card * (H / M + 1) := by
  calc
    s.card ≤
        ((s.image signature).product
          (Finset.range (H / M + 1))).card := by
      apply Finset.card_le_card_of_injOn
        (fun i => (signature i, state i / M))
      · intro i hi
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
        · have hq : state i / M ≤ H / M :=
            Nat.div_le_div_right (hstate i hi)
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hq)
      · intro i hi j hj hij
        have hsig : signature i = signature j :=
          congrArg Prod.fst hij
        have hquot : state i / M = state j / M :=
          congrArg Prod.snd hij
        have hrem := hmod i hi j hj hsig
        change state i % M = state j % M at hrem
        apply hinj i hi j hj
        calc
          state i = state i % M + M * (state i / M) :=
            (Nat.mod_add_div (state i) M).symm
          _ = state j % M + M * (state j / M) := by
            rw [hrem, hquot]
          _ = state j := Nat.mod_add_div (state j) M
    _ = (s.image signature).card * (H / M + 1) := by
      have hprod := Finset.card_product (s.image signature) (Finset.range (H / M + 1))
      rw [Finset.card_range] at hprod
      exact hprod

/-- Taking an image cannot create more signatures than cuts. -/
theorem lowClockWindowSignatures_card_le_cuts
    (w : List Letter) (x k H : ℕ) :
    (lowClockWindowSignatures w x k H).card ≤
      (lowClockWindowCuts w x k H).card := by
  unfold lowClockWindowSignatures
  exact Finset.card_image_le

/-- The finite multiplicity form of the clock-window estimate. -/
theorem lowClockWindowCuts_card_le_signatures_mul
    {w : List Letter} {x k H : ℕ}
    (hw : Successful w x)
    (hdistinct : OneOrbitCutStatesDistinct w x) :
    (lowClockWindowCuts w x k H).card ≤
      (lowClockWindowSignatures w x k H).card *
        (H / (10 * 2 ^ k) + 1) := by
  unfold lowClockWindowSignatures
  apply finset_card_le_image_mul_div_add_one
    (lowClockWindowCuts w x k H) (orbitClockWindowSignature w k)
    (fun i => orbitCutState w x i) H (10 * 2 ^ k)
  · intro i hi
    exact (mem_lowClockWindowCuts.mp hi).2.2
  · intro i hi j hj hij
    have hi' := mem_lowClockWindowCuts.mp hi
    have hj' := mem_lowClockWindowCuts.mp hj
    exact hdistinct hi'.1 hj'.1 hij
  · intro i hi j hj hsig
    have hi' := mem_lowClockWindowCuts.mp hi
    have hj' := mem_lowClockWindowCuts.mp hj
    exact orbitCutState_modEq_of_same_clockWindowSignature hw
      hi'.2.1 hj'.2.1 hsig

/-- The requested lower bound for the number of distinct signatures.
Natural-number division is the finite cardinality form of the quotient. -/
theorem lowClockWindowSignatures_card_lower
    {w : List Letter} {x k H : ℕ}
    (hw : Successful w x)
    (hdistinct : OneOrbitCutStatesDistinct w x) :
    (lowClockWindowCuts w x k H).card /
        (H / (10 * 2 ^ k) + 1) ≤
      (lowClockWindowSignatures w x k H).card := by
  apply Nat.div_le_of_le_mul
  exact
    (lowClockWindowCuts_card_le_signatures_mul hw hdistinct).trans_eq
      (Nat.mul_comm _ _)

/-- If the height interval is shorter than one cylinder, equal signatures
force equal states and hence equal cuts. -/
theorem lowClockWindowSignature_injOn_of_lt_cylinder
    {w : List Letter} {x k H : ℕ}
    (hw : Successful w x)
    (hdistinct : OneOrbitCutStatesDistinct w x)
    (hH : H < 10 * 2 ^ k) :
    Set.InjOn (orbitClockWindowSignature w k)
      (↑(lowClockWindowCuts w x k H) : Set ℕ) := by
  intro i hi j hj hsig
  have hi' := mem_lowClockWindowCuts.mp hi
  have hj' := mem_lowClockWindowCuts.mp hj
  have hmod :=
    orbitCutState_modEq_of_same_clockWindowSignature hw
      hi'.2.1 hj'.2.1 hsig
  have hstate : orbitCutState w x i = orbitCutState w x j :=
    hmod.eq_of_lt_of_lt
      (lt_of_le_of_lt hi'.2.2 hH)
      (lt_of_le_of_lt hj'.2.2 hH)
  exact hdistinct hi'.1 hj'.1 hstate

/-- In the sub-cylinder height range every low cut has its own signature. -/
theorem lowClockWindowSignatures_card_eq_cuts_of_lt_cylinder
    {w : List Letter} {x k H : ℕ}
    (hw : Successful w x)
    (hdistinct : OneOrbitCutStatesDistinct w x)
    (hH : H < 10 * 2 ^ k) :
    (lowClockWindowSignatures w x k H).card =
      (lowClockWindowCuts w x k H).card := by
  unfold lowClockWindowSignatures
  exact Finset.card_image_iff.mpr
    (lowClockWindowSignature_injOn_of_lt_cylinder
      hw hdistinct hH)

/-- Compose two exact guarded row equations, without evaluating any
candidate starting integer. -/
theorem r16_two_row_equation (a b : Letter) (x : ℕ)
    (ha : Guard a x) (hb : Guard b (step a x)) :
    (2 ^ bitClock a * 2 ^ bitClock b) * step b (step a x) =
      (3 ^ ternaryClock b * 3 ^ ternaryClock a) * x +
        (3 ^ ternaryClock b * offset a + 2 ^ bitClock a * offset b) := by
  calc
    (2 ^ bitClock a * 2 ^ bitClock b) * step b (step a x) =
        2 ^ bitClock a * (2 ^ bitClock b * step b (step a x)) := by
          rw [mul_assoc]
    _ = 2 ^ bitClock a *
          (3 ^ ternaryClock b * step a x + offset b) := by
          rw [step_equation b (step a x) hb]
    _ = 3 ^ ternaryClock b * (2 ^ bitClock a * step a x) +
          2 ^ bitClock a * offset b := by ring
    _ = (3 ^ ternaryClock b * 3 ^ ternaryClock a) * x +
          (3 ^ ternaryClock b * offset a + 2 ^ bitClock a * offset b) := by
          rw [step_equation a x ha]; ring

theorem r16_A_increases {x : ℕ} (hg : Guard Letter.A x) :
    x < step Letter.A x := by
  have h := step_equation Letter.A x hg
  norm_num [bitClock, ternaryClock, offset] at h
  omega

theorem r16_B_decreases {x : ℕ} (hg : Guard Letter.B x) :
    step Letter.B x < x := by
  have hx := guarded_input_lower_bound Letter.B x hg
  have h := step_equation Letter.B x hg
  norm_num [bitClock, ternaryClock, offset] at h
  omega

theorem r16_AB_decreases {x : ℕ}
    (ha : Guard Letter.A x) (hb : Guard Letter.B (step Letter.A x)) :
    step Letter.B (step Letter.A x) < x := by
  have hx := guarded_input_lower_bound Letter.A x ha
  have h := r16_two_row_equation Letter.A Letter.B x ha hb
  generalize step Letter.B (step Letter.A x) = y at h ⊢
  have e1 : (2 : ℕ) ^ bitClock Letter.A * 2 ^ bitClock Letter.B = 134217728 := by
    simp only [bitClock]; norm_num
  have e2 : (3 : ℕ) ^ ternaryClock Letter.B * 3 ^ ternaryClock Letter.A = 129140163 := by
    simp only [ternaryClock]; norm_num
  have e3 : (3 : ℕ) ^ ternaryClock Letter.B * offset Letter.A +
      2 ^ bitClock Letter.A * offset Letter.B = 21611205 := by
    simp only [ternaryClock, bitClock, offset]; norm_num
  rw [e1, e2, e3] at h
  by_contra hc
  have hc' : x ≤ y := Nat.le_of_not_lt hc
  nlinarith

/-- A nonempty closed lap rooted at a minimum starts with AA.
The one-letter case is ruled out explicitly before taking two rows. -/
theorem r16_minimum_starts_AA {x : ℕ} {w : List Letter}
    (hw : w ≠ []) (hs : Successful w x) (hc : walk w x = x)
    (hmin : ∀ u : List Letter, List.IsPrefix u w → x ≤ walk u x) :
    ∃ v : List Letter, w = Letter.A :: Letter.A :: v := by
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons a v =>
      have hfirst : x ≤ step a x := by
        have h := hmin [a] ⟨v, rfl⟩
        simpa only [walk] using h
      have ha : a = Letter.A := by
        cases a with
        | A => rfl
        | B =>
            exact False.elim
              ((not_lt_of_ge hfirst) (r16_B_decreases hs.2.1))
      subst a
      cases v with
      | nil =>
          have hclose : step Letter.A x = x := hc
          exact False.elim
            ((ne_of_gt (r16_A_increases hs.2.1)) hclose)
      | cons b v =>
          have hsecond : x ≤ step b (step Letter.A x) := by
            have h := hmin [Letter.A, b] ⟨v, rfl⟩
            simpa only [walk] using h
          have hb : b = Letter.A := by
            cases b with
            | A => rfl
            | B =>
                exact False.elim
                  ((not_lt_of_ge hsecond)
                    (r16_AB_decreases hs.2.1 hs.2.2.1))
          subst b
          exact ⟨v, rfl⟩

/-- The last letter at a minimum is B. The two-letter past is contained
in the given lap because its AA prefix has already excluded short laps. -/
theorem r16_minimum_ends_in_two_rows {x : ℕ} {w : List Letter}
    (hw : w ≠ []) (hs : Successful w x) (hc : walk w x = x)
    (hmin : ∀ u : List Letter, List.IsPrefix u w → x ≤ walk u x) :
    ∃ (v : List Letter) (a : Letter), w = v ++ [a, Letter.B] := by
  obtain ⟨vf, hf⟩ := r16_minimum_starts_AA hw hs hc hmin
  have hlen : 2 ≤ w.length := by
    rw [hf]
    simp only [List.length_cons]
    omega
  obtain ⟨u, b, hu⟩ := strictWord_eq_append_singleton w hw
  have hsu : Successful (u ++ [b]) x := by
    rw [← hu]
    exact hs
  have hlast : Successful [b] (walk u x) := successful_suffix hsu
  have hclose : step b (walk u x) = x := by
    have h := hc
    rw [hu, walk_append] at h
    exact h
  have hbefore : x ≤ walk u x :=
    hmin u ⟨[b], hu.symm⟩
  have hb : b = Letter.B := by
    cases b with
    | A =>
        have hinc := r16_A_increases hlast.2.1
        rw [hclose] at hinc
        exact False.elim ((not_lt_of_ge hbefore) hinc)
    | B => rfl
  subst b
  have hune : u ≠ [] := by
    intro hnil
    have hshort : w.length = 1 := by
      rw [hu, hnil]; rfl
    omega
  obtain ⟨v, a, hv⟩ := strictWord_eq_append_singleton u hune
  refine ⟨v, a, ?_⟩
  rw [hu, hv, List.append_assoc]; rfl

/-- The forward AA cylinder. Scaling the native endpoint congruence
modulo 10 by the binary clock directly gives 10 * 2^22. -/
theorem r16_forward_AA_modEq {x : ℕ}
    (hs : Successful [Letter.A, Letter.A] x) :
    Nat.ModEq 41943040 x 3922729 := by
  have he := r16_two_row_equation Letter.A Letter.A x hs.2.1 hs.2.2.1
  norm_num [bitClock, ternaryClock, offset] at he
  have hn : Native (step Letter.A (step Letter.A x)) :=
    successful_endpoint [Letter.A, Letter.A] x hs
  have hm0 : Nat.ModEq 10 (step Letter.A (step Letter.A x)) 9 := hn
  have hm := Nat.ModEq.mul_left' 4194304 hm0
  change Nat.ModEq 41943040
    (4194304 * step Letter.A (step Letter.A x)) (4194304 * 9) at hm
  rw [he] at hm
  have hr : Nat.ModEq 41943040
      (4194304 * 9) (4782969 * 3922729 + 800415) := by decide
  have hh := Nat.ModEq.add_right_cancel' 800415 (hm.trans hr)
  exact Nat.ModEq.cancel_left_of_coprime (by decide) hh

/-- Backward AB cylinder from the exact chronological row composition. -/
theorem r16_backward_AB_modEq {x y : ℕ}
    (hs : Successful [Letter.A, Letter.B] y)
    (hc : walk [Letter.A, Letter.B] y = x) :
    Nat.ModEq 129140163 x 40095000 := by
  have he := r16_two_row_equation Letter.A Letter.B y hs.2.1 hs.2.2.1
  norm_num [bitClock, ternaryClock, offset] at he
  change step Letter.B (step Letter.A y) = x at hc
  rw [hc] at he
  have hm : Nat.ModEq 129140163 (134217728 * x) 21611205 := by
    rw [he]
    exact Nat.ModEq.modulus_mul_add
  have hr : Nat.ModEq 129140163
      21611205 (134217728 * 40095000) := by decide
  exact Nat.ModEq.cancel_left_of_coprime (by decide) (hm.trans hr)

/-- Backward BB cylinder from the exact chronological row composition. -/
theorem r16_backward_BB_modEq {x y : ℕ}
    (hs : Successful [Letter.B, Letter.B] y)
    (hc : walk [Letter.B, Letter.B] y = x) :
    Nat.ModEq 3486784401 x 869142960 := by
  have he := r16_two_row_equation Letter.B Letter.B y hs.2.1 hs.2.2.1
  norm_num [bitClock, ternaryClock, offset] at he
  change step Letter.B (step Letter.B y) = x at hc
  rw [hc] at he
  have hm : Nat.ModEq 3486784401 (4294967296 * x) 635757255 := by
    rw [he]
    exact Nat.ModEq.modulus_mul_add
  have hr : Nat.ModEq 3486784401
      635757255 (4294967296 * 869142960) := by decide
  exact Nat.ModEq.cancel_left_of_coprime (by decide) (hm.trans hr)

/-- AA future and AB past: the exact least nonnegative CRT residue. -/
theorem r16_crt_AB {x : ℕ}
    (hf : Nat.ModEq 41943040 x 3922729)
    (hb : Nat.ModEq 129140163 x 40095000) :
    x % 5416531022315520 = 919183948503849 := by
  have h1 : Nat.ModEq 41943040 x 919183948503849 :=
    hf.trans (by decide)
  have h2 : Nat.ModEq 129140163 x 919183948503849 :=
    hb.trans (by decide)
  have h : Nat.ModEq (41943040 * 129140163) x 919183948503849 :=
    (Nat.modEq_and_modEq_iff_modEq_mul
      (show Nat.Coprime 41943040 129140163 by decide)).mp ⟨h1, h2⟩
  change Nat.ModEq 5416531022315520 x 919183948503849 at h
  exact Nat.mod_eq_of_modEq h (by norm_num)

/-- AA future and BB past: the exact least nonnegative CRT residue. -/
theorem r16_crt_BB {x : ℕ}
    (hf : Nat.ModEq 41943040 x 3922729)
    (hb : Nat.ModEq 3486784401 x 869142960) :
    x % 146246337602519040 = 68391774090681129 := by
  have h1 : Nat.ModEq 41943040 x 68391774090681129 :=
    hf.trans (by decide)
  have h2 : Nat.ModEq 3486784401 x 68391774090681129 :=
    hb.trans (by decide)
  have h : Nat.ModEq (41943040 * 3486784401) x 68391774090681129 :=
    (Nat.modEq_and_modEq_iff_modEq_mul
      (show Nat.Coprime 41943040 3486784401 by decide)).mp ⟨h1, h2⟩
  change Nat.ModEq 146246337602519040 x 68391774090681129 at h
  exact Nat.mod_eq_of_modEq h (by norm_num)

/-- The numerical congruence floor, independent of cycle machinery. -/
theorem r16_two_sided_floor {x : ℕ}
    (hf : Nat.ModEq 41943040 x 3922729)
    (hb : Nat.ModEq 129140163 x 40095000 ∨
          Nat.ModEq 3486784401 x 869142960) :
    919183948503849 ≤ x := by
  rcases hb with hab | hbb
  · calc
      919183948503849 = x % 5416531022315520 := (r16_crt_AB hf hab).symm
      _ ≤ x := Nat.mod_le _ _
  · calc
      919183948503849 ≤ 68391774090681129 := by norm_num
      _ = x % 146246337602519040 := (r16_crt_BB hf hbb).symm
      _ ≤ x := Nat.mod_le _ _

/-- Two-row minimum floor, with prefix minimality.
No assumption of a least-period spelling. -/
theorem strict_cycle_min_ge {x : ℕ} {w : List Letter}
    (hw : w ≠ []) (hs : Successful w x) (hc : walk w x = x)
    (hmin : ∀ u : List Letter, List.IsPrefix u w → x ≤ walk u x) :
    919183948503849 ≤ x := by
  obtain ⟨v, hv⟩ := r16_minimum_starts_AA hw hs hc hmin
  have hfpre : List.IsPrefix [Letter.A, Letter.A] w := ⟨v, hv.symm⟩
  have hf := r16_forward_AA_modEq (successful_prefix_of_isPrefix hfpre hs)
  obtain ⟨u, a, hu⟩ := r16_minimum_ends_in_two_rows hw hs hc hmin
  have hsu : Successful (u ++ [a, Letter.B]) x := by
    rw [← hu]
    exact hs
  have hsb : Successful [a, Letter.B] (walk u x) :=
    successful_suffix hsu
  have hcb : walk [a, Letter.B] (walk u x) = x := by
    have h := hc
    rw [hu, walk_append] at h
    exact h
  apply r16_two_sided_floor hf
  cases a with
  | A => exact Or.inl (r16_backward_AB_modEq hsb hcb)
  | B => exact Or.inr (r16_backward_BB_modEq hsb hcb)

noncomputable section




theorem r21_val5_spec (k j : ℕ) (b : ZMod (5 ^ k))
    (hj : j ≤ k) :
    5 ^ j ∣ b.val ↔ j ≤ r21Val5 k b := by
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  unfold r21Val5
  by_cases hb : b.val = 0
  · simp [hb, hj]
  · rw [if_neg hb]
    exact padicValNat_dvd_iff_le hb

theorem r21_reduce_eq_natCast (t : ℕ) (x : ZMod (5 ^ (t + 1))) :
    r21Reduce t x = (x.val : ZMod 5) := by
  let : NeZero (5 ^ (t + 1) : ℕ) := ⟨pow_ne_zero _ (by norm_num)⟩
  calc
    r21Reduce t x =
        r21Reduce t (x.val : ZMod (5 ^ (t + 1))) :=
      congrArg (r21Reduce t) (ZMod.natCast_zmod_val x).symm
    _ = (x.val : ZMod 5) := map_natCast (r21Reduce t) x.val

theorem r21_reduce_zero_iff (t : ℕ) (x : ZMod (5 ^ (t + 1))) :
    r21Reduce t x = 0 ↔ 5 ∣ x.val := by
  rw [r21_reduce_eq_natCast, ZMod.natCast_eq_zero_iff]

/-- The kernel of multiplication by b restricted to the kernel of
reduction modulo 5. -/
abbrev r21Kernel (t : ℕ) (b : ZMod (5 ^ (t + 1))) :=
  {x : ZMod (5 ^ (t + 1)) // r21Reduce t x = 0 ∧ b * x = 0}

/-- The restricted kernel consists of exactly the multiples of
5^(t+1-min(t,v5(b))). The zero multiplier is included. -/
theorem r21_kernel_iff (t : ℕ)
    (b x : ZMod (5 ^ (t + 1))) :
    (r21Reduce t x = 0 ∧ b * x = 0) ↔
      5 ^ (t + 1 - min t (r21Val5 (t + 1) b)) ∣ x.val := by
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let : NeZero (5 ^ (t + 1) : ℕ) := ⟨pow_ne_zero _ (by norm_num)⟩
  have hcast :
      ((b.val * x.val : ℕ) : ZMod (5 ^ (t + 1))) = b * x := by
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  have hmul : b * x = 0 ↔ 5 ^ (t + 1) ∣ b.val * x.val := by
    rw [← hcast, ZMod.natCast_eq_zero_iff]
  rw [r21_reduce_zero_iff, hmul]
  by_cases hb : b.val = 0
  · rw [r21Val5, if_pos hb, min_eq_left (Nat.le_succ t), hb, zero_mul]
    have ht : t + 1 - t = 1 := by omega
    rw [ht, pow_one]
    simp
  · by_cases hx : x.val = 0
    · simp [hx]
    · have h5 : 5 ∣ x.val ↔ 1 ≤ padicValNat 5 x.val := by
        simpa only [pow_one] using
          (padicValNat_dvd_iff_le (p := 5) (n := 1) hx)
      have hp :
          5 ^ (t + 1) ∣ b.val * x.val ↔
            t + 1 ≤ padicValNat 5 b.val + padicValNat 5 x.val := by
        rw [padicValNat_dvd_iff_le (p := 5) (Nat.mul_ne_zero hb hx),
          padicValNat.mul (p := 5) hb hx]
      have hd :
          5 ^ (t + 1 - min t (padicValNat 5 b.val)) ∣ x.val ↔
            t + 1 - min t (padicValNat 5 b.val) ≤ padicValNat 5 x.val :=
        padicValNat_dvd_iff_le hx
      rw [r21Val5, if_neg hb, h5, hp, hd]
      by_cases hv : padicValNat 5 b.val ≤ t
      · rw [min_eq_right hv]
        omega
      · have hv' : t ≤ padicValNat 5 b.val := by omega
        rw [min_eq_left hv']
        omega

/-- Explicit finite parametrization of the restricted kernel.
The parametrization maps i to 5^(t+1-j)*i, with j=min(t,v5(b)). -/
theorem r21_kernel_card (t : ℕ) (b : ZMod (5 ^ (t + 1))) :
    Nat.card (r21Kernel t b) = 5 ^ min t (r21Val5 (t + 1) b) := by
  classical
  let : NeZero (5 ^ (t + 1) : ℕ) := ⟨pow_ne_zero _ (by norm_num)⟩
  let j : ℕ := min t (r21Val5 (t + 1) b)
  let d : ℕ := 5 ^ (t + 1 - j)
  let e : ℕ := 5 ^ j
  have hj : j ≤ t := min_le_left _ _
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hde : d * e = 5 ^ (t + 1) := by
    change 5 ^ (t + 1 - j) * 5 ^ j = 5 ^ (t + 1)
    rw [← pow_add]
    have hh : t + 1 - j + j = t + 1 := by omega
    rw [hh]
  have hbound (i : Fin e) : d * i.val < 5 ^ (t + 1) := by
    rw [← hde]
    exact mul_lt_mul_of_pos_left i.isLt hd
  let f : Fin e → r21Kernel t b := fun i =>
    ⟨((d * i.val : ℕ) : ZMod (5 ^ (t + 1))),
      (r21_kernel_iff t b _).2 (by
        change d ∣ ((d * i.val : ℕ) : ZMod (5 ^ (t + 1))).val
        rw [ZMod.val_natCast_of_lt (hbound i)]
        exact ⟨i.val, rfl⟩)⟩
  have hval (i : Fin e) : (f i).val.val = d * i.val := by
    change ((d * i.val : ℕ) : ZMod (5 ^ (t + 1))).val = d * i.val
    exact ZMod.val_natCast_of_lt (hbound i)
  have hinj : Function.Injective f := by
    intro i l h
    have hh : (f i).val.val = (f l).val.val :=
      congrArg (fun x : r21Kernel t b => x.val.val) h
    rw [hval i, hval l] at hh
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hd hh
  have hsurj : Function.Surjective f := by
    intro x
    have hx : d ∣ x.val.val := (r21_kernel_iff t b x.val).1 x.property
    rcases hx with ⟨i, hi⟩
    have hlt : d * i < d * e := by
      rw [hde, ← hi]
      exact ZMod.val_lt x.val
    have hi' : i < e := by
      apply lt_of_not_ge
      intro hge
      exact (not_lt_of_ge (Nat.mul_le_mul_left d hge)) hlt
    refine ⟨⟨i, hi'⟩, Subtype.ext ?_⟩
    change ((d * i : ℕ) : ZMod (5 ^ (t + 1))) = x.val
    rw [← hi, ZMod.natCast_zmod_val]
  change Nat.card (r21Kernel t b) = e
  exact Nat.card_eq_of_equiv_fin (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm

/-- Fixed residues of an affine map, within a prescribed class mod 5. -/
abbrev r21AffineFixed (t : ℕ)
    (a c : ZMod (5 ^ (t + 1))) (r : ZMod 5) :=
  {x : ZMod (5 ^ (t + 1)) // r21Reduce t x = r ∧ a * x + c = x}

/-- Translation by one fixed residue identifies the set of fixed
residues in its mod-5 class with the restricted multiplication kernel. -/
def r21FixedEquivKernel (t : ℕ)
    (a c : ZMod (5 ^ (t + 1))) (r : ZMod 5)
    (x₀ : r21AffineFixed t a c r) :
    r21AffineFixed t a c r ≃ r21Kernel t (a - 1) where
  toFun x := ⟨x.val - x₀.val, by
    constructor
    · rw [map_sub, x.property.1, x₀.property.1, sub_self]
    · linear_combination x.property.2 - x₀.property.2⟩
  invFun y := ⟨y.val + x₀.val, by
    constructor
    · rw [map_add, y.property.1, x₀.property.1, zero_add]
    · linear_combination y.property.2 + x₀.property.2⟩
  left_inv x := by
    apply Subtype.ext
    change x.val - x₀.val + x₀.val = x.val
    exact sub_add_cancel _ _
  right_inv y := by
    apply Subtype.ext
    change y.val + x₀.val - x₀.val = y.val
    exact add_sub_cancel_right _ _

/-- General affine return count on a residue class at level 5^(t+1).
The assertion is stronger than the preserving-unit case: no
preservation or unit hypothesis is necessary for the multiplicity. -/
theorem r21_affine_fixed_count (t : ℕ)
    (a c : ZMod (5 ^ (t + 1))) (r : ZMod 5) :
    Nat.card (r21AffineFixed t a c r) = 0 ∨
      Nat.card (r21AffineFixed t a c r) =
        5 ^ min t (r21Val5 (t + 1) (a - 1)) := by
  classical
  by_cases hx : Nonempty (r21AffineFixed t a c r)
  · rcases hx with ⟨x₀⟩
    right
    calc
      Nat.card (r21AffineFixed t a c r) =
          Nat.card (r21Kernel t (a - 1)) :=
        Nat.card_congr (r21FixedEquivKernel t a c r x₀)
      _ = 5 ^ min t (r21Val5 (t + 1) (a - 1)) :=
        r21_kernel_card t (a - 1)
  · let : IsEmpty (r21AffineFixed t a c r) := ⟨fun x => hx ⟨x⟩⟩
    exact Or.inl Nat.card_of_isEmpty




theorem r21_two_mul_invTwo (t : ℕ) :
    (2 : ZMod (5 ^ (t + 1))) * r21InvTwo t = 1 := by
  unfold r21InvTwo
  exact ZMod.coe_mul_inv_eq_one 2
    ((show Nat.Prime 5 by norm_num).coprime_pow_of_not_dvd
      (show ¬ 5 ∣ (2 : ℕ) by norm_num))

theorem r21_two_pow_mul_invTwo (t n : ℕ) :
    (2 : ZMod (5 ^ (t + 1))) ^ n * r21InvTwo t ^ n = 1 := by
  rw [← mul_pow, r21_two_mul_invTwo, one_pow]

theorem r21_reduce_invTwo (t : ℕ) :
    r21Reduce t (r21InvTwo t) = (3 : ZMod 5) := by
  have h : (2 : ZMod 5) * r21Reduce t (r21InvTwo t) = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (r21Reduce t) (r21_two_mul_invTwo t)
  calc
    r21Reduce t (r21InvTwo t) = (2 : ZMod 5)⁻¹ :=
      (ZMod.inv_eq_of_mul_eq_one 5 2 _ h).symm
    _ = 3 := ZMod.inv_eq_of_mul_eq_one 5 2 3 (by decide)

def r21RowAffine (t : ℕ) (a : Letter) (x : ZMod (5 ^ (t + 1))) :
    ZMod (5 ^ (t + 1)) :=
  r21InvTwo t ^ bitClock a *
    ((3 : ZMod (5 ^ (t + 1))) ^ ternaryClock a * x + (offset a : ZMod (5 ^ (t + 1))))




theorem r21_wordMultiplier_eq_ratio (t : ℕ) (w : List Letter) :
    r21WordMultiplier t w =
      (3 : ZMod (5 ^ (t + 1))) ^ wordTernary w *
        ((2 : ZMod (5 ^ (t + 1))) ^ wordClock w)⁻¹ := by
  have hi := ZMod.inv_eq_of_mul_eq_one (5 ^ (t + 1))
    ((2 : ZMod (5 ^ (t + 1))) ^ wordClock w)
    (r21InvTwo t ^ wordClock w) (r21_two_pow_mul_invTwo t (wordClock w))
  unfold r21WordMultiplier
  rw [hi]
  exact mul_comm _ _

theorem r21_wordMultiplier_isUnit (t : ℕ) (w : List Letter) :
    IsUnit (r21WordMultiplier t w) := by
  have h3 : IsUnit (3 : ZMod (5 ^ (t + 1))) :=
    (ZMod.isUnit_iff_coprime 3 (5 ^ (t + 1))).2
      ((show Nat.Prime 5 by norm_num).coprime_pow_of_not_dvd
        (show ¬ 5 ∣ (3 : ℕ) by norm_num))
  have hi : IsUnit (r21InvTwo t) :=
    ⟨⟨r21InvTwo t, 2, by
        rw [mul_comm, r21_two_mul_invTwo],
      r21_two_mul_invTwo t⟩, rfl⟩
  exact (hi.pow (wordClock w)).mul (h3.pow (wordTernary w))

theorem r21_wordAffine_as_affine (t : ℕ) (w : List Letter)
    (x : ZMod (5 ^ (t + 1))) :
    r21WordAffine t w x =
      r21WordMultiplier t w * x + r21WordIntercept t w := by
  unfold r21WordAffine r21WordMultiplier r21WordIntercept
  ring

theorem r21_wordAffine_nil (t : ℕ) (x : ZMod (5 ^ (t + 1))) :
    r21WordAffine t [] x = x := by
  simp [r21WordAffine, wordClock, wordTernary, wordNumerator]

/-- The numerator recurrence gives composition in chronological order. -/
theorem r21_wordAffine_cons (t : ℕ) (a : Letter) (w : List Letter)
    (x : ZMod (5 ^ (t + 1))) :
    r21WordAffine t (a :: w) x = r21WordAffine t w (r21RowAffine t a x) := by
  simp only [r21WordAffine, r21RowAffine, wordClock, wordTernary, wordNumerator]
  push_cast
  simp only [pow_add]
  calc
    _ = r21InvTwo t ^ wordClock w *
        ((3 : ZMod (5 ^ (t + 1))) ^ wordTernary w *
          (r21InvTwo t ^ bitClock a *
            ((3 : ZMod (5 ^ (t + 1))) ^ ternaryClock a * x +
              (offset a : ZMod (5 ^ (t + 1))))) +
          ((2 : ZMod (5 ^ (t + 1))) ^ bitClock a * r21InvTwo t ^ bitClock a) *
            (wordNumerator w : ZMod (5 ^ (t + 1)))) := by ring
    _ = _ := by rw [r21_two_pow_mul_invTwo, one_mul]

/-- Both literal rows preserve x=4 modulo 5. -/
theorem r21_row_native (t : ℕ) (a : Letter) (x : ZMod (5 ^ (t + 1)))
    (hx : r21Reduce t x = 4) :
    r21Reduce t (r21RowAffine t a x) = 4 := by
  simp only [r21RowAffine, map_mul, map_pow, map_add, map_natCast, map_ofNat,
    r21_reduce_invTwo, hx]
  cases a <;> decide

theorem r21_word_native (t : ℕ) (w : List Letter) (x : ZMod (5 ^ (t + 1)))
    (hx : r21Reduce t x = 4) :
    r21Reduce t (r21WordAffine t w x) = 4 := by
  induction w generalizing x with
  | nil => rwa [r21_wordAffine_nil]
  | cons a w ih =>
      rw [r21_wordAffine_cons]
      exact ih (r21RowAffine t a x) (r21_row_native t a x hx)

/-- The affine reduction agrees with the actual guarded natural row. -/
theorem r21_rowAffine_step (t : ℕ) (a : Letter) (x : ℕ) (hg : Guard a x) :
    r21RowAffine t a (x : ZMod (5 ^ (t + 1))) =
      (step a x : ZMod (5 ^ (t + 1))) := by
  have he := congrArg (fun z : ℕ => (z : ZMod (5 ^ (t + 1))))
    (step_equation a x hg)
  push_cast at he
  unfold r21RowAffine
  rw [← he, ← mul_assoc, mul_comm (r21InvTwo t ^ bitClock a)
    ((2 : ZMod (5 ^ (t + 1))) ^ bitClock a),
    r21_two_pow_mul_invTwo, one_mul]

/-- Agreement with the chronological walk, on Follows. -/
theorem r21_wordAffine_walk (t : ℕ) (w : List Letter) (x : ℕ)
    (hw : Follows w x) :
    r21WordAffine t w (x : ZMod (5 ^ (t + 1))) =
      (walk w x : ZMod (5 ^ (t + 1))) := by
  induction w generalizing x with
  | nil => exact r21_wordAffine_nil t (x : ZMod (5 ^ (t + 1)))
  | cons a w ih =>
      change Guard a x ∧ Follows w (step a x) at hw
      rw [r21_wordAffine_cons, r21_rowAffine_step t a x hw.1]
      exact ih (step a x) hw.2


/-- Exact native return multiplicity. With k=t+1 this is
zero or 5^min(k-1,v5(a-1)), where a is the actual word multiplier. -/
theorem r21_word_native_return_count (t : ℕ) (w : List Letter) :
    Nat.card (r21NativeReturns t w) = 0 ∨
      Nat.card (r21NativeReturns t w) =
        5 ^ min t (r21Val5 (t + 1) (r21WordMultiplier t w - 1)) := by
  simpa only [r21NativeReturns, r21AffineFixed, r21_wordAffine_as_affine] using
    r21_affine_fixed_count t (r21WordMultiplier t w) (r21WordIntercept t w) 4


end

theorem wordNumerator_pos {w : List Letter} (hw : w ≠ []) :
    0 < wordNumerator w := by
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons a w =>
      have ho : 0 < offset a := by
        cases a <;> norm_num [offset]
      have hp : 0 < (3 : ℕ) ^ wordTernary w := by positivity
      have hfirst : 0 < 3 ^ wordTernary w * offset a :=
        Nat.mul_pos hp ho
      change 0 < 3 ^ wordTernary w * offset a +
        2 ^ bitClock a * wordNumerator w
      omega

/-- Exact affine composition on every successful word, including the
empty word. No assumption of a return, a minimum, or distinct states. -/
theorem successful_word_equation {w : List Letter} {x : ℕ}
    (hs : Successful w x) :
    2 ^ wordClock w * walk w x =
      3 ^ wordTernary w * x + wordNumerator w := by
  induction w generalizing x with
  | nil =>
      simp [wordClock, wordTernary, wordNumerator, walk]
  | cons a w ih =>
      have htail := ih (x := step a x) (successful_tail hs)
      have hrow := step_equation a x hs.2.1
      simp only [wordClock, wordTernary, wordNumerator, walk, pow_add]
      calc
        (2 ^ bitClock a * 2 ^ wordClock w) * walk w (step a x) =
            2 ^ bitClock a * (2 ^ wordClock w * walk w (step a x)) := by
              ring
        _ = 2 ^ bitClock a *
              (3 ^ wordTernary w * step a x + wordNumerator w) :=
          congrArg (fun n : ℕ => 2 ^ bitClock a * n) htail
        _ = 3 ^ wordTernary w * (2 ^ bitClock a * step a x) +
              2 ^ bitClock a * wordNumerator w := by ring
        _ = (3 ^ ternaryClock a * 3 ^ wordTernary w) * x +
              (3 ^ wordTernary w * offset a +
                2 ^ bitClock a * wordNumerator w) := by
          rw [hrow]
          ring

/-- The positive cycle denominator and the exact natural-number
fixed-point equation. The subtraction is nontruncated because the
strict slope inequality is proved in the same theorem. -/
theorem strict_cycle_equation_nat {x : ℕ} {w : List Letter}
    (hw : w ≠ []) (hs : Successful w x) (hc : walk w x = x) :
    (3 : ℕ) ^ wordTernary w < 2 ^ wordClock w ∧
      x * (2 ^ wordClock w - 3 ^ wordTernary w) =
        wordNumerator w := by
  have he := successful_word_equation hs
  rw [hc] at he
  have hN := wordNumerator_pos hw
  have hlt : (3 : ℕ) ^ wordTernary w < 2 ^ wordClock w := by
    by_contra hnot
    have hle : (2 : ℕ) ^ wordClock w ≤ 3 ^ wordTernary w :=
      le_of_not_gt hnot
    have hm : (2 : ℕ) ^ wordClock w * x ≤
        3 ^ wordTernary w * x :=
      Nat.mul_le_mul_right x hle
    omega
  have hsplit : (2 : ℕ) ^ wordClock w =
      3 ^ wordTernary w + (2 ^ wordClock w - 3 ^ wordTernary w) := by
    omega
  have hm := congrArg (fun n : ℕ => n * x) hsplit
  change (2 : ℕ) ^ wordClock w * x =
    (3 ^ wordTernary w + (2 ^ wordClock w - 3 ^ wordTernary w)) * x at hm
  rw [add_mul] at hm
  have hprod :
      (2 ^ wordClock w - 3 ^ wordTernary w) * x =
        wordNumerator w := by
    omega
  exact ⟨hlt, (mul_comm x _).trans hprod⟩

/-- Headline theorem: the exact cycle equation over the integers,
together with strict contraction of the homogeneous slope. -/
theorem strict_cycle_equation {x : ℕ} {w : List Letter}
    (hw : w ≠ []) (hs : Successful w x) (hc : walk w x = x) :
    (3 : ℤ) ^ wordTernary w < 2 ^ wordClock w ∧
      (x : ℤ) * ((2 : ℤ) ^ wordClock w - (3 : ℤ) ^ wordTernary w) =
        (wordNumerator w : ℤ) := by
  obtain ⟨hlt, he⟩ := strict_cycle_equation_nat hw hs hc
  have hz := congrArg (fun n : ℕ => (n : ℤ)) he
  refine ⟨?_, ?_⟩
  · exact_mod_cast hlt
  · simpa only [Nat.cast_mul, Nat.cast_sub (le_of_lt hlt),
      Nat.cast_pow, Nat.cast_ofNat] using hz

/-- Arithmetic equivalence used for the reduced denominator.
The positivity hypothesis deliberately excludes the zero denominator. -/
theorem reduced_denominator_eq_one_iff_dvd {D N : ℕ}
    (hD : 0 < D) :
    D / Nat.gcd D N = 1 ↔ D ∣ N := by
  constructor
  · intro h
    have he : Nat.gcd D N * (D / Nat.gcd D N) = D :=
      Nat.mul_div_cancel_left' (Nat.gcd_dvd_left D N)
    rw [h, mul_one] at he
    simpa only [he] using (Nat.gcd_dvd_right D N)
  · intro h
    rw [Nat.gcd_eq_left h]
    exact Nat.div_self hD

/-- The original affine denominator divides the ordered word numerator
at every actual native integer cycle. -/
theorem strict_cycle_denominator_dvd {x : ℕ} {w : List Letter}
    (hw : w ≠ []) (hs : Successful w x) (hc : walk w x = x) :
    (2 ^ wordClock w - 3 ^ wordTernary w) ∣ wordNumerator w := by
  have h := strict_cycle_equation_nat hw hs hc
  exact ⟨x, h.2.symm.trans (mul_comm x _)⟩

/-- The reduced denominator of the rational affine fixed point is one
for every actual native integer cycle. -/
theorem strict_cycle_reduced_denominator {x : ℕ} {w : List Letter}
    (hw : w ≠ []) (hs : Successful w x) (hc : walk w x = x) :
    (2 ^ wordClock w - 3 ^ wordTernary w) /
        Nat.gcd (2 ^ wordClock w - 3 ^ wordTernary w) (wordNumerator w) = 1 := by
  have hlt := (strict_cycle_equation_nat hw hs hc).1
  have hD : 0 < (2 : ℕ) ^ wordClock w - 3 ^ wordTernary w := by
    omega
  exact (reduced_denominator_eq_one_iff_dvd hD).2
    (strict_cycle_denominator_dvd hw hs hc)

/-- The arithmetic test is equivalent to reduced denominator one for
any contracting word, whether or not a cycle is known to exist. -/
theorem word_reduced_denominator_eq_one_iff_dvd (w : List Letter)
    (hlt : (3 : ℕ) ^ wordTernary w < 2 ^ wordClock w) :
    (2 ^ wordClock w - 3 ^ wordTernary w) /
        Nat.gcd (2 ^ wordClock w - 3 ^ wordTernary w) (wordNumerator w) = 1 ↔
      (2 ^ wordClock w - 3 ^ wordTernary w) ∣ wordNumerator w := by
  apply reduced_denominator_eq_one_iff_dvd
  omega


theorem strictPredecessor_pair_unique
    {a b : Letter} {x z y : ℕ}
    (hx : Native x ∧ Guard a x ∧ step a x = y)
    (hz : Native z ∧ Guard b z ∧ step b z = y) :
    a = b ∧ x = z := by
  exact guarded_step_predecessor_unique
    hx.2.1 hz.2.1 (hx.2.2.trans hz.2.2.symm)

theorem strictPredecessor_unique
    {a : Letter} {x z y : ℕ}
    (hx : Native x ∧ Guard a x ∧ step a x = y)
    (hz : Native z ∧ Guard a z ∧ step a z = y) :
    x = z := by
  exact (strictPredecessor_pair_unique hx hz).2

theorem strictPredecessor_iff_existsUnique (a : Letter) (y : ℕ) :
    StrictPredecessor a y ↔
      ∃! x : ℕ, Native x ∧ Guard a x ∧ step a x = y := by
  constructor
  · rintro ⟨x, hx, hg, hxy⟩
    refine ⟨x, ⟨hx, hg, hxy⟩, ?_⟩
    intro z hz
    exact strictPredecessor_unique hz ⟨hx, hg, hxy⟩
  · rintro ⟨x, ⟨hx, hg, hxy⟩, _⟩
    exact ⟨x, hx, hg, hxy⟩

/-- The strict `A`-images form one class modulo `10 * 3^7`. -/
theorem strictPredecessor_A_iff_residue (y : ℕ) :
    StrictPredecessor .A y ↔ y % 21870 = 11799 := by
  constructor
  · rintro ⟨x, hx, ⟨q, hq, hqodd⟩, hxy⟩
    have hs := step_eq_of_quotient .A x q hq
    have hyq : y = 27 * q := by
      calc
        y = step .A x := hxy.symm
        _ = quotientFactor .A * q := hs
        _ = 27 * q := by rfl
    change x % 10 = 9 at hx
    norm_num [bitClock] at hq
    have hqmod : q % 810 = 437 := by omega
    have hqdiv := Nat.mod_add_div q 810
    have hydiv := Nat.mod_add_div y 21870
    omega
  · intro hy
    let n : ℕ := y / 21870
    have hy' : y = 11799 + 21870 * n := by
      have hdiv := Nat.mod_add_div y 21870
      dsimp [n]
      omega
    let x : ℕ := 11049 + 20480 * n
    let q : ℕ := 437 + 810 * n
    have hx : Native x := by
      unfold Native
      dsimp [x]
      omega
    have hq : 81 * x + 7 = 2 ^ bitClock .A * q := by
      norm_num [x, q, bitClock]; omega
    have hqodd : q % 2 = 1 := by
      dsimp [q]
      omega
    have hg : Guard .A x := ⟨q, hq, hqodd⟩
    refine ⟨x, hx, hg, ?_⟩
    rw [step_eq_of_quotient .A x q hq]
    change 27 * q = y
    rw [hy']
    dsimp [q]
    omega

/-- The strict `B`-images form one class modulo `10 * 3^10`. -/
theorem strictPredecessor_B_iff_residue (y : ℕ) :
    StrictPredecessor .B y ↔ y % 590490 = 729 := by
  constructor
  · rintro ⟨x, hx, ⟨q, hq, hqodd⟩, hxy⟩
    have hs := step_eq_of_quotient .B x q hq
    have hyq : y = 729 * q := by
      calc
        y = step .B x := hxy.symm
        _ = quotientFactor .B * q := hs
        _ = 729 * q := by rfl
    change x % 10 = 9 at hx
    norm_num [bitClock] at hq
    have hqmod : q % 810 = 1 := by omega
    have hqdiv := Nat.mod_add_div q 810
    have hydiv := Nat.mod_add_div y 590490
    omega
  · intro hy
    let n : ℕ := y / 590490
    have hy' : y = 729 + 590490 * n := by
      have hdiv := Nat.mod_add_div y 590490
      dsimp [n]
      omega
    let x : ℕ := 809 + 655360 * n
    let q : ℕ := 1 + 810 * n
    have hx : Native x := by
      unfold Native
      dsimp [x]
      omega
    have hq : 81 * x + 7 = 2 ^ bitClock .B * q := by
      norm_num [x, q, bitClock]; omega
    have hqodd : q % 2 = 1 := by
      dsimp [q]
      omega
    have hg : Guard .B x := ⟨q, hq, hqodd⟩
    refine ⟨x, hx, hg, ?_⟩
    rw [step_eq_of_quotient .B x q hq]
    change 729 * q = y
    rw [hy']
    dsimp [q]
    omega

/-- Equivalent `A` criterion split into the native and ternary coordinates. -/
theorem strictPredecessor_A_iff_native_ternary (y : ℕ) :
    StrictPredecessor .A y ↔ Native y ∧ y % 2187 = 864 := by
  rw [strictPredecessor_A_iff_residue]
  unfold Native
  constructor
  · intro h
    constructor <;> omega
  · rintro ⟨h10, h3⟩
    omega

/-- Equivalent `B` criterion split into the native and ternary coordinates. -/
theorem strictPredecessor_B_iff_native_ternary (y : ℕ) :
    StrictPredecessor .B y ↔ Native y ∧ y % 59049 = 729 := by
  rw [strictPredecessor_B_iff_residue]
  unfold Native
  constructor
  · intro h
    constructor <;> omega
  · rintro ⟨h10, h3⟩
    omega



theorem oneStepBackwardPeriod_eq :
    oneStepBackwardPeriod = 10 * 3 ^ 10 := by
  norm_num [oneStepBackwardPeriod]




theorem aBackwardResidues_card : aBackwardResidues.card = 27 := by
  simp [aBackwardResidues]

theorem a_residue_iff_period_mem (y : ℕ) :
    y % 21870 = 11799 ↔
      y % oneStepBackwardPeriod ∈ aBackwardResidues := by
  unfold oneStepBackwardPeriod
  constructor
  · intro hy
    let i : ℕ := (y / 21870) % 27
    have hi : i < 27 := by
      dsimp [i]
      exact Nat.mod_lt _ (by norm_num)
    apply Finset.mem_map.mpr
    refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
    change 11799 + 21870 * i = y % 590490
    have h1 := Nat.mod_add_div y 21870
    have h2 := Nat.mod_add_div (y / 21870) 27
    have h3 := Nat.mod_add_div y 590490
    dsimp [i]
    omega
  · intro hy
    rcases Finset.mem_map.mp hy with ⟨i, hi, heq⟩
    have hi' : i < 27 := Finset.mem_range.mp hi
    change 11799 + 21870 * i = y % 590490 at heq
    have h1 := Nat.mod_add_div y 21870
    have h2 := Nat.mod_add_div y 590490
    omega


theorem oneStepBackwardResidues_card :
    oneStepBackwardResidues.card = 28 := by
  have hnot : 729 ∉ aBackwardResidues := by
    intro h
    rcases Finset.mem_map.mp h with ⟨i, hi, heq⟩
    have hi' : i < 27 := Finset.mem_range.mp hi
    change 11799 + 21870 * i = 729 at heq
    omega
  calc
    oneStepBackwardResidues.card = aBackwardResidues.card + 1 := by
      unfold oneStepBackwardResidues
      exact Finset.card_insert_of_notMem hnot
    _ = 28 := by rw [aBackwardResidues_card]

theorem hasStrictPredecessor_iff_periodResidue (y : ℕ) :
    HasStrictPredecessor y ↔
      y % oneStepBackwardPeriod ∈ oneStepBackwardResidues := by
  constructor
  · rintro ⟨a, ha⟩
    simp only [oneStepBackwardResidues, Finset.mem_insert]
    cases a with
    | A =>
        exact Or.inr
          ((a_residue_iff_period_mem y).mp
            ((strictPredecessor_A_iff_residue y).mp ha))
    | B =>
        apply Or.inl
        simpa [oneStepBackwardPeriod] using
          ((strictPredecessor_B_iff_residue y).mp ha)
  · intro h
    have h' :
        y % oneStepBackwardPeriod = 729 ∨
          y % oneStepBackwardPeriod ∈ aBackwardResidues := by
      simpa only [oneStepBackwardResidues, Finset.mem_insert] using h
    rcases h' with hB | hA
    · refine ⟨.B, (strictPredecessor_B_iff_residue y).mpr ?_⟩
      simpa [oneStepBackwardPeriod] using hB
    · refine ⟨.A, (strictPredecessor_A_iff_residue y).mpr ?_⟩
      exact (a_residue_iff_period_mem y).mpr hA

theorem oneStepBackwardResidues_lt
    {r : ℕ} (hr : r ∈ oneStepBackwardResidues) :
    r < oneStepBackwardPeriod := by
  have hr' : r = 729 ∨ r ∈ aBackwardResidues := by
    simpa only [oneStepBackwardResidues, Finset.mem_insert] using hr
  rcases hr' with hrB | hrA
  · subst r
    norm_num [oneStepBackwardPeriod]
  · rcases Finset.mem_map.mp hrA with ⟨i, hi, heq⟩
    have hi' : i < 27 := Finset.mem_range.mp hi
    change 11799 + 21870 * i = r at heq
    unfold oneStepBackwardPeriod
    omega


theorem oneStepBackwardWindow_eq_residues :
    oneStepBackwardWindow = oneStepBackwardResidues := by
  apply Finset.ext
  intro y
  simp only [oneStepBackwardWindow, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hylt, hy⟩
    simpa [Nat.mod_eq_of_lt hylt] using hy
  · intro hy
    have hylt := oneStepBackwardResidues_lt hy
    refine ⟨hylt, ?_⟩
    simpa [Nat.mod_eq_of_lt hylt] using hy

theorem mem_oneStepBackwardWindow_iff {y : ℕ} :
    y ∈ oneStepBackwardWindow ↔
      y < oneStepBackwardPeriod ∧ HasStrictPredecessor y := by
  simp only [oneStepBackwardWindow, Finset.mem_filter, Finset.mem_range,
    hasStrictPredecessor_iff_periodResidue]

theorem oneStepBackwardWindow_card :
    oneStepBackwardWindow.card = 28 := by
  rw [oneStepBackwardWindow_eq_residues, oneStepBackwardResidues_card]




theorem backwardNativeResidues_spec {y : ℕ} :
    y ∈ backwardNativeResidues ↔
      y < oneStepBackwardPeriod ∧ Native y := by
  constructor
  · intro hy
    rcases Finset.mem_map.mp hy with ⟨i, hi, heq⟩
    have hi' : i < 59049 := Finset.mem_range.mp hi
    change 9 + 10 * i = y at heq
    constructor
    · unfold oneStepBackwardPeriod
      omega
    · unfold Native
      omega
  · rintro ⟨hylt, hyNative⟩
    let i : ℕ := y / 10
    have hi : i < 59049 := by
      dsimp [i]
      unfold oneStepBackwardPeriod at hylt
      omega
    apply Finset.mem_map.mpr
    refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
    change 9 + 10 * i = y
    have hdiv := Nat.mod_add_div y 10
    dsimp [i]
    unfold Native at hyNative
    omega

theorem backwardNativeResidues_card :
    backwardNativeResidues.card = 59049 := by
  simp [backwardNativeResidues]

/-- Exact relative one-step density: `28 / 59049` inside the native section. -/
theorem oneStepBackward_density_counts :
    oneStepBackwardWindow.card = 28 ∧
      backwardNativeResidues.card = 59049 := by
  exact ⟨oneStepBackwardWindow_card, backwardNativeResidues_card⟩

theorem oneStepBackward_relative_density :
    oneStepBackwardWindow.card * 59049 =
      28 * backwardNativeResidues.card := by
  rw [oneStepBackwardWindow_card, backwardNativeResidues_card]

theorem repeated_word_clock_le
    {y y' H : ℕ} {u : List Letter}
    (hy : Successful u y) (hy' : Successful u y')
    (hne : y ≠ y') (hH : y ≤ H) (hH' : y' ≤ H) :
    10 * 2 ^ wordClock u ≤ H := by
  by_contra hle
  have hlt : H < 10 * 2 ^ wordClock u := Nat.lt_of_not_ge hle
  apply hne
  exact (successful_cylinder_modEq hy hy').eq_of_lt_of_lt
    (lt_of_le_of_lt hH hlt) (lt_of_le_of_lt hH' hlt)


/-- Two distinct starts of the same successful word in a band are
separated by at least the cylinder modulus. Only the width matters.
Native membership is already part of Successful. -/
theorem band_word_injective
    {m W y y' : ℕ} {u : List Letter}
    (hlo : m ≤ y) (hlt : y < y') (hhi : y' ≤ m + W)
    (hy : Successful u y) (hy' : Successful u y') :
    10 * 2 ^ wordClock u ≤ W := by
  have hgap : y + 10 * 2 ^ wordClock u ≤ y' :=
    (successful_cylinder_modEq hy hy').add_le_of_lt hlt
  omega

/-- A common successful word reaching the threshold k determines its
start uniquely in a band narrower than the threshold cylinder. -/
theorem band_successful_word_eq
    {m W k x y : ℕ} {u : List Letter}
    (hwidth : W < 10 * 2 ^ k)
    (hxlo : m ≤ x) (hxhi : x ≤ m + W)
    (hylo : m ≤ y) (hyhi : y ≤ m + W)
    (hx : Successful u x) (hy : Successful u y)
    (hclock : k ≤ wordClock u) :
    x = y := by
  have hpow : (2 : ℕ) ^ k ≤ 2 ^ wordClock u :=
    Nat.pow_le_pow_of_le (by norm_num : 1 < (2 : ℕ)) hclock
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hgap := band_word_injective hxlo hlt hyhi hx hy
    omega
  · have hgap := band_word_injective hylo hgt hxhi hy hx
    omega

/-- A map assigning the first clock-crossing prefix of a successful
itinerary is injective on the states of a sufficiently narrow band.
IsClockCutoff requires every proper prefix to have clock below k.
The finite words need not all have the same length. -/
theorem band_truncated_word_injective
    {m W k : ℕ} {S : Finset ℕ}
    (w : ℕ → List Letter)
    (hwidth : W < 10 * 2 ^ k)
    (hband : ∀ y ∈ S, m ≤ y ∧ y ≤ m + W)
    (hw : ∀ y ∈ S, IsClockCutoff k (w y) ∧ Successful (w y) y) :
    Set.InjOn w (↑S : Set ℕ) := by
  intro x hx y hy hxy
  change x ∈ S at hx
  change y ∈ S at hy
  have hy' : Successful (w x) y := by
    rw [hxy]
    exact (hw y hy).2
  exact band_successful_word_eq hwidth
    (hband x hx).1 (hband x hx).2 (hband y hy).1 (hband y hy).2
    (hw x hx).2 hy' (hw x hx).1.1

/-- Cardinality bound for an explicitly assigned first-crossing word.
The codomain is the finite family of all minimal clock-cutoff words,
not the family of words of some prescribed letter length. -/
theorem band_state_card_le
    {m W k : ℕ} {S : Finset ℕ}
    (w : ℕ → List Letter)
    (hwidth : W < 10 * 2 ^ k)
    (hband : ∀ y ∈ S, m ≤ y ∧ y ≤ m + W)
    (hw : ∀ y ∈ S, IsClockCutoff k (w y) ∧ Successful (w y) y) :
    S.card ≤ (clockCutoffWords k).card := by
  apply Finset.card_le_card_of_injOn w
  · intro y hy
    exact (mem_clockCutoffWords_iff k (w y)).2 (hw y hy).1
  · exact band_truncated_word_injective w hwidth hband hw

/-- Existence of any successful itinerary reaching clock k suffices:
the base theorem supplies its unique first clock-crossing prefix.
Thus no assignment of already truncated words is needed as input. -/
theorem band_state_card_le_of_reachesClock
    {m W k : ℕ} {S : Finset ℕ}
    (hwidth : W < 10 * 2 ^ k)
    (hband : ∀ y ∈ S, m ≤ y ∧ y ≤ m + W)
    (hreach : ∀ y ∈ S, ∃ v : List Letter,
      Successful v y ∧ k ≤ wordClock v) :
    S.card ≤ (clockCutoffWords k).card := by
  classical
  have hex : ∀ y : ℕ, ∃ u : List Letter,
      y ∈ S → IsClockCutoff k u ∧ Successful u y := by
    intro y
    by_cases hy : y ∈ S
    · rcases existsUnique_successful_clockCutoff (hreach y hy) with
        ⟨u, hu, _⟩
      exact ⟨u, fun _ =>
        ⟨(mem_clockCutoffWords_iff k u).1 hu.1, hu.2⟩⟩
    · exact ⟨[], fun h => False.elim (hy h)⟩
  choose w hw using hex
  exact band_state_card_le w hwidth hband hw





theorem erasureShift_pos : 0 < erasureShift := by
  norm_num [erasureShift]

theorem erasureSlope_pos (a : Letter) : 0 < erasureSlope a := by
  unfold erasureSlope
  positivity

/-- The rational affine row agrees with the original natural step on
every guarded input; no real approximation is involved. -/
theorem erasureSlope_step (a : Letter) (x : ℕ) (hg : Guard a x) :
    (step a x : ℚ) = erasureSlope a * ((x : ℚ) + erasureShift) := by
  have he : (2 : ℚ) ^ bitClock a * (step a x : ℚ) =
      (3 : ℚ) ^ ternaryClock a * (x : ℚ) + (offset a : ℚ) := by
    exact_mod_cast step_equation a x hg
  cases a <;>
    norm_num [bitClock, ternaryClock, offset, erasureSlope, erasureShift]
      at he ⊢ <;>
    linarith




theorem erasureSuffix_self (e : ℕ → Letter) (i : ℕ) :
    erasureSuffix e i i = 1 := by
  simp [erasureSuffix]

theorem erasureSuffix_succ (e : ℕ → Letter) {i n : ℕ} (hi : i ≤ n) :
    erasureSuffix e i (n + 1) = erasureSuffix e i n * erasureSlope (e n) := by
  unfold erasureSuffix
  rw [show n + 1 - i = n - i + 1 by omega,
    Finset.prod_range_succ, show i + (n - i) = n by omega]

theorem erasureSuffix_nonneg (e : ℕ → Letter) (i n : ℕ) :
    0 ≤ erasureSuffix e i n := by
  unfold erasureSuffix
  exact Finset.prod_nonneg (fun j _ => (erasureSlope_pos (e (i + j))).le)

/-- Only marked indices strictly below the terminal cut contribute.
The new terminal row multiplies all old contributions by its slope,
and contributes its own slope if it is marked. -/
theorem erasure_marked_sum_succ (e : ℕ → Letter) (E : Finset ℕ) (n : ℕ) :
    (∑ i ∈ (Finset.range (n + 1)).filter (fun i => i ∈ E),
      erasureSuffix e i (n + 1)) =
      erasureSlope (e n) *
        (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), erasureSuffix e i n) +
      (if n ∈ E then erasureSlope (e n) else 0) := by
  simp only [Finset.sum_filter, Finset.sum_range_succ]
  have hsum :
      (∑ i ∈ Finset.range n, if i ∈ E then erasureSuffix e i (n + 1) else 0) =
        erasureSlope (e n) *
          (∑ i ∈ Finset.range n, if i ∈ E then erasureSuffix e i n else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [erasureSuffix_succ e (Nat.le_of_lt (Finset.mem_range.mp hi))]
    by_cases hm : i ∈ E <;> simp [hm, mul_comm]
  rw [hsum, erasureSuffix_succ e (le_refl n), erasureSuffix_self, one_mul]

/-- Exact erasure identity for any rational affine orbit.
Neither positivity of x nor the literal integer guards are needed.
The erased prediction is started at the same initial state x 0. -/
theorem erasure_identity
    (e : ℕ → Letter) (E : Finset ℕ) (x : ℕ → ℚ) (n : ℕ)
    (hrow : ∀ i < n, x (i + 1) = erasureSlope (e i) * (x i + erasureShift)) :
    x n - erasurePrediction e E (x 0) n =
      erasureShift *
        (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), erasureSuffix e i n) := by
  induction n with
  | zero => simp [erasurePrediction]
  | succ n ih =>
      have hprev := ih (fun i hi => hrow i (by omega))
      rw [hrow n (by omega), erasurePrediction, erasure_marked_sum_succ]
      by_cases hm : n ∈ E
      · simp only [if_pos hm, add_zero]
        linear_combination erasureSlope (e n) * hprev
      · simp only [if_neg hm, add_zero]
        linear_combination erasureSlope (e n) * hprev

/-- The identity specialized to the recursively defined full orbit. -/
theorem erasure_orbit_identity
    (e : ℕ → Letter) (E : Finset ℕ) (x0 : ℚ) (n : ℕ) :
    erasureOrbit e x0 n - erasurePrediction e E x0 n =
      erasureShift *
        (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), erasureSuffix e i n) := by
  exact erasure_identity e E (erasureOrbit e x0) n (fun _ _ => rfl)

/-- Erasing positive affine increments never increases the final value,
even when the initial rational state is negative. -/
theorem erasure_error_nonneg
    (e : ℕ → Letter) (E : Finset ℕ) (x : ℕ → ℚ) (n : ℕ)
    (hrow : ∀ i < n, x (i + 1) = erasureSlope (e i) * (x i + erasureShift)) :
    0 ≤ x n - erasurePrediction e E (x 0) n := by
  rw [erasure_identity e E x n hrow]
  exact mul_nonneg erasureShift_pos.le
    (Finset.sum_nonneg (fun i _ => erasureSuffix_nonneg e i n))

/-- The complete suffix dominates the propagation of just the initial
state of the suffix; subsequent positive offsets can only increase it. -/
theorem erasure_suffix_mul_state_le
    (e : ℕ → Letter) (x : ℕ → ℚ) (i n : ℕ)
    (hi : i ≤ n)
    (hrow : ∀ j < n, x (j + 1) = erasureSlope (e j) * (x j + erasureShift)) :
    erasureSuffix e i n * x i ≤ x n := by
  induction n with
  | zero =>
      have h : i = 0 := by omega
      subst i
      rw [erasureSuffix_self, one_mul]
  | succ n ih =>
      by_cases he : i = n + 1
      · subst i
        rw [erasureSuffix_self, one_mul]
      · have hi' : i ≤ n := by omega
        have hprev := ih hi' (fun j hj => hrow j (by omega))
        have ha := (erasureSlope_pos (e n)).le
        rw [erasureSuffix_succ e hi', hrow n (by omega)]
        calc
          _ = erasureSlope (e n) * (erasureSuffix e i n * x i) := by ring
          _ ≤ erasureSlope (e n) * x n := mul_le_mul_of_nonneg_left hprev ha
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [erasureShift_pos]) ha

/-- A stronger suffix bound retaining the affine increment of the first
row i, and discarding only the later increments. -/
theorem erasure_suffix_mul_shifted_state_le
    (e : ℕ → Letter) (x : ℕ → ℚ) (i n : ℕ)
    (hi : i < n)
    (hrow : ∀ j < n, x (j + 1) = erasureSlope (e j) * (x j + erasureShift)) :
    erasureSuffix e i n * (x i + erasureShift) ≤ x n := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases he : i = n
      · subst i
        rw [erasureSuffix_succ e (le_refl n), erasureSuffix_self, one_mul,
          hrow n (by omega)]
      · have hi' : i < n := by omega
        have hprev := ih hi' (fun j hj => hrow j (by omega))
        have ha := (erasureSlope_pos (e n)).le
        rw [erasureSuffix_succ e hi'.le, hrow n (by omega)]
        calc
          _ = erasureSlope (e n) *
                (erasureSuffix e i n * (x i + erasureShift)) := by ring
          _ ≤ erasureSlope (e n) * x n := mul_le_mul_of_nonneg_left hprev ha
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [erasureShift_pos]) ha

/-- Common summation step for bounds using either x i or x i + c
as the positive local normalization. -/
theorem erasure_error_le_of_suffix_bound
    (e : ℕ → Letter) (E : Finset ℕ) (x d : ℕ → ℚ) (n : ℕ)
    (hrow : ∀ i < n, x (i + 1) = erasureSlope (e i) * (x i + erasureShift))
    (hd : ∀ i ∈ (Finset.range n).filter (fun i => i ∈ E), 0 < d i)
    (hbound : ∀ i ∈ (Finset.range n).filter (fun i => i ∈ E),
      erasureSuffix e i n * d i ≤ x n) :
    x n - erasurePrediction e E (x 0) n ≤
      erasureShift * x n *
        (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), 1 / d i) := by
  have hsum :
      (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), erasureSuffix e i n) ≤
        ∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), x n / d i := by
    apply Finset.sum_le_sum
    intro i hi
    exact (le_div_iff₀ (hd i hi)).2 (hbound i hi)
  have hfactor :
      (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), x n / d i) =
        x n * (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), 1 / d i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [div_eq_mul_inv]
  rw [erasure_identity e E x n hrow]
  calc
    _ ≤ erasureShift *
        (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), x n / d i) :=
      mul_le_mul_of_nonneg_left hsum erasureShift_pos.le
    _ = _ := by rw [hfactor, ← mul_assoc]

/-- True terminal-state bound. The proposed replacement of x n by
(product of all slopes)*x 0 is in general false: already with two rows
and just the second row erased it underestimates the exact error,
since x 1 = a_0*(x 0+c) > a_0*x 0 for positive x 0. -/
theorem erasure_error_le
    (e : ℕ → Letter) (E : Finset ℕ) (x : ℕ → ℚ) (n : ℕ)
    (hrow : ∀ i < n, x (i + 1) = erasureSlope (e i) * (x i + erasureShift))
    (hpos : ∀ i ∈ (Finset.range n).filter (fun i => i ∈ E), 0 < x i) :
    x n - erasurePrediction e E (x 0) n ≤
      erasureShift * x n *
        (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), 1 / x i) := by
  apply erasure_error_le_of_suffix_bound e E x x n hrow hpos
  intro i hi
  have hin := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  exact erasure_suffix_mul_state_le e x i n hin.le hrow

/-- Sharper true bound: retain the first increment in each suffix. -/
theorem erasure_error_le_shifted
    (e : ℕ → Letter) (E : Finset ℕ) (x : ℕ → ℚ) (n : ℕ)
    (hrow : ∀ i < n, x (i + 1) = erasureSlope (e i) * (x i + erasureShift))
    (hpos : ∀ i ∈ (Finset.range n).filter (fun i => i ∈ E),
      0 < x i + erasureShift) :
    x n - erasurePrediction e E (x 0) n ≤
      erasureShift * x n *
        (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), 1 / (x i + erasureShift)) := by
  apply erasure_error_le_of_suffix_bound e E x (fun i => x i + erasureShift) n hrow hpos
  intro i hi
  have hin := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  exact erasure_suffix_mul_shifted_state_le e x i n hin hrow

/-- Relative error is controlled by the reciprocal heights of the
actual marked states, normalized by the true terminal state. -/
theorem erasure_relative_error_le
    (e : ℕ → Letter) (E : Finset ℕ) (x : ℕ → ℚ) (n : ℕ)
    (hrow : ∀ i < n, x (i + 1) = erasureSlope (e i) * (x i + erasureShift))
    (hpos : ∀ i ∈ (Finset.range n).filter (fun i => i ∈ E), 0 < x i)
    (hn : 0 < x n) :
    (x n - erasurePrediction e E (x 0) n) / x n ≤
      erasureShift *
        (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), 1 / x i) := by
  apply (div_le_iff₀ hn).2
  calc
    _ ≤ erasureShift * x n *
          (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), 1 / x i) :=
      erasure_error_le e E x n hrow hpos
    _ = _ := by ring

/-- In particular, erasing only rows at height at least Y gives relative
error at most c times the number of erased rows divided by Y.
The filter makes this valid even if E contains indices outside the word. -/
theorem erasure_relative_error_le_height
    (e : ℕ → Letter) (E : Finset ℕ) (x : ℕ → ℚ) (n : ℕ) (Y : ℚ)
    (hrow : ∀ i < n, x (i + 1) = erasureSlope (e i) * (x i + erasureShift))
    (hY : 0 < Y)
    (hmarked : ∀ i ∈ (Finset.range n).filter (fun i => i ∈ E), Y ≤ x i)
    (hn : 0 < x n) :
    (x n - erasurePrediction e E (x 0) n) / x n ≤
      erasureShift * (((Finset.range n).filter (fun i => i ∈ E)).card : ℚ) / Y := by
  have hpos : ∀ i ∈ (Finset.range n).filter (fun i => i ∈ E), 0 < x i :=
    fun i hi => lt_of_lt_of_le hY (hmarked i hi)
  have hsum :
      (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), 1 / x i) ≤
        (((Finset.range n).filter (fun i => i ∈ E)).card : ℚ) / Y := by
    calc
      _ ≤ ∑ _i ∈ (Finset.range n).filter (fun i => i ∈ E), (1 : ℚ) / Y := by
        apply Finset.sum_le_sum
        intro i hi
        exact one_div_le_one_div_of_le hY (hmarked i hi)
      _ = _ := by simp [div_eq_mul_inv, nsmul_eq_mul]
  calc
    _ ≤ erasureShift *
          (∑ i ∈ (Finset.range n).filter (fun i => i ∈ E), 1 / x i) :=
      erasure_relative_error_le e E x n hrow hpos hn
    _ ≤ erasureShift *
          ((((Finset.range n).filter (fun i => i ∈ E)).card : ℚ) / Y) :=
      mul_le_mul_of_nonneg_left hsum erasureShift_pos.le
    _ = _ := by rw [mul_div_assoc]



/-- Congruence modulo `10` transports the native input condition. -/
theorem native_of_modEq {x y : ℕ} (hx : Native x)
    (hxy : Nat.ModEq 10 x y) : Native y := by
  unfold Native at hx ⊢
  change x % 10 = y % 10 at hxy
  exact hxy.symm.trans hx

/-- Exact valuation `bitClock a` is the single nonzero bit modulo the
next power of two. -/
theorem guard_iff_exact_binary_residue (a : Letter) (x : ℕ) :
    Guard a x ↔
      Nat.ModEq (2 ^ (bitClock a + 1)) (81 * x + 7)
        (2 ^ bitClock a) := by
  constructor
  · rintro ⟨q, hq, hodd⟩
    have hqmod : Nat.ModEq 2 q 1 := by
      change q % 2 = 1 % 2
      simpa using hodd
    have hm := Nat.ModEq.mul_left' (2 ^ bitClock a) hqmod
    simpa only [pow_succ, mul_one, hq] using hm
  · intro hm
    have hlt : 2 ^ bitClock a < 2 ^ (bitClock a + 1) := by
      rw [pow_succ]
      have hp : 0 < 2 ^ bitClock a := by positivity
      omega
    change
      (81 * x + 7) % 2 ^ (bitClock a + 1) =
        (2 ^ bitClock a) % 2 ^ (bitClock a + 1) at hm
    rw [Nat.mod_eq_of_lt hlt] at hm
    refine
      ⟨2 * ((81 * x + 7) / 2 ^ (bitClock a + 1)) + 1, ?_, ?_⟩
    · calc
        81 * x + 7 =
            (81 * x + 7) % 2 ^ (bitClock a + 1) +
              2 ^ (bitClock a + 1) *
                ((81 * x + 7) / 2 ^ (bitClock a + 1)) :=
          (Nat.mod_add_div (81 * x + 7)
            (2 ^ (bitClock a + 1))).symm
        _ = 2 ^ bitClock a +
              2 ^ (bitClock a + 1) *
                ((81 * x + 7) / 2 ^ (bitClock a + 1)) := by
          rw [hm]
        _ = 2 ^ bitClock a *
              (2 * ((81 * x + 7) / 2 ^ (bitClock a + 1)) + 1) := by
          rw [pow_succ]
          ring
    · omega

/-- The `A` guard is exactly residue `2^11` modulo `2^12`. -/
theorem guard_A_iff_exact_binary_residue (x : ℕ) :
    Guard Letter.A x ↔ Nat.ModEq 4096 (81 * x + 7) 2048 := by
  have h := guard_iff_exact_binary_residue Letter.A x
  norm_num [bitClock] at h
  exact h

/-- The `B` guard is exactly residue `2^16` modulo `2^17`. -/
theorem guard_B_iff_exact_binary_residue (x : ℕ) :
    Guard Letter.B x ↔ Nat.ModEq 131072 (81 * x + 7) 65536 := by
  have h := guard_iff_exact_binary_residue Letter.B x
  norm_num [bitClock] at h
  exact h

theorem guard_B_not_guard_A {x : ℕ} (hB : Guard Letter.B x) :
    ¬ Guard Letter.A x := by
  intro hA
  have hA' := (guard_iff_padic Letter.A x).1 hA
  have hB' := (guard_iff_padic Letter.B x).1 hB
  have hclock : bitClock Letter.A = bitClock Letter.B :=
    hA'.symm.trans hB'
  norm_num [bitClock] at hclock

/-- The exact affine difference relation over the integers. -/
theorem successful_affine_difference
    {u : List Letter} {y y' : ℕ}
    (hy : Successful u y) (hy' : Successful u y') :
    (2 : ℤ) ^ wordClock u *
        ((walk u y : ℤ) - (walk u y' : ℤ)) =
      (3 : ℤ) ^ wordTernary u * ((y : ℤ) - (y' : ℤ)) := by
  have hyEq := congrArg (fun n : ℕ => (n : ℤ))
    (successful_word_equation hy)
  have hyEq' := congrArg (fun n : ℕ => (n : ℤ))
    (successful_word_equation hy')
  push_cast at hyEq hyEq'
  linear_combination hyEq - hyEq'

/-- Congruence form of `successful_affine_difference`: the binary clock
can be cancelled from the exact affine relation. -/
theorem successful_walk_modEq_of_initial
    {u : List Letter} {y y' m : ℕ}
    (hy : Successful u y) (hy' : Successful u y')
    (hyy : Nat.ModEq (2 ^ wordClock u * m) y y') :
    Nat.ModEq m (walk u y) (walk u y') := by
  have hadd :=
    (hyy.mul_left (3 ^ wordTernary u)).add_right (wordNumerator u)
  rw [← successful_word_equation hy,
    ← successful_word_equation hy'] at hadd
  exact Nat.ModEq.mul_left_cancel'
    (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)) hadd

/-- Exact guards are invariant under congruence modulo their next binary
bit. -/
theorem guard_of_modEq
    {a : Letter} {x y : ℕ} (hx : Guard a x)
    (hxy : Nat.ModEq (2 ^ (bitClock a + 1)) x y) : Guard a y := by
  apply (guard_iff_exact_binary_residue a y).2
  have hlinear :
      Nat.ModEq (2 ^ (bitClock a + 1))
        (81 * y + 7) (81 * x + 7) :=
    (hxy.symm.mul_left 81).add_right 7
  exact hlinear.trans ((guard_iff_exact_binary_residue a x).1 hx)

/-- A successful finite word is stable on its full cylinder modulus. -/
theorem successful_of_modEq
    {w : List Letter} {x y : ℕ} (hx : Successful w x)
    (hxy : Nat.ModEq (10 * 2 ^ wordClock w) x y) : Successful w y := by
  induction w generalizing x y with
  | nil =>
      have h10 : Nat.ModEq 10 x y := by
        simpa only [wordClock, pow_zero, mul_one] using hxy
      exact ⟨native_of_modEq hx.1 h10, trivial⟩
  | cons a w ih =>
      have h10 : Nat.ModEq 10 x y := by
        apply hxy.of_dvd
        exact ⟨2 ^ wordClock (a :: w), rfl⟩
      have hnative : Native y := native_of_modEq hx.1 h10
      have hguardMod :
          Nat.ModEq (2 ^ (bitClock a + 1)) x y := by
        apply hxy.of_dvd
        refine ⟨5 * 2 ^ wordClock w, ?_⟩
        simp only [wordClock, pow_add]
        ring
      have hguard : Guard a y := guard_of_modEq hx.2.1 hguardMod
      have hadd :=
        (hxy.mul_left (3 ^ ternaryClock a)).add_right (offset a)
      rw [← step_equation a x hx.2.1,
        ← step_equation a y hguard] at hadd
      have hmod :
          10 * 2 ^ wordClock (a :: w) =
            2 ^ bitClock a * (10 * 2 ^ wordClock w) := by
        simp only [wordClock, pow_add]
        ring
      rw [hmod] at hadd
      have hstep :
          Nat.ModEq (10 * 2 ^ wordClock w) (step a x) (step a y) :=
        Nat.ModEq.mul_left_cancel'
          (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)) hadd
      have htail : Successful w (step a y) :=
        ih (x := step a x) (y := step a y) (successful_tail hx) hstep
      exact ⟨hnative, ⟨hguard, htail.2⟩⟩

/-- The cylinder of any inhabited successful word is exactly one residue
class, not merely contained in one. -/
theorem successful_cylinder_iff_modEq
    {w : List Letter} {r : ℕ} (hr : Successful w r) (y : ℕ) :
    Successful w y ↔ Nat.ModEq (10 * 2 ^ wordClock w) y r := by
  constructor
  · intro hy
    exact successful_cylinder_modEq hy hr
  · intro hyr
    exact successful_of_modEq hr hyr.symm

/-- At the state reached after `u`, an `A` continuation has valuation
exactly `11`. -/
theorem successful_A_endpoint_exact_residue
    {u : List Letter} {y : ℕ}
    (hy : Successful (u ++ [Letter.A]) y) :
    Nat.ModEq 4096 (81 * walk u y + 7) 2048 := by
  exact (guard_A_iff_exact_binary_residue (walk u y)).1
    (successful_suffix hy).2.1

/-- At the state reached after `u`, a `B` continuation has valuation
exactly `16`. -/
theorem successful_B_endpoint_exact_residue
    {u : List Letter} {y : ℕ}
    (hy : Successful (u ++ [Letter.B]) y) :
    Nat.ModEq 131072 (81 * walk u y + 7) 65536 := by
  exact (guard_B_iff_exact_binary_residue (walk u y)).1
    (successful_suffix hy).2.1

/-- Sharp finite separation at the next binary bit.  The second start
may take `B`, or may admit no next strict guard at all. -/
theorem cylinder_separation
    {u : List Letter} {y y' : ℕ}
    (hyA : Successful (u ++ [Letter.A]) y)
    (hy' : Successful u y')
    (hnext :
      Guard Letter.B (walk u y') ∨
        ¬ ∃ a : Letter, Guard a (walk u y')) :
    ¬ Nat.ModEq (2 ^ (wordClock u + 12)) y y' := by
  intro hyy
  have hy : Successful u y := successful_prefix hyA
  have hscaled :
      Nat.ModEq (2 ^ wordClock u * 2 ^ 12) y y' := by
    simpa only [pow_add] using hyy
  have hend : Nat.ModEq (2 ^ 12) (walk u y) (walk u y') :=
    successful_walk_modEq_of_initial hy hy' hscaled
  have hguardA : Guard Letter.A (walk u y) :=
    (successful_suffix hyA).2.1
  have hguardA' : Guard Letter.A (walk u y') := by
    apply guard_of_modEq hguardA
    change Nat.ModEq (2 ^ 12) (walk u y) (walk u y')
    exact hend
  have hnotA : ¬ Guard Letter.A (walk u y') := by
    rcases hnext with hB | hnone
    · exact guard_B_not_guard_A hB
    · intro hA
      exact hnone ⟨Letter.A, hA⟩
  exact hnotA hguardA'

/-- Direct `A`-versus-`B` specialization of `cylinder_separation`. -/
theorem cylinder_separation_AB
    {u : List Letter} {y y' : ℕ}
    (hyA : Successful (u ++ [Letter.A]) y)
    (hyB : Successful (u ++ [Letter.B]) y') :
    ¬ Nat.ModEq (2 ^ (wordClock u + 12)) y y' := by
  apply cylinder_separation hyA (successful_prefix hyB)
  exact Or.inl (successful_suffix hyB).2.1

/-- The successful `A`-child of `u` is exactly one residue class.  Since
`Successful` includes `Native`, the right side also forces the native
condition through its factor `10`. -/
theorem successful_cylinder_eq_residue_class
    {u : List Letter} {r : ℕ}
    (hr : Successful (u ++ [Letter.A]) r) :
    {y : ℕ | Successful (u ++ [Letter.A]) y} =
      {y : ℕ |
        Nat.ModEq (10 * 2 ^ (wordClock u + 11)) y r} := by
  apply Set.ext
  intro y
  change
    Successful (u ++ [Letter.A]) y ↔
      Nat.ModEq (10 * 2 ^ (wordClock u + 11)) y r
  have hclock :
      wordClock (u ++ [Letter.A]) = wordClock u + 11 := by
    rw [wordClock_append]
    rfl
  simpa only [hclock] using
    (successful_cylinder_iff_modEq hr y)





theorem finiteCylinderModulus_pos (w : List Letter) :
    0 < finiteCylinderModulus w := by
  unfold finiteCylinderModulus
  positivity

theorem finiteCylinderModulus_cons (a : Letter) (w : List Letter) :
    finiteCylinderModulus (a :: w) =
      2 ^ bitClock a * finiteCylinderModulus w := by
  simp only [finiteCylinderModulus, wordClock, pow_add]
  ring

/-- Recover the native condition and the literal valuation guard from
    a congruence of the affine numerator to a native endpoint. -/
theorem native_guard_of_affine_modEq (a : Letter) {x : ℕ}
    (h : Nat.ModEq (2 ^ bitClock a * 10)
      (3 ^ ternaryClock a * x + offset a)
      (2 ^ bitClock a * 9)) :
    Native x ∧ Guard a x := by
  have h10 : Nat.ModEq 10
      (3 ^ ternaryClock a * x + offset a)
      (2 ^ bitClock a * 9) :=
    h.of_dvd (dvd_mul_left 10 (2 ^ bitClock a))
  have h9 : Nat.ModEq 10 (2 ^ bitClock a * 9)
      (3 ^ ternaryClock a * 9 + offset a) := by
    cases a <;> decide
  have hlin : Nat.ModEq 10
      (3 ^ ternaryClock a * x) (3 ^ ternaryClock a * 9) :=
    Nat.ModEq.add_right_cancel' (offset a) (h10.trans h9)
  have hc : Nat.Coprime 10 (3 ^ ternaryClock a) :=
    (by norm_num : Nat.Coprime 10 3).pow_right (ternaryClock a)
  have hn : Nat.ModEq 10 x 9 :=
    Nat.ModEq.cancel_left_of_coprime hc hlin
  have hnative : Native x := by
    change x % 10 = 9 at hn
    exact hn
  refine ⟨hnative, ?_⟩
  have h2 : Nat.ModEq (2 ^ bitClock a * 2)
      (3 ^ ternaryClock a * x + offset a)
      (2 ^ bitClock a * 9) :=
    h.of_dvd (mul_dvd_mul_left (2 ^ bitClock a)
      (by decide : (2 : ℕ) ∣ 10))
  cases a with
  | A =>
      change Nat.ModEq 4096 (2187 * x + 189) (2048 * 9) at h2
      have hq : Nat.ModEq 4096
          (27 * (81 * x + 7)) (27 * 2048) := by
        rw [show 27 * (81 * x + 7) = 2187 * x + 189 by ring]
        exact h2.trans (by decide)
      have hv : Nat.ModEq 4096 (81 * x + 7) 2048 :=
        Nat.ModEq.cancel_left_of_coprime
          (by decide : Nat.Coprime 4096 27) hq
      change (81 * x + 7) % 4096 = 2048 at hv
      refine ⟨2 * ((81 * x + 7) / 4096) + 1, ?_, ?_⟩
      · change 81 * x + 7 =
          2048 * (2 * ((81 * x + 7) / 4096) + 1)
        have hd := Nat.mod_add_div (81 * x + 7) 4096
        omega
      · omega
  | B =>
      change Nat.ModEq 131072 (59049 * x + 5103) (65536 * 9) at h2
      have hq : Nat.ModEq 131072
          (729 * (81 * x + 7)) (729 * 65536) := by
        rw [show 729 * (81 * x + 7) = 59049 * x + 5103 by ring]
        exact h2.trans (by decide)
      have hv : Nat.ModEq 131072 (81 * x + 7) 65536 :=
        Nat.ModEq.cancel_left_of_coprime
          (by decide : Nat.Coprime 131072 729) hq
      change (81 * x + 7) % 131072 = 65536 at hv
      refine ⟨2 * ((81 * x + 7) / 131072) + 1, ?_, ?_⟩
      · change 81 * x + 7 =
          65536 * (2 * ((81 * x + 7) / 131072) + 1)
        have hd := Nat.mod_add_div (81 * x + 7) 131072
        omega
      · omega

/-- A native terminal residue pulls back through the exact guarded
    affine row. The resulting step is in the terminal cylinder. -/
theorem row_of_cylinder_affine_modEq
    (a : Letter) (w : List Letter) {x y : ℕ}
    (hy : Native y)
    (h : Nat.ModEq (2 ^ bitClock a * finiteCylinderModulus w)
      (3 ^ ternaryClock a * x + offset a)
      (2 ^ bitClock a * y)) :
    Native x ∧ Guard a x ∧
      Nat.ModEq (finiteCylinderModulus w) (step a x) y := by
  have hd : (10 : ℕ) ∣ finiteCylinderModulus w :=
    ⟨2 ^ wordClock w, rfl⟩
  have hsmall : Nat.ModEq (2 ^ bitClock a * 10)
      (3 ^ ternaryClock a * x + offset a)
      (2 ^ bitClock a * y) :=
    h.of_dvd (mul_dvd_mul_left (2 ^ bitClock a) hd)
  have hyn : Nat.ModEq 10 y 9 := hy
  have hsmall9 := hsmall.trans
    (Nat.ModEq.mul_left' (2 ^ bitClock a) hyn)
  obtain ⟨hn, hg⟩ := native_guard_of_affine_modEq a hsmall9
  have hh := h
  rw [← step_equation a x hg] at hh
  have hpow : (2 : ℕ) ^ bitClock a ≠ 0 :=
    pow_ne_zero _ (by decide)
  exact ⟨hn, hg, Nat.ModEq.mul_left_cancel' hpow hh⟩

/-- The converse to successful_cylinder_modEq: translating a successful
    input within its residue class preserves every guard. -/
theorem successful_of_finiteCylinder_modEq
    {w : List Letter} {x y : ℕ}
    (hx : Successful w x)
    (hm : Nat.ModEq (finiteCylinderModulus w) y x) :
    Successful w y := by
  induction w generalizing x y with
  | nil =>
      change Nat.ModEq 10 y x at hm
      have hn : Nat.ModEq 10 x 9 := hx.1
      exact ⟨hm.trans hn, trivial⟩
  | cons a w ih =>
      rw [finiteCylinderModulus_cons] at hm
      have hlin := Nat.ModEq.add_right (offset a)
        (Nat.ModEq.mul_left (3 ^ ternaryClock a) hm)
      rw [← step_equation a x hx.2.1] at hlin
      obtain ⟨hn, hg, ht⟩ :=
        row_of_cylinder_affine_modEq a w
          (native_step hx.1 hx.2.1) hlin
      have htail := ih (successful_tail hx) ht
      exact ⟨hn, hg, htail.2⟩

theorem successful_finiteCylinder_iff_modEq
    {w : List Letter} {r : ℕ} (hr : Successful w r) (x : ℕ) :
    Successful w x ↔ Nat.ModEq (finiteCylinderModulus w) x r := by
  constructor
  · intro hx
    exact successful_cylinder_modEq hx hr
  · exact successful_of_finiteCylinder_modEq hr

/-- An affine map with coprime multiplier permutes the normalized
    residues. The proof uses finite injectivity, not a choice of an
    inverse or a large finite search. -/
theorem affine_modEq_exists_lt {M c : ℕ}
    (hM : 0 < M) (hc : Nat.Coprime M c) (d target : ℕ) :
    ∃ x : ℕ, x < M ∧ Nat.ModEq M (c * x + d) target := by
  let f : Fin M → Fin M := fun x =>
    ⟨(c * x.val + d) % M, Nat.mod_lt _ hM⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hm : Nat.ModEq M (c * x.val + d) (c * y.val + d) :=
      congrArg (fun z : Fin M => z.val) hxy
    have h := Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel' d hm)
    exact Fin.ext (h.eq_of_lt_of_lt x.isLt y.isLt)
  have hs := Finite.surjective_of_injective hf
  obtain ⟨x, hx⟩ := hs ⟨target % M, Nat.mod_lt _ hM⟩
  refine ⟨x.val, x.isLt, ?_⟩
  exact congrArg (fun z : Fin M => z.val) hx

/-- Every finite strict word has a normalized successful native input.
    This is unconditional: no natural infinite orbit is assumed. -/
theorem finiteCylinder_exists (w : List Letter) :
    ∃ r : ℕ, r < finiteCylinderModulus w ∧ Successful w r := by
  induction w with
  | nil =>
      refine ⟨9, ?_, ?_⟩
      · change 9 < 10
        omega
      · exact ⟨rfl, trivial⟩
  | cons a w ih =>
      obtain ⟨r, _, hr⟩ := ih
      let M : ℕ := 2 ^ bitClock a * finiteCylinderModulus w
      have hM : 0 < M := by
        dsimp [M]
        exact Nat.mul_pos (by positivity) (finiteCylinderModulus_pos w)
      have h23 : Nat.Coprime 2 3 := by norm_num
      have h103 : Nat.Coprime 10 3 := by norm_num
      have hc : Nat.Coprime M (3 ^ ternaryClock a) := by
        change Nat.Coprime
          (2 ^ bitClock a * (10 * 2 ^ wordClock w))
          (3 ^ ternaryClock a)
        exact ((h23.pow_left (bitClock a)).mul_left
          (h103.mul_left (h23.pow_left (wordClock w)))).pow_right
            (ternaryClock a)
      obtain ⟨x, hxlt, hx⟩ :=
        affine_modEq_exists_lt hM hc (offset a) (2 ^ bitClock a * r)
      obtain ⟨hn, hg, hstep⟩ :=
        row_of_cylinder_affine_modEq a w hr.1 hx
      have htail := successful_of_finiteCylinder_modEq hr hstep
      refine ⟨x, ?_, ⟨hn, hg, htail.2⟩⟩
      rw [finiteCylinderModulus_cons]
      exact hxlt

/-- The least nonnegative representative of the finite cylinder. -/
noncomputable def finiteCylinderResidue (w : List Letter) : ℕ :=
  Classical.choose (finiteCylinder_exists w)

theorem finiteCylinderResidue_spec (w : List Letter) :
    finiteCylinderResidue w < finiteCylinderModulus w ∧
      Successful w (finiteCylinderResidue w) :=
  Classical.choose_spec (finiteCylinder_exists w)

theorem finiteCylinder_residue_existsUnique (w : List Letter) :
    ∃! r : ℕ, r < finiteCylinderModulus w ∧
      (∀ x : ℕ, Successful w x ↔
        Nat.ModEq (finiteCylinderModulus w) x r) := by
  have hs := finiteCylinderResidue_spec w
  refine ⟨finiteCylinderResidue w,
    ⟨hs.1, successful_finiteCylinder_iff_modEq hs.2⟩, ?_⟩
  intro r hr
  have hrr : Successful w r :=
    (hr.2 r).mpr (Nat.ModEq.refl r)
  have hm : Nat.ModEq (finiteCylinderModulus w)
      r (finiteCylinderResidue w) :=
    successful_cylinder_modEq hrr hs.2
  exact hm.eq_of_lt_of_lt hr.1 hs.1



noncomputable def itineraryResidue (e : ℕ → Letter) (n : ℕ) : ℕ :=
  finiteCylinderResidue (itineraryPrefix e n)

theorem prefix_modulus_zero (e : ℕ → Letter) :
    itineraryCylinderModulus e 0 = 10 := by
  rfl

theorem prefix_modulus_succ (e : ℕ → Letter) (n : ℕ) :
    itineraryCylinderModulus e (n + 1) =
      10 * 2 ^ (wordClock (itineraryPrefix e n) + bitClock (e n)) := by
  simp only [itineraryCylinderModulus, finiteCylinderModulus,
    itineraryPrefix, wordClock_append, wordClock, Nat.add_zero]

theorem prefix_modulus_succ_A (e : ℕ → Letter) (n : ℕ)
    (ha : e n = Letter.A) :
    itineraryCylinderModulus e (n + 1) =
      10 * 2 ^ (wordClock (itineraryPrefix e n) + 11) := by
  simp only [prefix_modulus_succ, ha, bitClock]

theorem prefix_modulus_succ_B (e : ℕ → Letter) (n : ℕ)
    (hb : e n = Letter.B) :
    itineraryCylinderModulus e (n + 1) =
      10 * 2 ^ (wordClock (itineraryPrefix e n) + 16) := by
  simp only [prefix_modulus_succ, hb, bitClock]

theorem prefix_residue_lt (e : ℕ → Letter) (n : ℕ) :
    itineraryResidue e n < itineraryCylinderModulus e n :=
  (finiteCylinderResidue_spec (itineraryPrefix e n)).1

theorem prefix_residue_mem (e : ℕ → Letter) (n : ℕ) :
    itineraryResidue e n ∈ itineraryCylinder e n :=
  (finiteCylinderResidue_spec (itineraryPrefix e n)).2

theorem prefix_cylinder_mem_iff (e : ℕ → Letter) (n x : ℕ) :
    x ∈ itineraryCylinder e n ↔
      Nat.ModEq (itineraryCylinderModulus e n) x (itineraryResidue e n) :=
  successful_finiteCylinder_iff_modEq
    (finiteCylinderResidue_spec (itineraryPrefix e n)).2 x

theorem prefix_cylinders_exact (e : ℕ → Letter) (n : ℕ) :
    itineraryCylinder e n =
      {x | Nat.ModEq (itineraryCylinderModulus e n)
        x (itineraryResidue e n)} := by
  ext x
  exact prefix_cylinder_mem_iff e n x

theorem prefix_cylinders_nonempty (e : ℕ → Letter) (n : ℕ) :
    (itineraryCylinder e n).Nonempty :=
  ⟨itineraryResidue e n, prefix_residue_mem e n⟩

/-- Headline: all later prefix cylinders are contained in all earlier
    ones, their moduli divide, and their representatives are compatible. -/
theorem prefix_cylinders_nested (e : ℕ → Letter)
    {m n : ℕ} (hmn : m ≤ n) :
    itineraryCylinderModulus e m ∣ itineraryCylinderModulus e n ∧
      itineraryCylinder e n ⊆ itineraryCylinder e m ∧
      Nat.ModEq (itineraryCylinderModulus e m)
        (itineraryResidue e n) (itineraryResidue e m) := by
  have hp : itineraryPrefix e n =
      itineraryPrefix e m ++ itinerarySegment e m (n - m) := by
    calc
      itineraryPrefix e n =
          itineraryPrefix e (m + (n - m)) :=
        congrArg (itineraryPrefix e) (by omega)
      _ = itineraryPrefix e m ++ itinerarySegment e m (n - m) :=
        itineraryPrefix_add e m (n - m)
  have hclock : wordClock (itineraryPrefix e m) ≤
      wordClock (itineraryPrefix e n) := by
    rw [hp, wordClock_append]
    omega
  have hdiv : itineraryCylinderModulus e m ∣
      itineraryCylinderModulus e n :=
    mul_dvd_mul_left 10 (pow_dvd_pow 2 hclock)
  have hsub : itineraryCylinder e n ⊆ itineraryCylinder e m := by
    intro x hx
    change Successful (itineraryPrefix e n) x at hx
    change Successful (itineraryPrefix e m) x
    rw [hp] at hx
    exact successful_prefix hx
  exact ⟨hdiv, hsub, (prefix_cylinder_mem_iff e m _).mp
    (hsub (prefix_residue_mem e n))⟩

/-- Compatibility as an equality of normalized remainders, not just
    a congruence. -/
theorem prefix_residue_reduce (e : ℕ → Letter)
    {m n : ℕ} (hmn : m ≤ n) :
    itineraryResidue e n % itineraryCylinderModulus e m =
      itineraryResidue e m := by
  have h := (prefix_cylinders_nested e hmn).2.2
  change itineraryResidue e n % itineraryCylinderModulus e m =
    itineraryResidue e m % itineraryCylinderModulus e m at h
  rw [Nat.mod_eq_of_lt (prefix_residue_lt e m)] at h
  exact h

/-- The compatible sequence exists uniquely for every infinite letter
    word, whether or not the word has a natural-number realization. -/
theorem prefix_residues_existsUnique (e : ℕ → Letter) :
    ∃! r : ℕ → ℕ,
      (∀ n, r n < itineraryCylinderModulus e n ∧
        r n ∈ itineraryCylinder e n) ∧
      (∀ m n, m ≤ n →
        r n % itineraryCylinderModulus e m = r m) := by
  refine ⟨itineraryResidue e, ?_, ?_⟩
  · exact ⟨fun n => ⟨prefix_residue_lt e n, prefix_residue_mem e n⟩,
      fun _ _ hmn => prefix_residue_reduce e hmn⟩
  · intro r hr
    funext n
    have hm := (prefix_cylinder_mem_iff e n (r n)).mp (hr.1 n).2
    exact hm.eq_of_lt_of_lt (hr.1 n).1 (prefix_residue_lt e n)

/-- A natural number realizes an infinite word precisely when it
    belongs to every residue class of the compatible sequence. -/
theorem infinite_itinerary_iff_residues {x : ℕ} {e : ℕ → Letter} :
    InfiniteItinerary x e ↔
      ∀ n, Nat.ModEq (itineraryCylinderModulus e n)
        x (itineraryResidue e n) := by
  constructor
  · intro hx n
    exact (prefix_cylinder_mem_iff e n x).mp (hx n)
  · intro hx n
    exact (prefix_cylinder_mem_iff e n x).mpr (hx n)

/-- The prefix clocks dominate their lengths, hence the moduli are
    cofinal in the natural numbers. -/
theorem prefix_modulus_gt_index (e : ℕ → Letter) (n : ℕ) :
    n < itineraryCylinderModulus e n := by
  have hc : n ≤ wordClock (itineraryPrefix e n) := by
    simpa only [itineraryPrefix_length] using
      length_le_wordClock (itineraryPrefix e n)
  have hpow : n < (2 : ℕ) ^ wordClock (itineraryPrefix e n) :=
    lt_of_lt_of_le n.lt_two_pow_self
      (Nat.pow_le_pow_of_le (by norm_num : 1 < (2 : ℕ)) hc)
  change n < 10 * 2 ^ wordClock (itineraryPrefix e n)
  omega

/-- Headline: at most one natural number realizes an infinite strict
    word. No periodicity or escape hypotheses are required. -/
theorem infinite_itinerary_unique
    {x y : ℕ} {e : ℕ → Letter}
    (hx : InfiniteItinerary x e) (hy : InfiniteItinerary y e) :
    x = y := by
  let n := max x y
  have hxm : x < itineraryCylinderModulus e n :=
    lt_of_le_of_lt (Nat.le_max_left x y) (prefix_modulus_gt_index e n)
  have hym : y < itineraryCylinderModulus e n :=
    lt_of_le_of_lt (Nat.le_max_right x y) (prefix_modulus_gt_index e n)
  have hxr := (infinite_itinerary_iff_residues.mp hx) n
  have hyr := (infinite_itinerary_iff_residues.mp hy) n
  exact (hxr.trans hyr.symm).eq_of_lt_of_lt hxm hym






theorem collatzL_dvd {x : ℕ} (hx : Native x) :
    (5 : ℕ) ∣ 108 * x + 23 := by
  refine ⟨216 * (x / 10) + 199, ?_⟩
  unfold Native at hx
  have hd := Nat.mod_add_div x 10
  omega

theorem collatzL_exact {x : ℕ} (hx : Native x) :
    5 * collatzL x = 108 * x + 23 := by
  obtain ⟨q, hq⟩ := collatzL_dvd hx
  unfold collatzL
  omega

theorem collatzL_ge (x : ℕ) : x ≤ collatzL x := by
  unfold collatzL
  omega

theorem collatzL_injective : Function.Injective collatzL := by
  intro x y h
  unfold collatzL at h
  omega

/-- Exact conjugated row equation, before identifying the ordinary
    parity packet. -/
theorem collatzL_row_A {x : ℕ} (hx : Native x)
    (hg : Guard Letter.A x) :
    2048 * collatzL (step Letter.A x) =
      2187 * collatzL x + 3443 := by
  have hi := collatzL_exact hx
  have ho := collatzL_exact (native_step hx hg)
  have hr : 2048 * step Letter.A x = 2187 * x + 189 := by
    simpa only [bitClock, ternaryClock, offset, Nat.reducePow] using
      step_equation Letter.A x hg
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 5 by norm_num)
  linarith

theorem collatzL_row_B {x : ℕ} (hx : Native x)
    (hg : Guard Letter.B x) :
    65536 * collatzL (step Letter.B x) =
      59049 * collatzL x + 140065 := by
  have hi := collatzL_exact hx
  have ho := collatzL_exact (native_step hx hg)
  have hr : 65536 * step Letter.B x = 59049 * x + 5103 := by
    simpa only [bitClock, ternaryClock, offset, Nat.reducePow] using
      step_equation Letter.B x hg
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 5 by norm_num)
  linarith

/-- Recover an explicit affine input parameter from one integral
    affine endpoint equation. -/
theorem collatz_affine_input_residue
    {m c d r y z : ℕ}
    (hc : Nat.Coprime m c) (hrlt : r < m)
    (hr : Nat.ModEq m (c * r + d) 0)
    (he : m * z = c * y + d) :
    ∃ t : ℕ, y = m * t + r := by
  have hy : Nat.ModEq m (c * y + d) 0 :=
    Nat.modEq_zero_iff_dvd.mpr ⟨z, he.symm⟩
  have hlin : Nat.ModEq m (c * y) (c * r) :=
    Nat.ModEq.add_right_cancel' d (hy.trans hr.symm)
  have hm := Nat.ModEq.cancel_left_of_coprime hc hlin
  change y % m = r % m at hm
  rw [Nat.mod_eq_of_lt hrlt] at hm
  refine ⟨y / m, ?_⟩
  calc
    y = y % m + m * (y / m) := (Nat.mod_add_div y m).symm
    _ = m * (y / m) + r := by rw [hm, Nat.add_comm]





theorem collatzTrace_even {w : List ℕ} {y v z : ℕ}
    (hpar : y % 2 = 0) (hrow : 2 * v = y)
    (h : collatzTrace w v z) :
    collatzTrace (0 :: w) y z := by
  have ht : collatzT y = v := by
    unfold collatzT
    rw [if_pos hpar]
    omega
  change y % 2 = 0 ∧ collatzTrace w (collatzT y) z
  rw [ht]
  exact ⟨hpar, h⟩

theorem collatzTrace_odd {w : List ℕ} {y v z : ℕ}
    (hpar : y % 2 = 1) (hrow : 2 * v = 3 * y + 1)
    (h : collatzTrace w v z) :
    collatzTrace (1 :: w) y z := by
  have ht : collatzT y = v := by
    unfold collatzT
    rw [if_neg (by omega : y % 2 ≠ 0)]
    omega
  change y % 2 = 1 ∧ collatzTrace w (collatzT y) z
  rw [ht]
  exact ⟨hpar, h⟩

theorem collatzTrace_spec {w : List ℕ} {y z : ℕ}
    (h : collatzTrace w y z) :
    (collatzT^[w.length]) y = z ∧
      collatzParityWord w.length y = w := by
  induction w generalizing y z with
  | nil => exact ⟨h, rfl⟩
  | cons b w ih =>
      change y % 2 = b ∧ collatzTrace w (collatzT y) z at h
      obtain ⟨hiter, hword⟩ := ih h.2
      constructor
      · simpa only [List.length_cons, Function.iterate_succ_apply]
          using hiter
      · change y % 2 :: collatzParityWord w.length (collatzT y) =
          b :: w
        rw [h.1, hword]

/-- Literal parity verification, one affine row at a time. -/
theorem collatzPacketA_affine_trace (t : ℕ) :
    collatzTrace collatzPacketA (2048 * t + 1095)
      (2187 * t + 1171) := by
  unfold collatzPacketA
  refine collatzTrace_odd (v := 3072 * t + 1643)
    (by omega) (by omega) ?_
  refine collatzTrace_odd (v := 4608 * t + 2465)
    (by omega) (by omega) ?_
  refine collatzTrace_odd (v := 6912 * t + 3698)
    (by omega) (by omega) ?_
  refine collatzTrace_even (v := 3456 * t + 1849)
    (by omega) (by omega) ?_
  refine collatzTrace_odd (v := 5184 * t + 2774)
    (by omega) (by omega) ?_
  refine collatzTrace_even (v := 2592 * t + 1387)
    (by omega) (by omega) ?_
  refine collatzTrace_odd (v := 3888 * t + 2081)
    (by omega) (by omega) ?_
  refine collatzTrace_odd (v := 5832 * t + 3122)
    (by omega) (by omega) ?_
  refine collatzTrace_even (v := 2916 * t + 1561)
    (by omega) (by omega) ?_
  refine collatzTrace_odd (v := 4374 * t + 2342)
    (by omega) (by omega) ?_
  refine collatzTrace_even (v := 2187 * t + 1171)
    (by omega) (by omega) ?_
  rfl

/-- Literal parity verification, one affine row at a time. -/
theorem collatzPacketB_affine_trace (t : ℕ) :
    collatzTrace collatzPacketB (65536 * t + 17479)
      (59049 * t + 15751) := by
  unfold collatzPacketB
  refine collatzTrace_odd (v := 98304 * t + 26219)
    (by omega) (by omega) ?_
  refine collatzTrace_odd (v := 147456 * t + 39329)
    (by omega) (by omega) ?_
  refine collatzTrace_odd (v := 221184 * t + 58994)
    (by omega) (by omega) ?_
  refine collatzTrace_even (v := 110592 * t + 29497)
    (by omega) (by omega) ?_
  refine collatzTrace_odd (v := 165888 * t + 44246)
    (by omega) (by omega) ?_
  refine collatzTrace_even (v := 82944 * t + 22123)
    (by omega) (by omega) ?_
  refine collatzTrace_odd (v := 124416 * t + 33185)
    (by omega) (by omega) ?_
  refine collatzTrace_odd (v := 186624 * t + 49778)
    (by omega) (by omega) ?_
  refine collatzTrace_even (v := 93312 * t + 24889)
    (by omega) (by omega) ?_
  refine collatzTrace_odd (v := 139968 * t + 37334)
    (by omega) (by omega) ?_
  refine collatzTrace_even (v := 69984 * t + 18667)
    (by omega) (by omega) ?_
  refine collatzTrace_odd (v := 104976 * t + 28001)
    (by omega) (by omega) ?_
  refine collatzTrace_odd (v := 157464 * t + 42002)
    (by omega) (by omega) ?_
  refine collatzTrace_even (v := 78732 * t + 21001)
    (by omega) (by omega) ?_
  refine collatzTrace_odd (v := 118098 * t + 31502)
    (by omega) (by omega) ?_
  refine collatzTrace_even (v := 59049 * t + 15751)
    (by omega) (by omega) ?_
  rfl

/-- The A guard forces the ordinary input into the literal packet
    residue, and fixes its output in the same affine parameter. -/
theorem collatz_packet_A_trace {x : ℕ} (hx : Native x)
    (hg : Guard Letter.A x) :
    collatzTrace collatzPacketA (collatzL x)
      (collatzL (step Letter.A x)) := by
  have he := collatzL_row_A hx hg
  obtain ⟨t, ht⟩ := collatz_affine_input_residue
    (m := 2048) (c := 2187) (d := 3443) (r := 1095)
    (by norm_num) (by norm_num) (by norm_num [Nat.ModEq]) he
  have hz : collatzL (step Letter.A x) = 2187 * t + 1171 := by
    have hm : 2048 * collatzL (step Letter.A x) = 2048 * (2187 * t + 1171) := by
      rw [he, ht]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hm
  rw [ht, hz]
  exact collatzPacketA_affine_trace t

theorem collatz_packet_B_trace {x : ℕ} (hx : Native x)
    (hg : Guard Letter.B x) :
    collatzTrace collatzPacketB (collatzL x)
      (collatzL (step Letter.B x)) := by
  have he := collatzL_row_B hx hg
  obtain ⟨t, ht⟩ := collatz_affine_input_residue
    (m := 65536) (c := 59049) (d := 140065) (r := 17479)
    (by norm_num) (by norm_num) (by norm_num [Nat.ModEq]) he
  have hz : collatzL (step Letter.B x) = 59049 * t + 15751 := by
    have hm : 65536 * collatzL (step Letter.B x) = 65536 * (59049 * t + 15751) := by
      rw [he, ht]
      ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hm
  rw [ht, hz]
  exact collatzPacketB_affine_trace t

/-- Headline A: exactly eleven genuine ordinary shortcut steps. -/
theorem collatz_packet_A {x : ℕ} (hx : Native x)
    (hg : Guard Letter.A x) :
    (collatzT^[11]) (collatzL x) = collatzL (step Letter.A x) :=
  (collatzTrace_spec (collatz_packet_A_trace hx hg)).1

/-- Headline B: exactly sixteen genuine ordinary shortcut steps. -/
theorem collatz_packet_B {x : ℕ} (hx : Native x)
    (hg : Guard Letter.B x) :
    (collatzT^[16]) (collatzL x) = collatzL (step Letter.B x) :=
  (collatzTrace_spec (collatz_packet_B_trace hx hg)).1

theorem collatz_packet_A_parity {x : ℕ} (hx : Native x)
    (hg : Guard Letter.A x) :
    collatzParityWord 11 (collatzL x) =
      [1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0] :=
  (collatzTrace_spec (collatz_packet_A_trace hx hg)).2

theorem collatz_packet_B_parity {x : ℕ} (hx : Native x)
    (hg : Guard Letter.B x) :
    collatzParityWord 16 (collatzL x) =
      [1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0] :=
  (collatzTrace_spec (collatz_packet_B_trace hx hg)).2

theorem collatz_packet {a : Letter} {x : ℕ}
    (hx : Native x) (hg : Guard a x) :
    (collatzT^[bitClock a]) (collatzL x) = collatzL (step a x) := by
  cases a with
  | A => exact collatz_packet_A hx hg
  | B => exact collatz_packet_B hx hg

/-- Headline for a successful finite walk, with its true binary clock.
    No closing condition on the walk is needed. -/
theorem strict_walk_embeds_collatz {w : List Letter} {x : ℕ}
    (h : Successful w x) :
    (collatzT^[wordClock w]) (collatzL x) = collatzL (walk w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
      change (collatzT^[bitClock a + wordClock w]) (collatzL x) =
        collatzL (walk w (step a x))
      rw [Nat.add_comm (bitClock a) (wordClock w),
        Function.iterate_add_apply, collatz_packet h.1 h.2.1]
      exact ih (successful_tail h)


theorem collatzPacketTime_succ (e : ℕ → Letter) (n : ℕ) :
    collatzPacketTime e (n + 1) =
      collatzPacketTime e n + bitClock (e n) := by
  simp only [collatzPacketTime, itineraryPrefix, wordClock_append,
    wordClock, Nat.add_zero]

theorem collatzPacketTime_ge (e : ℕ → Letter) (n : ℕ) :
    n ≤ collatzPacketTime e n := by
  simpa only [collatzPacketTime, itineraryPrefix_length] using
    length_le_wordClock (itineraryPrefix e n)

theorem collatz_bitClock_pos (a : Letter) : 0 < bitClock a := by
  cases a <;> decide

theorem collatz_bitClock_le (a : Letter) : bitClock a ≤ 16 := by
  cases a <;> decide

theorem strict_itinerary_embeds_collatz
    {x : ℕ} {e : ℕ → Letter} (h : InfiniteItinerary x e) (n : ℕ) :
    (collatzT^[collatzPacketTime e n]) (collatzL x) =
      collatzL (itineraryState e x n) :=
  strict_walk_embeds_collatz (h n)

/-- All ordinary times lie in a packet, including its initial cut.
    The terminal cut is assigned to the following packet. -/
theorem collatzPacketTime_cover (e : ℕ → Letter) (k : ℕ) :
    ∃ n r : ℕ, r < bitClock (e n) ∧
      k = collatzPacketTime e n + r := by
  induction k with
  | zero =>
      exact ⟨0, 0, collatz_bitClock_pos (e 0), rfl⟩
  | succ k ih =>
      obtain ⟨n, r, hr, hk⟩ := ih
      by_cases h : r + 1 < bitClock (e n)
      · exact ⟨n, r + 1, h, by omega⟩
      · have he : r + 1 = bitClock (e n) := by omega
        refine ⟨n + 1, 0, collatz_bitClock_pos (e (n + 1)), ?_⟩
        rw [collatzPacketTime_succ, Nat.add_zero]
        omega

theorem collatz_at_packet_offset {x : ℕ} {e : ℕ → Letter}
    (h : InfiniteItinerary x e) (n r : ℕ) :
    (collatzT^[collatzPacketTime e n + r]) (collatzL x) =
      (collatzT^[r]) (collatzL (itineraryState e x n)) := by
  rw [Nat.add_comm (collatzPacketTime e n) r,
    Function.iterate_add_apply, strict_itinerary_embeds_collatz h n]

theorem collatzT_growth_bound (y : ℕ) :
    collatzT y + 1 ≤ 2 * (y + 1) := by
  unfold collatzT
  split <;> omega

theorem collatzT_iterate_growth_bound (y r : ℕ) :
    (collatzT^[r]) y + 1 ≤ (2 : ℕ) ^ r * (y + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      calc
        collatzT ((collatzT^[r]) y) + 1 ≤
            2 * ((collatzT^[r]) y + 1) := collatzT_growth_bound _
        _ ≤ 2 * (2 ^ r * (y + 1)) :=
          Nat.mul_le_mul_left 2 ih
        _ = 2 ^ r * 2 * (y + 1) := by ring

/-- A bounded strict orbit bounds all ordinary steps, not just
    the packet cuts. Conversely the cuts embed injectively. -/
theorem strict_orbit_bounded_iff_collatz_bounded
    {x : ℕ} {e : ℕ → Letter} (h : InfiniteItinerary x e) :
    (∃ N : ℕ, ∀ n, itineraryState e x n ≤ N) ↔
      (∃ N : ℕ, ∀ k, (collatzT^[k]) (collatzL x) ≤ N) := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨65536 * (108 * N + 24), ?_⟩
    intro k
    obtain ⟨n, r, hr, hk⟩ := collatzPacketTime_cover e k
    have hrle : r ≤ 16 :=
      le_trans (Nat.le_of_lt hr) (collatz_bitClock_le (e n))
    have hp : (2 : ℕ) ^ r ≤ 65536 := by
      calc
        (2 : ℕ) ^ r ≤ 2 ^ 16 :=
          Nat.pow_le_pow_of_le (by norm_num : 1 < (2 : ℕ)) hrle
        _ = 65536 := by norm_num
    have hL : collatzL (itineraryState e x n) + 1 ≤ 108 * N + 24 := by
      have hn := hN n
      unfold collatzL
      omega
    rw [hk, collatz_at_packet_offset h n r]
    have ht := collatzT_iterate_growth_bound
      (collatzL (itineraryState e x n)) r
    have hm := Nat.mul_le_mul hp hL
    omega
  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n
    calc
      itineraryState e x n ≤ collatzL (itineraryState e x n) :=
        collatzL_ge _
      _ = (collatzT^[collatzPacketTime e n]) (collatzL x) :=
        (strict_itinerary_embeds_collatz h n).symm
      _ ≤ N := hN _

/-- Unboundedness in both directions, for an infinite strict survivor. -/
theorem strict_orbit_unbounded_iff_collatz_unbounded
    {x : ℕ} {e : ℕ → Letter} (h : InfiniteItinerary x e) :
    (∀ N : ℕ, ∃ n, N < itineraryState e x n) ↔
      (∀ N : ℕ, ∃ k, N < (collatzT^[k]) (collatzL x)) := by
  classical
  constructor
  · intro hs N
    by_contra hn
    have hb : ∀ k, (collatzT^[k]) (collatzL x) ≤ N :=
      fun k => le_of_not_gt (fun hk => hn ⟨k, hk⟩)
    obtain ⟨M, hM⟩ :=
      (strict_orbit_bounded_iff_collatz_bounded h).mpr ⟨N, hb⟩
    obtain ⟨n, hlt⟩ := hs M
    exact (not_lt_of_ge (hM n)) hlt
  · intro hc N
    by_contra hs
    have hb : ∀ j, itineraryState e x j ≤ N :=
      fun j => le_of_not_gt (fun hj => hs ⟨j, hj⟩)
    obtain ⟨M, hM⟩ :=
      (strict_orbit_bounded_iff_collatz_bounded h).mp ⟨N, hb⟩
    obtain ⟨k, hlt⟩ := hc M
    exact (not_lt_of_ge (hM k)) hlt

/-- Elementary finite initial-orbit bound. -/
theorem collatz_finite_prefix_bound (y m : ℕ) :
    ∃ N : ℕ, ∀ k, k < m → (collatzT^[k]) y ≤ N := by
  induction m with
  | zero =>
      exact ⟨0, fun _ hk => by omega⟩
  | succ m ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨max N ((collatzT^[m]) y), ?_⟩
      intro k hk
      by_cases hkm : k < m
      · exact le_trans (hN k hkm) (Nat.le_max_left _ _)
      · have he : k = m := by omega
        subst k
        exact Nat.le_max_right _ _

theorem collatz_return_bounded {y p : ℕ} (hp : 0 < p)
    (hreturn : (collatzT^[p]) y = y) :
    ∃ N : ℕ, ∀ k, (collatzT^[k]) y ≤ N := by
  obtain ⟨N, hN⟩ := collatz_finite_prefix_bound y p
  have hper : Function.IsPeriodicPt collatzT p y := hreturn
  refine ⟨N, ?_⟩
  intro k
  rw [← hper.iterate_mod_apply k]
  exact hN _ (Nat.mod_lt _ hp)

/-- Even an eventual ordinary repeat implies boundedness. -/
theorem collatz_repeat_bounded {y i j : ℕ} (hij : i < j)
    (he : (collatzT^[i]) y = (collatzT^[j]) y) :
    ∃ N : ℕ, ∀ k, (collatzT^[k]) y ≤ N := by
  let z := (collatzT^[i]) y
  have hret : (collatzT^[j - i]) z = z := by
    dsimp [z]
    calc
      (collatzT^[j - i]) ((collatzT^[i]) y) =
          (collatzT^[j - i + i]) y :=
        (Function.iterate_add_apply collatzT (j - i) i y).symm
      _ = (collatzT^[j]) y := by rw [show j - i + i = j by omega]
      _ = (collatzT^[i]) y := he.symm
  obtain ⟨M, hM⟩ := collatz_return_bounded (by omega : 0 < j - i) hret
  obtain ⟨N, hN⟩ := collatz_finite_prefix_bound y i
  refine ⟨max N M, ?_⟩
  intro k
  by_cases hk : k < i
  · exact le_trans (hN k hk) (Nat.le_max_left _ _)
  · have ht : (collatzT^[k]) y = (collatzT^[k - i]) z := by
      dsimp [z]
      calc
        (collatzT^[k]) y = (collatzT^[k - i + i]) y := by
          rw [show k - i + i = k by omega]
        _ = (collatzT^[k - i]) ((collatzT^[i]) y) :=
          Function.iterate_add_apply collatzT (k - i) i y
    rw [ht]
    exact le_trans (hM _) (Nat.le_max_right _ _)

/-- An actual strict cycle supplies an ordinary positive return,
    independently of the existence of a supplied infinite itinerary. -/
theorem strict_cycle_embeds_collatz_cycle {x : ℕ}
    (h : OnStrictCycle x) :
    ∃ p : ℕ, 0 < p ∧ (collatzT^[p]) (collatzL x) = collatzL x := by
  obtain ⟨w, hw, hs, hclose⟩ := h
  refine ⟨wordClock w, wordClock_pos hw, ?_⟩
  rw [strict_walk_embeds_collatz hs, hclose]

/-- Under the infinite-survivor hypothesis, even a repeat at
    non-packet ordinary cuts forces a strict cycle through x. -/
theorem strict_cycle_of_collatz_repeat
    {x : ℕ} {e : ℕ → Letter} (h : InfiniteItinerary x e)
    {i j : ℕ} (hij : i < j)
    (he : (collatzT^[i]) (collatzL x) =
      (collatzT^[j]) (collatzL x)) :
    OnStrictCycle x := by
  have hb := collatz_repeat_bounded hij he
  exact bounded_orbit_imp_cycle h
    ((strict_orbit_bounded_iff_collatz_bounded h).mpr hb)

theorem strict_cycle_iff_collatz_cycle
    {x : ℕ} {e : ℕ → Letter} (h : InfiniteItinerary x e) :
    OnStrictCycle x ↔
      ∃ p : ℕ, 0 < p ∧ (collatzT^[p]) (collatzL x) = collatzL x := by
  constructor
  · exact strict_cycle_embeds_collatz_cycle
  · rintro ⟨p, hp, hret⟩
    apply strict_cycle_of_collatz_repeat h (i := 0) (j := p) hp
    exact hret.symm

/-- Any strict cycle at x must be the initial block of its given
    infinite itinerary, by determinism. -/
theorem strict_itinerary_return_of_cycle
    {x : ℕ} {e : ℕ → Letter} (h : InfiniteItinerary x e)
    (hc : OnStrictCycle x) :
    ∃ p : ℕ, 0 < p ∧ itineraryState e x p = x := by
  obtain ⟨w, hw, hs, hclose⟩ := hc
  have hp : 0 < w.length := by
    cases w with
    | nil => exact False.elim (hw rfl)
    | cons a w => simp
  have he : itineraryPrefix e w.length = w :=
    follows_word_eq_of_length (itineraryPrefix e w.length) w x
      (itineraryPrefix_length e w.length) (h w.length).2 hs.2
  refine ⟨w.length, hp, ?_⟩
  unfold itineraryState
  rw [he, hclose]

/-- Periodicity as a positive return time for the strict and ordinary
    state trajectories. -/
theorem strict_orbit_periodic_iff_collatz_periodic
    {x : ℕ} {e : ℕ → Letter} (h : InfiniteItinerary x e) :
    (∃ p : ℕ, 0 < p ∧ itineraryState e x p = x) ↔
      (∃ q : ℕ, 0 < q ∧ (collatzT^[q]) (collatzL x) = collatzL x) := by
  constructor
  · rintro ⟨p, hp, hret⟩
    refine ⟨collatzPacketTime e p,
      lt_of_lt_of_le hp (collatzPacketTime_ge e p), ?_⟩
    rw [strict_itinerary_embeds_collatz h p, hret]
  · intro hc
    exact strict_itinerary_return_of_cycle h
      ((strict_cycle_iff_collatz_cycle h).mpr hc)

/-- Eventual periodicity of the letter word is equivalent to eventual
    periodicity of the ordinary trajectory, expressed by a repeat of
    two distinct ordinary cuts. Both directions actually yield a
    positive return through the original strict start. -/
theorem strict_itinerary_eventually_periodic_iff_collatz_repeat
    {x : ℕ} {e : ℕ → Letter} (h : InfiniteItinerary x e) :
    EventuallyPeriodicItinerary e ↔
      ∃ i j : ℕ, i < j ∧
        (collatzT^[i]) (collatzL x) = (collatzT^[j]) (collatzL x) := by
  constructor
  · intro he
    have hc : OnStrictCycle x :=
      eventually_periodic_itinerary_imp_cycle h he
    obtain ⟨p, hp, hret⟩ := strict_cycle_embeds_collatz_cycle hc
    exact ⟨0, p, hp, hret.symm⟩
  · rintro ⟨i, j, hij, he⟩
    obtain ⟨p, hp, hret⟩ := strict_itinerary_return_of_cycle h
      (strict_cycle_of_collatz_repeat h hij he)
    have hshift := infiniteItinerary_shift h p
    rw [hret] at hshift
    have hword := infiniteItinerary_unique hshift h
    refine ⟨0, p, hp, ?_⟩
    intro n
    simpa only [Nat.zero_add] using congrFun hword n


noncomputable section




/-- Equal length-l labels at low cuts force equal states by the
exact native cylinder congruence, and hence equal indices.
The injectivity hypothesis is exactly pairwise distinctness of the
orbit states; no global complexity assumption is made. -/
theorem orbit_factor_count_lower
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e)
    (hdistinct : Function.Injective (itineraryState e x))
    (N l : ℕ) :
    (orbitLowFactorCuts e x N l).card ≤
      (orbitFactorsUpTo e N l).card := by
  apply Finset.card_le_card_of_injOn
    (fun i => itinerarySegment e i l)
  · intro i hi
    change i ∈ (Finset.range N).filter
      (fun k => itineraryState e x k < 10 * 2 ^ (11 * l)) at hi
    exact Finset.mem_image_of_mem (fun k => itinerarySegment e k l)
      (Finset.mem_filter.mp hi).1
  · intro i hi j hj hij
    change i ∈ (Finset.range N).filter
      (fun k => itineraryState e x k < 10 * 2 ^ (11 * l)) at hi
    change j ∈ (Finset.range N).filter
      (fun k => itineraryState e x k < 10 * 2 ^ (11 * l)) at hj
    have hsi := infiniteItinerary_segment hinf i l
    have hsj := infiniteItinerary_segment hinf j l
    change itinerarySegment e i l = itinerarySegment e j l at hij
    rw [← hij] at hsj
    have hclock := (wordClock_length_bounds (itinerarySegment e i l)).1
    rw [itinerarySegment_length] at hclock
    have hpow : (2 : ℕ) ^ (11 * l) ≤
        2 ^ wordClock (itinerarySegment e i l) :=
      Nat.pow_le_pow_of_le (by norm_num : 1 < (2 : ℕ)) hclock
    have hmod : 10 * 2 ^ (11 * l) ≤
        10 * 2 ^ wordClock (itinerarySegment e i l) :=
      Nat.mul_le_mul_left 10 hpow
    exact hdistinct (successful_eq_of_lt_cylinder hsi hsj
      (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hmod)
      (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hmod))


theorem mem_orbitFactorWordsOfLength (l : ℕ) (w : List Letter) :
    w ∈ orbitFactorWordsOfLength l ↔ w.length = l := by
  induction l generalizing w with
  | zero => simp [orbitFactorWordsOfLength]
  | succ l ih =>
      change w ∈
        (orbitFactorWordsOfLength l).image (List.cons Letter.A) ∪
          (orbitFactorWordsOfLength l).image (List.cons Letter.B) ↔
        w.length = l + 1
      constructor
      · intro hw
        rcases Finset.mem_union.mp hw with ha | hb
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
          simp only [List.length_cons, (ih v).mp hv]
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
          simp only [List.length_cons, (ih v).mp hv]
      · intro hw
        cases w with
        | nil => simp at hw
        | cons a v =>
            have hv : v.length = l := by
              simp only [List.length_cons] at hw
              omega
            have hm := (ih v).mpr hv
            cases a with
            | A =>
                exact Finset.mem_union.mpr
                  (Or.inl (Finset.mem_image.mpr ⟨v, hm, rfl⟩))
            | B =>
                exact Finset.mem_union.mpr
                  (Or.inr (Finset.mem_image.mpr ⟨v, hm, rfl⟩))


theorem mem_orbitFactors (e : ℕ → Letter) (l : ℕ) (w : List Letter) :
    w ∈ orbitFactors e l ↔ ∃ i : ℕ, itinerarySegment e i l = w := by
  classical
  unfold orbitFactors
  constructor
  · intro hw
    exact (Finset.mem_filter.mp hw).2
  · rintro ⟨i, rfl⟩
    exact Finset.mem_filter.mpr
      ⟨(mem_orbitFactorWordsOfLength l _).mpr
        (itinerarySegment_length e i l), ⟨i, rfl⟩⟩


theorem orbitFactorsUpTo_card_le_complexity (e : ℕ → Letter)
    (N l : ℕ) :
    (orbitFactorsUpTo e N l).card ≤ orbitFactorComplexity e l := by
  unfold orbitFactorComplexity
  apply Finset.card_le_card
  intro w hw
  change w ∈ (Finset.range N).image
    (fun i => itinerarySegment e i l) at hw
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hw
  exact (mem_orbitFactors e l w).mpr ⟨i, hi⟩

theorem orbit_factor_complexity_ge_of_all_low
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e)
    (hdistinct : Function.Injective (itineraryState e x))
    {N l : ℕ}
    (hsmall : ∀ i < N, itineraryState e x i < 10 * 2 ^ (11 * l)) :
    N ≤ orbitFactorComplexity e l := by
  have heq : orbitLowFactorCuts e x N l = Finset.range N := by
    ext i
    simp only [orbitLowFactorCuts, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hi => hi.1, fun hi => ⟨hi, hsmall i hi⟩⟩
  have hc := orbit_factor_count_lower hinf hdistinct N l
  rw [heq, Finset.card_range] at hc
  exact hc.trans (orbitFactorsUpTo_card_le_complexity e N l)

/-- Corrected growth envelope. The exact A-row fixed shift is 189/139,
which is greater than 1. For a successful all-A prefix of length i,
the endpoint is a^i * (x + 189/139) - 189/139, where a = 2187/2048.
At i = 21 this already exceeds a^i * (x+1), because
50 * 2187^21 > 189 * 2048^21. Such finite prefixes exist by
finiteCylinder_exists. Thus the proposed x+1 envelope is not a valid
general finite row estimate. Using x+2 proves the same requested
linear complexity coefficient, with only an additive change. -/
theorem guarded_step_growth_shift_two (a : Letter) (x : ℕ)
    (hg : Guard a x) :
    (step a x : ℝ) + 2 ≤
      ((2187 : ℝ) / 2048) * ((x : ℝ) + 2) := by
  have he := step_equation a x hg
  cases a with
  | A =>
      norm_num [bitClock, ternaryClock, offset] at he
      have hr : (2048 : ℝ) * (step Letter.A x : ℝ) =
          2187 * (x : ℝ) + 189 := by
        exact_mod_cast he
      linarith
  | B =>
      norm_num [bitClock, ternaryClock, offset] at he
      have hr : (65536 : ℝ) * (step Letter.B x : ℝ) =
          59049 * (x : ℝ) + 5103 := by
        exact_mod_cast he
      have hx : (0 : ℝ) ≤ (x : ℝ) := by positivity
      linarith

theorem itineraryState_growth_shift_two
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e) (i : ℕ) :
    (itineraryState e x i : ℝ) + 2 ≤
      ((2187 : ℝ) / 2048) ^ i * ((x : ℝ) + 2) := by
  induction i with
  | zero =>
      change (x : ℝ) + 2 ≤ ((2187 : ℝ) / 2048) ^ (0 : ℕ) *
        ((x : ℝ) + 2)
      simp
  | succ i ih =>
      rw [itineraryState_succ, pow_succ]
      calc
        (step (e i) (itineraryState e x i) : ℝ) + 2 ≤
            ((2187 : ℝ) / 2048) * ((itineraryState e x i : ℝ) + 2) :=
          guarded_step_growth_shift_two (e i) (itineraryState e x i)
            (infiniteItinerary_guard hinf i)
        _ ≤ ((2187 : ℝ) / 2048) *
            (((2187 : ℝ) / 2048) ^ i * ((x : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (((2187 : ℝ) / 2048) ^ i * ((2187 : ℝ) / 2048)) *
            ((x : ℝ) + 2) := by ring

theorem itineraryState_growth_bound
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e) (i : ℕ) :
    (itineraryState e x i : ℝ) ≤
      ((2187 : ℝ) / 2048) ^ i * ((x : ℝ) + 2) := by
  have h := itineraryState_growth_shift_two hinf i
  linarith

theorem itineraryState_log_growth_bound
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e) (i : ℕ) :
    logTwo ((itineraryState e x i : ℝ) + 2) ≤
      (i : ℝ) * logTwo ((2187 : ℝ) / 2048) +
        logTwo ((x : ℝ) + 2) := by
  have h := logTwo_mono
    (by positivity : 0 < (itineraryState e x i : ℝ) + 2)
    (itineraryState_growth_shift_two hinf i)
  rw [logTwo_mul
    (pow_pos (by norm_num : 0 < (2187 : ℝ) / 2048) i)
    (by positivity : 0 < (x : ℝ) + 2), logTwo_pow] at h
  exact h

theorem orbitFactorGrowthLog_pos :
    0 < logTwo ((2187 : ℝ) / 2048) := by
  have h := logTwo_lt (by norm_num : 0 < (1 : ℝ))
    (by norm_num : (1 : ℝ) < 2187 / 2048)
  rw [r17_logTwo_one] at h
  exact h

/-- A logarithmic growth certificate ensuring the starting cut is
strictly below the length-l native cylinder. We use the smaller real
threshold 2^(11*l), leaving the harmless native factor 10 unused. -/
theorem itineraryState_lt_factorCylinder_of_log_bound
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e) {i l : ℕ}
    (hsmall : (i : ℝ) * logTwo ((2187 : ℝ) / 2048) +
      logTwo ((x : ℝ) + 2) ≤ 11 * (l : ℝ)) :
    itineraryState e x i < 10 * 2 ^ (11 * l) := by
  have hlog := (itineraryState_log_growth_bound hinf i).trans hsmall
  have hpow : (itineraryState e x i : ℝ) + 2 ≤
      (2 : ℝ) ^ (11 * l) := by
    by_contra hn
    have hbad := logTwo_lt
      (pow_pos (by norm_num : 0 < (2 : ℝ)) (11 * l))
      (lt_of_not_ge hn)
    rw [logTwo_pow, logTwo_two, mul_one] at hbad
    have hbad' : 11 * (l : ℝ) <
        logTwo ((itineraryState e x i : ℝ) + 2) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbad
    exact (not_lt_of_ge hlog) hbad'
  have hp : 0 < (2 : ℝ) ^ (11 * l) := by positivity
  have hr : (itineraryState e x i : ℝ) < 10 * (2 : ℝ) ^ (11 * l) := by
    linarith
  exact_mod_cast hr


/-- Quantitative global factor complexity: the exact coefficient
11 / log_2(2187/2048), with an explicit natural additive constant.
Natural subtraction is truncated at zero, so this holds for all l,
including l = 0. -/
theorem orbit_factor_complexity_linear_explicit
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e)
    (hdistinct : Function.Injective (itineraryState e x))
    (l : ℕ) :
    Nat.floor (11 * (l : ℝ) / logTwo ((2187 : ℝ) / 2048)) -
        orbitFactorOffset x ≤ orbitFactorComplexity e l := by
  let g : ℝ := logTwo ((2187 : ℝ) / 2048)
  let F : ℕ := Nat.floor (11 * (l : ℝ) / g)
  let C : ℕ := orbitFactorOffset x
  let N : ℕ := F - C
  change N ≤ orbitFactorComplexity e l
  have hg : 0 < g := orbitFactorGrowthLog_pos
  have hF : (F : ℝ) ≤ 11 * (l : ℝ) / g := by
    dsimp only [F]
    exact Nat.floor_le (div_nonneg (by positivity) hg.le)
  have hC : logTwo ((x : ℝ) + 2) / g ≤ (C : ℝ) := by
    dsimp only [C, orbitFactorOffset, g]
    exact Nat.le_ceil _
  have hFg : (F : ℝ) * g ≤ 11 * (l : ℝ) :=
    (le_div_iff₀ hg).mp hF
  have hCg : logTwo ((x : ℝ) + 2) ≤ (C : ℝ) * g :=
    (div_le_iff₀ hg).mp hC
  apply orbit_factor_complexity_ge_of_all_low hinf hdistinct
    (N := N) (l := l)
  intro i hi
  have hiF : i + C ≤ F := by
    change i < F - C at hi
    omega
  have hiR : (i : ℝ) + (C : ℝ) ≤ (F : ℝ) := by
    exact_mod_cast hiF
  apply itineraryState_lt_factorCylinder_of_log_bound hinf
  change (i : ℝ) * g + logTwo ((x : ℝ) + 2) ≤ 11 * (l : ℝ)
  calc
    (i : ℝ) * g + logTwo ((x : ℝ) + 2) ≤
        (i : ℝ) * g + (C : ℝ) * g := by linarith
    _ = ((i : ℝ) + (C : ℝ)) * g := by ring
    _ ≤ (F : ℝ) * g := mul_le_mul_of_nonneg_right hiR hg.le
    _ ≤ 11 * (l : ℝ) := hFg

/-- Headline in the requested existential-constant form.
The stronger explicit witness is orbitFactorOffset x. -/
theorem orbit_factor_complexity_linear
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e)
    (hdistinct : Function.Injective (itineraryState e x)) :
    ∃ C : ℕ, ∀ l : ℕ,
      Nat.floor (11 * (l : ℝ) / logTwo ((2187 : ℝ) / 2048)) -
        C ≤ orbitFactorComplexity e l :=
  ⟨orbitFactorOffset x, orbit_factor_complexity_linear_explicit hinf hdistinct⟩


end





theorem collatzTrace_affine_row {w : List ℕ} {y z : ℕ}
    (h : collatzTrace w y z) :
    2 ^ w.length * z = collatzTraceMul w * y + collatzTraceAdd w := by
  induction w generalizing y z with
  | nil =>
      change y = z at h
      simp [collatzTraceMul, collatzTraceAdd, h]
  | cons b w ih =>
      change y % 2 = b ∧ collatzTrace w (collatzT y) z at h
      have hi := ih h.2
      have ht : 2 * collatzT y =
          (if b = 0 then 1 else 3) * y +
            (if b = 0 then 0 else 1) := by
        by_cases hb : b = 0
        · have hy : y % 2 = 0 := h.1.trans hb
          simp only [collatzT, hy, hb, if_true, one_mul, add_zero]
          omega
        · have hy : y % 2 ≠ 0 := fun he => hb (h.1.symm.trans he)
          simp only [collatzT, hy, hb, if_false]
          omega
      calc
        2 ^ (b :: w).length * z =
            2 * (2 ^ w.length * z) := by
              simp only [List.length_cons, pow_succ]
              ring
        _ = 2 * (collatzTraceMul w * collatzT y +
              collatzTraceAdd w) := by rw [hi]
        _ = collatzTraceMul w * (2 * collatzT y) +
              2 * collatzTraceAdd w := by ring
        _ = collatzTraceMul w *
              ((if b = 0 then 1 else 3) * y +
                (if b = 0 then 0 else 1)) +
              2 * collatzTraceAdd w := by rw [ht]
        _ = collatzTraceMul (b :: w) * y +
              collatzTraceAdd (b :: w) := by
                simp only [collatzTraceMul, collatzTraceAdd]
                ring

theorem collatzPacketA_trace_row {y z : ℕ}
    (h : collatzTrace collatzPacketA y z) :
    2048 * z = 2187 * y + 3443 := by
  have he := collatzTrace_affine_row h
  norm_num [collatzPacketA, collatzTraceMul, collatzTraceAdd] at he
  exact he

theorem collatzPacketB_trace_row {y z : ℕ}
    (h : collatzTrace collatzPacketB y z) :
    65536 * z = 59049 * y + 140065 := by
  have he := collatzTrace_affine_row h
  norm_num [collatzPacketB, collatzTraceMul, collatzTraceAdd] at he
  exact he

/-- The unextended parity word fixes the input modulo 2048, but
    does not itself impose the exact strict guard. -/
theorem collatzPacketA_trace_iff (y z : ℕ) :
    collatzTrace collatzPacketA y z ↔
      ∃ t : ℕ, y = 2048 * t + 1095 ∧ z = 2187 * t + 1171 := by
  constructor
  · intro h
    have he := collatzPacketA_trace_row h
    obtain ⟨t, ht⟩ := collatz_affine_input_residue
      (m := 2048) (c := 2187) (d := 3443) (r := 1095)
      (by norm_num) (by norm_num) (by norm_num [Nat.ModEq]) he
    refine ⟨t, ht, ?_⟩
    rw [ht] at he
    linarith
  · rintro ⟨t, hy, hz⟩
    rw [hy, hz]
    exact collatzPacketA_affine_trace t

theorem collatzPacketB_trace_iff (y z : ℕ) :
    collatzTrace collatzPacketB y z ↔
      ∃ t : ℕ, y = 65536 * t + 17479 ∧ z = 59049 * t + 15751 := by
  constructor
  · intro h
    have he := collatzPacketB_trace_row h
    obtain ⟨t, ht⟩ := collatz_affine_input_residue
      (m := 65536) (c := 59049) (d := 140065) (r := 17479)
      (by norm_num) (by norm_num) (by norm_num [Nat.ModEq]) he
    refine ⟨t, ht, ?_⟩
    rw [ht] at he
    linarith
  · rintro ⟨t, hy, hz⟩
    rw [hy, hz]
    exact collatzPacketB_affine_trace t

theorem collatzPacketA_input_residue {y z : ℕ}
    (h : collatzTrace collatzPacketA y z) :
    y % 2048 = 1095 := by
  obtain ⟨t, ht, _⟩ := (collatzPacketA_trace_iff y z).mp h
  rw [ht]
  omega

theorem collatzPacketB_input_residue {y z : ℕ}
    (h : collatzTrace collatzPacketB y z) :
    y % 65536 = 17479 := by
  obtain ⟨t, ht, _⟩ := (collatzPacketB_trace_iff y z).mp h
  rw [ht]
  omega

theorem collatzL_entrance {x : ℕ} (hx : Native x) :
    collatzL x % 216 = 199 := by
  have he := collatzL_exact hx
  change x % 10 = 9 at hx
  have hL : collatzL x = 216 * (x / 10) + 199 := by omega
  rw [hL]
  omega

theorem collatzL_entrance_iff (y : ℕ) :
    y % 216 = 199 ↔ ∃ x : ℕ, Native x ∧ y = collatzL x := by
  constructor
  · intro hy
    refine ⟨10 * (y / 216) + 9, ?_, ?_⟩
    · unfold Native
      omega
    · unfold collatzL
      omega
  · rintro ⟨x, hx, rfl⟩
    exact collatzL_entrance hx

/-- Entrance at the initial cut only: this is the CRT class forced
    by the unextended A word and the entrance condition. -/
theorem collatzPacketA_initial_entrance_residue {y z : ℕ}
    (h : collatzTrace collatzPacketA y z) :
    y % 216 = 199 ↔ y % 55296 = 17479 := by
  constructor
  · intro hy
    obtain ⟨u, hu, _⟩ := (collatzPacketA_trace_iff y z).mp h
    have hy' : y = 216 * (y / 216) + 199 := by omega
    have he : 27 * (y / 216 + 1) = 256 * u + 139 := by linarith
    obtain ⟨t, ht⟩ := collatz_affine_input_residue
      (m := 27) (c := 256) (d := 139) (r := 8)
      (by norm_num) (by norm_num) (by norm_num [Nat.ModEq]) he
    rw [hu, ht]
    omega
  · intro hy
    have he : y = 55296 * (y / 55296) + 17479 := by omega
    rw [he]
    omega

theorem collatzPacketB_initial_entrance_residue {y z : ℕ}
    (h : collatzTrace collatzPacketB y z) :
    y % 216 = 199 ↔ y % 1769472 = 17479 := by
  constructor
  · intro hy
    obtain ⟨u, hu, _⟩ := (collatzPacketB_trace_iff y z).mp h
    have hy' : y = 216 * (y / 216) + 199 := by omega
    have he : 27 * (y / 216 + 1) = 8192 * u + 2187 := by linarith
    obtain ⟨t, ht⟩ := collatz_affine_input_residue
      (m := 27) (c := 8192) (d := 2187) (r := 0)
      (by norm_num) (by norm_num) (by norm_num [Nat.ModEq]) he
    rw [hu, ht]
    omega
  · intro hy
    have he : y = 1769472 * (y / 1769472) + 17479 := by omega
    rw [he]
    omega

/-- Both cuts in the entrance class recover the entire strict
    parameter, including the exact valuation condition.
    Adding the two cut equations gives an invertible coefficient
    modulo 216, so no search through residue classes is needed. -/
theorem collatzPacketA_two_entrance_parameter {y z : ℕ}
    (h : collatzTrace collatzPacketA y z)
    (hy : y % 216 = 199) (hz : z % 216 = 199) :
    ∃ t : ℕ, y = 442368 * t + 238663 ∧ z = 472392 * t + 254863 := by
  obtain ⟨u, hu, hv⟩ := (collatzPacketA_trace_iff y z).mp h
  have hy' : y = 216 * (y / 216) + 199 := by omega
  have hz' : z = 216 * (z / 216) + 199 := by omega
  have he : 216 * (y / 216 + z / 216 + 2) =
      4235 * u + 2300 := by linarith
  obtain ⟨t, ht⟩ := collatz_affine_input_residue
    (m := 216) (c := 4235) (d := 2300) (r := 116)
    (by norm_num) (by norm_num) (by norm_num [Nat.ModEq]) he
  refine ⟨t, ?_, ?_⟩
  · rw [hu, ht]
    ring
  · rw [hv, ht]
    ring

theorem collatzPacketB_two_entrance_parameter {y z : ℕ}
    (h : collatzTrace collatzPacketB y z)
    (hy : y % 216 = 199) (hz : z % 216 = 199) :
    ∃ t : ℕ, y = 14155776 * t + 17479 ∧ z = 12754584 * t + 15751 := by
  obtain ⟨u, hu, hv⟩ := (collatzPacketB_trace_iff y z).mp h
  have hy' : y = 216 * (y / 216) + 199 := by omega
  have hz' : z = 216 * (z / 216) + 199 := by omega
  have he : 216 * (y / 216 + z / 216 + 2) =
      124585 * u + 33264 := by linarith
  obtain ⟨t, ht⟩ := collatz_affine_input_residue
    (m := 216) (c := 124585) (d := 33264) (r := 0)
    (by norm_num) (by norm_num) (by norm_num [Nat.ModEq]) he
  refine ⟨t, ?_, ?_⟩
  · rw [hu, ht]
    ring
  · rw [hv, ht]
    ring

/-- Exact necessary and sufficient input residues, conditional on
    the literal packet trace. -/
theorem collatzPacketA_exact_residue {y z : ℕ}
    (h : collatzTrace collatzPacketA y z) :
    (y % 216 = 199 ∧ z % 216 = 199) ↔
      y % 442368 = 238663 := by
  constructor
  · rintro ⟨hy, hz⟩
    obtain ⟨t, ht, _⟩ := collatzPacketA_two_entrance_parameter h hy hz
    rw [ht]
    omega
  · intro hy
    obtain ⟨u, hu, hv⟩ := (collatzPacketA_trace_iff y z).mp h
    have he : y = 442368 * (y / 442368) + 238663 := by omega
    have ht : u = 216 * (y / 442368) + 116 := by linarith
    constructor
    · rw [he]
      omega
    · rw [hv, ht]
      omega

theorem collatzPacketB_exact_residue {y z : ℕ}
    (h : collatzTrace collatzPacketB y z) :
    (y % 216 = 199 ∧ z % 216 = 199) ↔
      y % 14155776 = 17479 := by
  constructor
  · rintro ⟨hy, hz⟩
    obtain ⟨t, ht, _⟩ := collatzPacketB_two_entrance_parameter h hy hz
    rw [ht]
    omega
  · intro hy
    obtain ⟨u, hu, hv⟩ := (collatzPacketB_trace_iff y z).mp h
    have he : y = 14155776 * (y / 14155776) + 17479 := by omega
    have ht : u = 216 * (y / 14155776) := by linarith
    constructor
    · rw [he]
      omega
    · rw [hv, ht]
      omega

/-- Corrected packet converse: the endpoint must also be in the
    entrance class, or equivalently the stronger input residue
    must hold. The odd guard quotient is constructed explicitly. -/
theorem collatz_packet_A_converse {y z : ℕ}
    (h : collatzTrace collatzPacketA y z)
    (hy : y % 216 = 199) (hz : z % 216 = 199) :
    ∃ x : ℕ, Native x ∧ Guard Letter.A x ∧
      y = collatzL x ∧ z = collatzL (step Letter.A x) := by
  obtain ⟨t, ht, _⟩ := collatzPacketA_two_entrance_parameter h hy hz
  let x := 20480 * t + 11049
  have hx : Native x := by
    change (20480 * t + 11049) % 10 = 9
    omega
  have hg : Guard Letter.A x := by
    refine ⟨810 * t + 437, ?_, by omega⟩
    change 81 * (20480 * t + 11049) + 7 =
      2048 * (810 * t + 437)
    ring
  have hL : y = collatzL x := by
    rw [ht]
    change 442368 * t + 238663 =
      (108 * (20480 * t + 11049) + 23) / 5
    omega
  have h1 := (collatzTrace_spec h).1
  have h2 := (collatzTrace_spec (collatz_packet_A_trace hx hg)).1
  rw [hL] at h1
  exact ⟨x, hx, hg, hL, h1.symm.trans h2⟩

theorem collatz_packet_B_converse {y z : ℕ}
    (h : collatzTrace collatzPacketB y z)
    (hy : y % 216 = 199) (hz : z % 216 = 199) :
    ∃ x : ℕ, Native x ∧ Guard Letter.B x ∧
      y = collatzL x ∧ z = collatzL (step Letter.B x) := by
  obtain ⟨t, ht, _⟩ := collatzPacketB_two_entrance_parameter h hy hz
  let x := 655360 * t + 809
  have hx : Native x := by
    change (655360 * t + 809) % 10 = 9
    omega
  have hg : Guard Letter.B x := by
    refine ⟨810 * t + 1, ?_, by omega⟩
    change 81 * (655360 * t + 809) + 7 =
      65536 * (810 * t + 1)
    ring
  have hL : y = collatzL x := by
    rw [ht]
    change 14155776 * t + 17479 =
      (108 * (655360 * t + 809) + 23) / 5
    omega
  have h1 := (collatzTrace_spec h).1
  have h2 := (collatzTrace_spec (collatz_packet_B_trace hx hg)).1
  rw [hL] at h1
  exact ⟨x, hx, hg, hL, h1.symm.trans h2⟩

theorem collatz_packet_A_converse_iff {y z : ℕ}
    (h : collatzTrace collatzPacketA y z) :
    (∃ x : ℕ, Native x ∧ Guard Letter.A x ∧
      y = collatzL x ∧ z = collatzL (step Letter.A x)) ↔
      y % 442368 = 238663 := by
  constructor
  · rintro ⟨x, hx, hg, hy, hz⟩
    apply (collatzPacketA_exact_residue h).mp
    rw [hy, hz]
    exact ⟨collatzL_entrance hx, collatzL_entrance (native_step hx hg)⟩
  · intro hr
    obtain ⟨hy, hz⟩ := (collatzPacketA_exact_residue h).mpr hr
    exact collatz_packet_A_converse h hy hz

theorem collatz_packet_B_converse_iff {y z : ℕ}
    (h : collatzTrace collatzPacketB y z) :
    (∃ x : ℕ, Native x ∧ Guard Letter.B x ∧
      y = collatzL x ∧ z = collatzL (step Letter.B x)) ↔
      y % 14155776 = 17479 := by
  constructor
  · rintro ⟨x, hx, hg, hy, hz⟩
    apply (collatzPacketB_exact_residue h).mp
    rw [hy, hz]
    exact ⟨collatzL_entrance hx, collatzL_entrance (native_step hx hg)⟩
  · intro hr
    obtain ⟨hy, hz⟩ := (collatzPacketB_exact_residue h).mpr hr
    exact collatz_packet_B_converse h hy hz

/-- The original one-cut assertion is false for each packet.
    In A the counterexample is also a genuine B entrance. -/
theorem collatz_packet_A_entrance_only_counterexample :
    collatzTrace collatzPacketA 17479 18667 ∧
      17479 % 216 = 199 ∧
      ¬ ∃ x : ℕ, Native x ∧ Guard Letter.A x ∧
        17479 = collatzL x ∧ 18667 = collatzL (step Letter.A x) := by
  have h : collatzTrace collatzPacketA 17479 18667 :=
    collatzPacketA_affine_trace 8
  refine ⟨h, by norm_num, ?_⟩
  intro he
  have hr := (collatz_packet_A_converse_iff h).mp he
  norm_num at hr

theorem collatz_packet_B_entrance_only_counterexample :
    collatzTrace collatzPacketB 7095367 6393043 ∧
      7095367 % 216 = 199 ∧
      ¬ ∃ x : ℕ, Native x ∧ Guard Letter.B x ∧
        7095367 = collatzL x ∧ 6393043 = collatzL (step Letter.B x) := by
  have h : collatzTrace collatzPacketB 7095367 6393043 :=
    collatzPacketB_affine_trace 108
  refine ⟨h, by norm_num, ?_⟩
  intro he
  have hr := (collatz_packet_B_converse_iff h).mp he
  norm_num at hr



theorem collatzPackets_length (w : List Letter) :
    (collatzPackets w).length = wordClock w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      change (collatzPacketWord a ++ collatzPackets w).length =
        bitClock a + wordClock w
      rw [List.length_append, ih]
      cases a <;> rfl

theorem collatz_packet_converse {a : Letter} {y z : ℕ}
    (h : collatzTrace (collatzPacketWord a) y z)
    (hy : y % 216 = 199) (hz : z % 216 = 199) :
    ∃ x : ℕ, Native x ∧ Guard a x ∧
      y = collatzL x ∧ z = collatzL (step a x) := by
  cases a with
  | A => exact collatz_packet_A_converse h hy hz
  | B => exact collatz_packet_B_converse h hy hz

/-- Every packet starts at 7 modulo 8 and ends at 10 modulo 27,
    even if neither endpoint is assumed to be a strict cut. -/
theorem collatz_packet_boundary {a : Letter} {y z : ℕ}
    (h : collatzTrace (collatzPacketWord a) y z) :
    y % 8 = 7 ∧ z % 27 = 10 := by
  cases a with
  | A =>
      obtain ⟨t, ht, hu⟩ := (collatzPacketA_trace_iff y z).mp h
      rw [ht, hu]
      constructor <;> omega
  | B =>
      obtain ⟨t, ht, hu⟩ := (collatzPacketB_trace_iff y z).mp h
      rw [ht, hu]
      constructor <;> omega

theorem collatz_entrance_of_mods {y : ℕ}
    (h8 : y % 8 = 7) (h27 : y % 27 = 10) :
    y % 216 = 199 := by
  have he : 27 * (y / 27 + 1) = 8 * (y / 8 + 3) + 0 := by omega
  obtain ⟨t, ht⟩ := collatz_affine_input_residue
    (m := 27) (c := 8) (d := 0) (r := 0)
    (by norm_num) (by norm_num) (by norm_num [Nat.ModEq]) he
  have hy : y + 17 = 216 * t := by omega
  have hpos : 0 < t := by omega
  have hy' : y = 216 * (t - 1) + 199 := by omega
  rw [hy']
  omega

theorem collatz_entrance_mod8 {y : ℕ} (h : y % 216 = 199) :
    y % 8 = 7 := by
  have he : y = 216 * (y / 216) + 199 := by omega
  rw [he]
  omega

theorem collatzTrace_append_iff (u v : List ℕ) (y z : ℕ) :
    collatzTrace (u ++ v) y z ↔
      ∃ t : ℕ, collatzTrace u y t ∧ collatzTrace v t z := by
  induction u generalizing y with
  | nil =>
      constructor
      · intro h
        exact ⟨y, rfl, h⟩
      · rintro ⟨t, ht, h⟩
        change y = t at ht
        subst t
        exact h
  | cons b u ih =>
      change (y % 2 = b ∧ collatzTrace (u ++ v) (collatzT y) z) ↔
        ∃ t : ℕ, (y % 2 = b ∧ collatzTrace u (collatzT y) t) ∧
          collatzTrace v t z
      constructor
      · rintro ⟨hb, h⟩
        obtain ⟨t, ht, hz⟩ := (ih (collatzT y)).mp h
        exact ⟨t, ⟨hb, ht⟩, hz⟩
      · rintro ⟨t, ⟨hb, ht⟩, hz⟩
        exact ⟨hb, (ih (collatzT y)).mpr ⟨t, ht, hz⟩⟩

theorem collatzPackets_start_mod8 {w : List Letter} {y z : ℕ}
    (hw : w ≠ []) (h : collatzTrace (collatzPackets w) y z) :
    y % 8 = 7 := by
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons a w =>
      change collatzTrace (collatzPacketWord a ++ collatzPackets w) y z at h
      obtain ⟨t, ht, _⟩ :=
        (collatzTrace_append_iff (collatzPacketWord a) (collatzPackets w) y z).mp h
      exact (collatz_packet_boundary ht).1

/-- Finite converse with both external cuts in the native image.
    Internal cuts need no additional hypothesis: the preceding
    packet supplies the mod-27 class and the following packet
    supplies the mod-8 class. -/
theorem collatz_packet_walk_converse {w : List Letter} {x z : ℕ}
    (hx : Native x)
    (h : collatzTrace (collatzPackets w) (collatzL x) z)
    (hz : z % 216 = 199) :
    Successful w x ∧ z = collatzL (walk w x) := by
  induction w generalizing x z with
  | nil =>
      change collatzL x = z at h
      exact ⟨⟨hx, trivial⟩, h.symm⟩
  | cons a w ih =>
      change collatzTrace (collatzPacketWord a ++ collatzPackets w)
        (collatzL x) z at h
      obtain ⟨v, hfirst, htail⟩ :=
        (collatzTrace_append_iff (collatzPacketWord a) (collatzPackets w)
          (collatzL x) z).mp h
      have h27 := (collatz_packet_boundary hfirst).2
      have h8 : v % 8 = 7 := by
        by_cases hw : w = []
        · have he : v = z := by simpa [hw, collatzPackets, collatzTrace] using htail
          rw [he]
          exact collatz_entrance_mod8 hz
        · exact collatzPackets_start_mod8 hw htail
      have hv := collatz_entrance_of_mods h8 h27
      obtain ⟨u, _, hg, hu, hv'⟩ :=
        collatz_packet_converse hfirst (collatzL_entrance hx) hv
      have hux : u = x := collatzL_injective hu.symm
      subst u
      rw [hv'] at htail
      obtain ⟨hs, hend⟩ := ih (native_step hx hg) htail hz
      exact ⟨⟨hx, hg, hs.2⟩, hend⟩

theorem collatz_packet_cycle_is_strict_trace {w : List Letter} {y : ℕ}
    (hw : w ≠ []) (h : collatzTrace (collatzPackets w) y y)
    (hy : y % 216 = 199) :
    ∃ x : ℕ, Native x ∧ y = collatzL x ∧ OnStrictCycle x := by
  obtain ⟨x, hx, hxy⟩ := (collatzL_entrance_iff y).mp hy
  rw [hxy] at h
  obtain ⟨hs, hclose⟩ :=
    collatz_packet_walk_converse hx h (collatzL_entrance hx)
  exact ⟨x, hx, hxy, ⟨w, hw, hs, collatzL_injective hclose.symm⟩⟩

theorem collatzParityWord_length (p y : ℕ) :
    (collatzParityWord p y).length = p := by
  induction p generalizing y with
  | zero => rfl
  | succ p ih => simp [collatzParityWord, ih]

theorem collatzTrace_of_parityWord {w : List ℕ} {y : ℕ}
    (h : collatzParityWord w.length y = w) :
    collatzTrace w y ((collatzT^[w.length]) y) := by
  induction w generalizing y with
  | nil => rfl
  | cons b w ih =>
      change y % 2 :: collatzParityWord w.length (collatzT y) =
        b :: w at h
      obtain ⟨hb, ht⟩ := List.cons.inj h
      rw [List.length_cons, Function.iterate_succ_apply]
      exact ⟨hb, ih ht⟩

/-- Converse transfer for a positive ordinary return whose entire
    chronological parity word is a concatenation of packets.
    The return need not be the least positive period.
    Positivity of the initial state follows from its entrance class. -/
theorem collatz_packet_cycle_is_strict {w : List Letter} {y p : ℕ}
    (hp : 0 < p) (hreturn : (collatzT^[p]) y = y)
    (hword : collatzParityWord p y = collatzPackets w)
    (hy : y % 216 = 199) :
    ∃ x : ℕ, Native x ∧ y = collatzL x ∧ OnStrictCycle x := by
  have hl : p = (collatzPackets w).length := by
    have hh := congrArg List.length hword
    rw [collatzParityWord_length] at hh
    exact hh
  have hw : w ≠ [] := by
    intro he
    rw [he] at hl
    change p = 0 at hl
    omega
  have hword' : collatzParityWord (collatzPackets w).length y =
      collatzPackets w := by
    rw [← hl]
    exact hword
  have ht := collatzTrace_of_parityWord hword'
  rw [← hl, hreturn] at ht
  exact collatz_packet_cycle_is_strict_trace hw ht hy




theorem seam_guard_residue {a : Letter} {x : ℕ}
    (h : Guard a x) : x % 2048 = 809 := by
  rcases h with ⟨q, hq, _⟩
  cases a <;> norm_num [bitClock] at hq <;> omega

theorem seam_forward {y z : ℕ} {a b : Letter}
    (hy : Successful [Letter.A, Letter.A] y)
    (hz : Successful [Letter.A, Letter.A] z)
    (hgy : Guard a (walk [Letter.A, Letter.A] y))
    (hgz : Guard b (walk [Letter.A, Letter.A] z)) :
    Nat.ModEq 42949672960 y z := by
  have hbase := successful_cylinder_modEq hy hz
  have hfive : Nat.ModEq 5 y z :=
    hbase.of_dvd (by decide)
  have hend : Nat.ModEq 2048
      (walk [Letter.A, Letter.A] y)
      (walk [Letter.A, Letter.A] z) :=
    (seam_guard_residue hgy).trans (seam_guard_residue hgz).symm
  have hm := Nat.ModEq.mul_left'
    (2 ^ wordClock [Letter.A, Letter.A]) hend
  rw [successful_word_equation hy, successful_word_equation hz] at hm
  have hc := Nat.ModEq.add_right_cancel'
    (wordNumerator [Letter.A, Letter.A]) hm
  change Nat.ModEq 8589934592 (4782969 * y) (4782969 * z) at hc
  have htwo : Nat.ModEq 8589934592 y z :=
    Nat.ModEq.cancel_left_of_coprime (by decide) hc
  exact (Nat.modEq_and_modEq_iff_modEq_mul
    (show Nat.Coprime 5 8589934592 by decide)).mp ⟨hfive, htwo⟩

theorem seam_predecessor_dvd27 {w : ℕ}
    (h : HasStrictPredecessor w) : 27 ∣ w := by
  rcases h with ⟨a, v, _, ⟨q, hq, _⟩, hv⟩
  rw [← hv, step_eq_of_quotient a v q hq]
  cases a with
  | A =>
      exact ⟨q, rfl⟩
  | B =>
      refine ⟨27 * q, ?_⟩
      norm_num [quotientFactor]
      ring

theorem seam_backward_residue {w y : ℕ}
    (hw : 27 ∣ w) (hg : Guard Letter.B w)
    (he : step Letter.B w = y) :
    Nat.ModEq 1594323 (65536 * y) 5103 := by
  obtain ⟨k, hk⟩ := hw
  have hr := step_equation Letter.B w hg
  rw [he, hk] at hr
  norm_num [bitClock, ternaryClock, offset] at hr
  have hr' : 65536 * y = 1594323 * k + 5103 := by
    omega
  rw [hr']
  exact Nat.ModEq.modulus_mul_add

theorem seam_backward {w v y z : ℕ}
    (hw : 27 ∣ w) (hv : 27 ∣ v)
    (hg : Guard Letter.B w) (hg' : Guard Letter.B v)
    (he : step Letter.B w = y) (he' : step Letter.B v = z) :
    Nat.ModEq 1594323 y z := by
  have hm := (seam_backward_residue hw hg he).trans
    (seam_backward_residue hv hg' he').symm
  exact Nat.ModEq.cancel_left_of_coprime (by decide) hm

theorem seam_lattice_combine {y z : ℕ}
    (hf : Nat.ModEq 42949672960 y z)
    (hb : Nat.ModEq 1594323 y z) :
    Nat.ModEq 68475651442606080 y z := by
  have hc : Nat.Coprime 42949672960 1594323 := by decide
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hf, hb⟩

theorem seam_lattice {y z w v : ℕ} {a b : Letter}
    (hy : Successful [Letter.A, Letter.A] y)
    (hz : Successful [Letter.A, Letter.A] z)
    (hgy : Guard a (walk [Letter.A, Letter.A] y))
    (hgz : Guard b (walk [Letter.A, Letter.A] z))
    (hw : HasStrictPredecessor w)
    (hv : HasStrictPredecessor v)
    (hBy : Guard Letter.B w)
    (hBz : Guard Letter.B v)
    (hey : step Letter.B w = y)
    (hez : step Letter.B v = z) :
    Nat.ModEq 68475651442606080 y z := by
  exact seam_lattice_combine (seam_forward hy hz hgy hgz)
    (seam_backward (seam_predecessor_dvd27 hw)
      (seam_predecessor_dvd27 hv) hBy hBz hey hez)

theorem seam_lattice_distance {y z w v : ℕ} {a b : Letter}
    (hy : Successful [Letter.A, Letter.A] y)
    (hz : Successful [Letter.A, Letter.A] z)
    (hgy : Guard a (walk [Letter.A, Letter.A] y))
    (hgz : Guard b (walk [Letter.A, Letter.A] z))
    (hw : HasStrictPredecessor w)
    (hv : HasStrictPredecessor v)
    (hBy : Guard Letter.B w)
    (hBz : Guard Letter.B v)
    (hey : step Letter.B w = y)
    (hez : step Letter.B v = z)
    (hle : y ≤ z) :
    68475651442606080 ∣ z - y := by
  have hf := seam_forward hy hz hgy hgz
  have hb := seam_backward (seam_predecessor_dvd27 hw)
    (seam_predecessor_dvd27 hv) hBy hBz hey hez
  have hf' : 42949672960 ∣ z - y := by
    change y % 42949672960 = z % 42949672960 at hf
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hb' : 1594323 ∣ z - y := by
    change y % 1594323 = z % 1594323 at hb
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  exact (show Nat.Coprime 42949672960 1594323 by decide).mul_dvd_of_dvd_of_dvd hf' hb'






theorem stammering_replicate_comm (V : List Letter) (r : ℕ) :
    V ++ List.flatten (List.replicate r V) =
      List.flatten (List.replicate r V) ++ V := by
  induction r with
  | zero => simp
  | succ r ih =>
      simp only [List.replicate_succ, List.flatten_cons]
      rw [ih, List.append_assoc, ← List.append_assoc, ih, List.append_assoc]

/-- A prefix of a sufficiently long literal power of `V` is also a
prefix after one cyclic shift by `V`. -/
theorem stammering_prefix
    {V T : List Letter} {r : ℕ}
    (hT : List.IsPrefix T (List.flatten (List.replicate r V))) :
    List.IsPrefix T (V ++ T) := by
  have hcomm :
      V ++ List.flatten (List.replicate r V) =
        List.flatten (List.replicate r V) ++ V :=
    stammering_replicate_comm V r
  have hleft :
      List.IsPrefix T
        (V ++ List.flatten (List.replicate r V)) := by
    rw [hcomm]
    exact hT.trans
      (List.prefix_append (List.flatten (List.replicate r V)) V)
  have hright :
      List.IsPrefix (V ++ T)
        (V ++ List.flatten (List.replicate r V)) := by
    rcases hT with ⟨R, hR⟩
    refine ⟨R, ?_⟩
    calc
      (V ++ T) ++ R = V ++ (T ++ R) := List.append_assoc _ _ _
      _ = V ++ List.flatten (List.replicate r V) :=
        congrArg (fun W : List Letter => V ++ W) hR
  exact List.prefix_of_prefix_length_le hleft hright (by simp)

/-- The two stammering cuts both start the word `T`. -/
theorem stammering_successful_starts
    {U V T : List Letter} {y r : ℕ}
    (hy : Successful (U ++ V ++ T) y)
    (hT : List.IsPrefix T (List.flatten (List.replicate r V))) :
    Successful T (walk U y) ∧
      Successful T (walk (U ++ V) y) := by
  have hy' : Successful (U ++ (V ++ T)) y := by
    simpa only [List.append_assoc] using hy
  have hxiVT : Successful (V ++ T) (walk U y) :=
    successful_suffix hy'
  have hxiT : Successful T (walk U y) :=
    successful_prefix_of_isPrefix (stammering_prefix hT) hxiVT
  have hxjT : Successful T (walk (U ++ V) y) :=
    successful_suffix hy
  exact ⟨hxiT, hxjT⟩

/-- Base stammering spacing: the two cuts share the full successful
`T` cylinder. -/
theorem stammering_spacing
    {U V T : List Letter} {y r : ℕ}
    (hy : Successful (U ++ V ++ T) y)
    (hT : List.IsPrefix T (List.flatten (List.replicate r V))) :
    (2 : ℤ) ^ wordClock T * 10 ∣
      (walk (U ++ V) y : ℤ) - (walk U y : ℤ) := by
  obtain ⟨hxiT, hxjT⟩ := stammering_successful_starts hy hT
  have hm := successful_cylinder_modEq hxiT hxjT
  have hmz :
      Int.ModEq ((10 * 2 ^ wordClock T : ℕ) : ℤ)
        (walk U y : ℤ) (walk (U ++ V) y : ℤ) :=
    Int.natCast_modEq_iff.mpr hm
  simpa [mul_comm] using hmz.dvd

/-- Every guarded source has the same residue modulo `2^11`, even
when the two next letters differ. -/
theorem guard_mod_two_pow_eleven
    {a : Letter} {x : ℕ} (h : Guard a x) :
    x % 2048 = 809 := by
  rcases h with ⟨q, hq, _⟩
  cases a <;> norm_num [bitClock] at hq ⊢ <;> omega

/-- A common successful word plus one guard at each endpoint adds
eleven binary bits to the cylinder congruence. -/
theorem successful_guarded_cylinder_modEq
    {w : List Letter} {x y : ℕ} {a b : Letter}
    (hx : Successful w x) (hy : Successful w y)
    (hxa : Guard a (walk w x))
    (hyb : Guard b (walk w y)) :
    Nat.ModEq (2 ^ (wordClock w + 11)) x y := by
  have hend : Nat.ModEq 2048 (walk w x) (walk w y) := by
    change walk w x % 2048 = walk w y % 2048
    rw [guard_mod_two_pow_eleven hxa, guard_mod_two_pow_eleven hyb]
  have hm := Nat.ModEq.mul_left' (2 ^ wordClock w) hend
  rw [successful_word_equation hx, successful_word_equation hy] at hm
  have hcancel := Nat.ModEq.add_right_cancel' (wordNumerator w) hm
  have hcop : Nat.Coprime (2 ^ wordClock w * 2048) 3 := by
    exact ((show Nat.Coprime 2 3 by norm_num).pow_left _).mul_left
      (by norm_num)
  have hout := Nat.ModEq.cancel_left_of_coprime
    (hcop.pow_right (wordTernary w)) hcancel
  simpa [pow_add] using hout

/-- The affine numerator of every nonempty word is odd. -/
theorem wordNumerator_odd_of_ne_nil
    {V : List Letter} (hV : V ≠ []) :
    Odd (wordNumerator V) := by
  cases V with
  | nil => exact False.elim (hV rfl)
  | cons a V =>
      change Odd
        (3 ^ wordTernary V * offset a +
          2 ^ bitClock a * wordNumerator V)
      have hthree : Odd (3 ^ wordTernary V) :=
        (show Odd (3 : ℕ) by norm_num).pow
      have hoffset : Odd (offset a) := by
        cases a <;> norm_num [offset]
      have htwo : Even (2 ^ bitClock a) := by
        cases a <;> norm_num [bitClock]
      exact (hthree.mul hoffset).add_even
        (htwo.mul_right (wordNumerator V))

theorem stammeringGcd_dvd_wordNumerator (V : List Letter) :
    stammeringGcd V ∣ wordNumerator V := by
  exact Int.natCast_dvd_natCast.mp (by
    unfold stammeringGcd
    exact Int.gcd_dvd_right _ _)

/-- The bridge gcd is odd for a nonempty repeated word. -/
theorem stammeringGcd_coprime_two
    {V : List Letter} (hV : V ≠ []) :
    Nat.Coprime (stammeringGcd V) 2 := by
  exact Nat.coprime_two_right.mpr
    ((wordNumerator_odd_of_ne_nil hV).of_dvd_nat
      (stammeringGcd_dvd_wordNumerator V))

/-- The affine bridge identity makes the bridge gcd divide the gap;
the power of two multiplying the gap can be cancelled because the gcd
is odd. -/
theorem stammering_gcd_dvd_of_not_fixed
    {U V T : List Letter} {y : ℕ}
    (hy : Successful (U ++ V ++ T) y)
    (hfixed :
      stammeringDenominator V * (walk U y : ℤ) ≠
        (wordNumerator V : ℤ)) :
    (stammeringGcd V : ℤ) ∣
      (walk (U ++ V) y : ℤ) - (walk U y : ℤ) := by
  have hV : V ≠ [] := by
    intro h
    subst V
    apply hfixed
    simp [stammeringDenominator, wordClock, wordTernary, wordNumerator]
  have hy' : Successful (U ++ (V ++ T)) y := by
    simpa only [List.append_assoc] using hy
  have hxiVT : Successful (V ++ T) (walk U y) :=
    successful_suffix hy'
  have hxiV : Successful V (walk U y) :=
    successful_prefix hxiVT
  have heNat :
      2 ^ wordClock V * walk (U ++ V) y =
        3 ^ wordTernary V * walk U y + wordNumerator V := by
    simpa only [walk_append] using successful_word_equation hxiV
  have he :
      (2 : ℤ) ^ wordClock V * (walk (U ++ V) y : ℤ) =
        (3 : ℤ) ^ wordTernary V * (walk U y : ℤ) +
          (wordNumerator V : ℤ) := by
    exact_mod_cast heNat
  have hbridge :
      (2 : ℤ) ^ wordClock V *
          ((walk (U ++ V) y : ℤ) - (walk U y : ℤ)) =
        (wordNumerator V : ℤ) -
          stammeringDenominator V * (walk U y : ℤ) := by
    unfold stammeringDenominator
    calc
      (2 : ℤ) ^ wordClock V *
          ((walk (U ++ V) y : ℤ) - (walk U y : ℤ)) =
        (2 : ℤ) ^ wordClock V * (walk (U ++ V) y : ℤ) -
          (2 : ℤ) ^ wordClock V * (walk U y : ℤ) := by ring
      _ = ((3 : ℤ) ^ wordTernary V * (walk U y : ℤ) +
            (wordNumerator V : ℤ)) -
          (2 : ℤ) ^ wordClock V * (walk U y : ℤ) := by rw [he]
      _ = (wordNumerator V : ℤ) -
          ((2 : ℤ) ^ wordClock V - (3 : ℤ) ^ wordTernary V) *
            (walk U y : ℤ) := by ring
  have hgD :
      (stammeringGcd V : ℤ) ∣ stammeringDenominator V := by
    unfold stammeringGcd
    exact Int.gcd_dvd_left _ _
  have hgN :
      (stammeringGcd V : ℤ) ∣ (wordNumerator V : ℤ) := by
    unfold stammeringGcd
    exact Int.gcd_dvd_right _ _
  have hgProd :
      (stammeringGcd V : ℤ) ∣
        (2 : ℤ) ^ wordClock V *
          ((walk (U ++ V) y : ℤ) - (walk U y : ℤ)) := by
    rw [hbridge]
    exact Int.dvd_sub hgN (hgD.mul_right _)
  have hcopNat :
      Nat.Coprime (stammeringGcd V) (2 ^ wordClock V) :=
    (stammeringGcd_coprime_two hV).pow_right _
  have hcopCast :
      Int.gcd (stammeringGcd V : ℤ)
        (((2 ^ wordClock V : ℕ) : ℤ)) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hcopNat
  have hcop :
      Int.gcd (stammeringGcd V : ℤ)
        ((2 : ℤ) ^ wordClock V) = 1 := by
    simpa using hcopCast
  exact Int.dvd_of_dvd_mul_left_of_gcd_one
    (by simpa [mul_comm] using hgProd) hcop

/-- Combine a binary power, the native factor `5`, and the odd bridge
gcd. -/
theorem stammering_pow_lcm_dvd
    {V : List Letter} {e : ℕ} {z : ℤ}
    (hV : V ≠ [])
    (hpow : (2 : ℤ) ^ e ∣ z)
    (hfive : (5 : ℤ) ∣ z)
    (hg : (stammeringGcd V : ℤ) ∣ z) :
    (2 : ℤ) ^ e *
        ((Nat.lcm 5 (stammeringGcd V) : ℕ) : ℤ) ∣ z := by
  have hpowNat : 2 ^ e ∣ z.natAbs := by
    simpa using (Int.natAbs_dvd_natAbs.mpr hpow)
  have hfiveNat : 5 ∣ z.natAbs := by
    simpa using (Int.natAbs_dvd_natAbs.mpr hfive)
  have hgNat : stammeringGcd V ∣ z.natAbs := by
    simpa using (Int.natAbs_dvd_natAbs.mpr hg)
  have hlcmNat : Nat.lcm 5 (stammeringGcd V) ∣ z.natAbs :=
    Nat.lcm_dvd hfiveNat hgNat
  have hmulTwo : Nat.Coprime (5 * stammeringGcd V) 2 :=
    (show Nat.Coprime 5 2 by norm_num).mul_left
      (stammeringGcd_coprime_two hV)
  have hlcmTwo : Nat.Coprime (Nat.lcm 5 (stammeringGcd V)) 2 :=
    Nat.Coprime.of_dvd_left
      (Nat.lcm_dvd_mul 5 (stammeringGcd V)) hmulTwo
  have hcop :
      Nat.Coprime (2 ^ e) (Nat.lcm 5 (stammeringGcd V)) :=
    hlcmTwo.symm.pow_left e
  have hprod :
      2 ^ e * Nat.lcm 5 (stammeringGcd V) ∣ z.natAbs :=
    hcop.mul_dvd_of_dvd_of_dvd hpowNat hlcmNat
  have hcast :
      ((2 ^ e * Nat.lcm 5 (stammeringGcd V) : ℕ) : ℤ) ∣
        (z.natAbs : ℤ) :=
    Int.natCast_dvd_natCast.mpr hprod
  have hint :
      ((2 ^ e * Nat.lcm 5 (stammeringGcd V) : ℕ) : ℤ) ∣ z :=
    Int.dvd_natAbs.mp hcast
  simpa using hint

/-- Strongest general gcd refinement from the finite-word hypotheses
as stated: the native cylinder supplies one binary bit beyond
`wordClock T`, not eleven. -/
theorem stammering_spacing_gcd_finite
    {U V T : List Letter} {y r : ℕ}
    (hy : Successful (U ++ V ++ T) y)
    (hT : List.IsPrefix T (List.flatten (List.replicate r V))) :
    stammeringDenominator V * (walk U y : ℤ) =
        (wordNumerator V : ℤ) ∨
      (2 : ℤ) ^ (wordClock T + 1) *
          ((Nat.lcm 5 (stammeringGcd V) : ℕ) : ℤ) ∣
        (walk (U ++ V) y : ℤ) - (walk U y : ℤ) := by
  by_cases hfixed :
      stammeringDenominator V * (walk U y : ℤ) =
        (wordNumerator V : ℤ)
  · exact Or.inl hfixed
  · right
    have hV : V ≠ [] := by
      intro h
      subst V
      apply hfixed
      simp [stammeringDenominator, wordClock, wordTernary, wordNumerator]
    have hspacing := stammering_spacing hy hT
    have hpowBase :
        (2 : ℤ) ^ (wordClock T + 1) ∣
          (2 : ℤ) ^ wordClock T * 10 := by
      refine ⟨5, ?_⟩
      rw [pow_succ]
      ring
    have hpow :
        (2 : ℤ) ^ (wordClock T + 1) ∣
          (walk (U ++ V) y : ℤ) - (walk U y : ℤ) :=
      hpowBase.trans hspacing
    have hfiveBase :
        (5 : ℤ) ∣ (2 : ℤ) ^ wordClock T * 10 := by
      refine ⟨(2 : ℤ) ^ (wordClock T + 1), ?_⟩
      rw [pow_succ]
      ring
    have hfive :
        (5 : ℤ) ∣
          (walk (U ++ V) y : ℤ) - (walk U y : ℤ) :=
      hfiveBase.trans hspacing
    have hg := stammering_gcd_dvd_of_not_fixed hy hfixed
    exact stammering_pow_lcm_dvd hV hpow hfive hg

/-- Headline guarded-lap theorem. The two final guards are the exact
boundary data needed for the advertised extra eleven binary bits; the
next letters `a` and `b` need not agree. -/
theorem stammering_spacing_gcd
    {U V T : List Letter} {y r : ℕ} {a b : Letter}
    (hy : Successful (U ++ V ++ T) y)
    (hT : List.IsPrefix T (List.flatten (List.replicate r V)))
    (hxiGuard : Guard a (walk T (walk U y)))
    (hxjGuard : Guard b (walk T (walk (U ++ V) y))) :
    stammeringDenominator V * (walk U y : ℤ) =
        (wordNumerator V : ℤ) ∨
      (2 : ℤ) ^ (wordClock T + 11) *
          ((Nat.lcm 5 (stammeringGcd V) : ℕ) : ℤ) ∣
        (walk (U ++ V) y : ℤ) - (walk U y : ℤ) := by
  by_cases hfixed :
      stammeringDenominator V * (walk U y : ℤ) =
        (wordNumerator V : ℤ)
  · exact Or.inl hfixed
  · right
    have hV : V ≠ [] := by
      intro h
      subst V
      apply hfixed
      simp [stammeringDenominator, wordClock, wordTernary, wordNumerator]
    obtain ⟨hxiT, hxjT⟩ := stammering_successful_starts hy hT
    have hpowMod := successful_guarded_cylinder_modEq
      hxiT hxjT hxiGuard hxjGuard
    have hpowModZ :
        Int.ModEq (((2 ^ (wordClock T + 11) : ℕ) : ℤ))
          (walk U y : ℤ) (walk (U ++ V) y : ℤ) :=
      Int.natCast_modEq_iff.mpr hpowMod
    have hpow :
        (2 : ℤ) ^ (wordClock T + 11) ∣
          (walk (U ++ V) y : ℤ) - (walk U y : ℤ) := by
      simpa using hpowModZ.dvd
    have hspacing := stammering_spacing hy hT
    have hfiveBase :
        (5 : ℤ) ∣ (2 : ℤ) ^ wordClock T * 10 := by
      refine ⟨(2 : ℤ) ^ (wordClock T + 1), ?_⟩
      rw [pow_succ]
      ring
    have hfive :
        (5 : ℤ) ∣
          (walk (U ++ V) y : ℤ) - (walk U y : ℤ) :=
      hfiveBase.trans hspacing
    have hg := stammering_gcd_dvd_of_not_fixed hy hfixed
    exact stammering_pow_lcm_dvd hV hpow hfive hg


end StrictBoundedRuns

namespace StrictBoundedRuns.Christoffel






theorem floorA_step (u v i : ℕ) (hn : 0 < u + v) :
    floorA u v i ≤ floorA u v (i + 1) ∧
      floorA u v (i + 1) ≤ floorA u v i + 1 := by
  have hlo : floorA u v i ≤ floorA u v (i + 1) := by
    unfold floorA
    apply Nat.div_le_div_right
    rw [Nat.add_mul, one_mul]
    omega
  have hd := Nat.div_add_mod' (i * u) (u + v)
  have hm := Nat.mod_lt (i * u) hn
  have hlt : (i + 1) * u < (floorA u v i + 2) * (u + v) := by
    unfold floorA
    rw [Nat.add_mul i 1 u, one_mul,
      Nat.add_mul (i * u / (u + v)) 2 (u + v)]
    omega
  have hhi : floorA u v (i + 1) < floorA u v i + 2 :=
    (Nat.div_lt_iff_lt_mul hn).2 hlt
  exact ⟨hlo, by omega⟩

theorem floorDelta_zero_or_one (u v i : ℕ) (hn : 0 < u + v) :
    floorDelta u v i = 0 ∨ floorDelta u v i = 1 := by
  rcases floorA_step u v i hn with ⟨hlo, hhi⟩
  unfold floorDelta
  omega

theorem floorA_full (u v : ℕ) (hn : 0 < u + v) :
    floorA u v (u + v) = u := by
  exact Nat.mul_div_cancel_left u hn

theorem mechanicalPrefix_length (u v i : ℕ) :
    (mechanicalPrefix u v i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      change (mechanicalPrefix u v i ++ [mechanicalLetter u v i]).length =
        i + 1
      rw [List.length_append, ih]; rfl

theorem mechanicalWord_length (u v : ℕ) :
    (mechanicalWord u v).length = u + v :=
  mechanicalPrefix_length u v (u + v)

theorem a_ne_b : Letter.A ≠ Letter.B := by decide

theorem b_ne_a : Letter.B ≠ Letter.A := by decide

theorem count_partition (w : List Letter) :
    w.count Letter.A + w.count Letter.B = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases a with
      | A =>
          simp only [List.count_cons_self, List.count_cons_of_ne a_ne_b,
            List.length_cons]
          omega
      | B =>
          simp only [List.count_cons_self, List.count_cons_of_ne b_ne_a,
            List.length_cons]
          omega

theorem mechanicalPrefix_countA (u v i : ℕ) (hn : 0 < u + v) :
    (mechanicalPrefix u v i).count Letter.A = floorA u v i := by
  induction i with
  | zero => simp [mechanicalPrefix, floorA]
  | succ i ih =>
      rcases floorA_step u v i hn with ⟨hlo, hhi⟩
      change
        (mechanicalPrefix u v i ++ [mechanicalLetter u v i]).count Letter.A =
          floorA u v (i + 1)
      rw [List.count_append, ih]
      by_cases h : floorDelta u v i = 1
      · have he : floorA u v (i + 1) = floorA u v i + 1 := by
          unfold floorDelta at h
          omega
        rw [mechanicalLetter, if_pos h, List.count_singleton_self, he]
      · have he : floorA u v (i + 1) = floorA u v i := by
          unfold floorDelta at h
          omega
        have hc : ([Letter.B] : List Letter).count Letter.A = 0 := by decide
        rw [mechanicalLetter, if_neg h, hc, Nat.add_zero, he]

theorem mechanicalPrefix_counts (u v i : ℕ) (hn : 0 < u + v) :
    (mechanicalPrefix u v i).count Letter.A = floorA u v i ∧
      (mechanicalPrefix u v i).count Letter.B = i - floorA u v i := by
  have ha := mechanicalPrefix_countA u v i hn
  have hs := count_partition (mechanicalPrefix u v i)
  have hl := mechanicalPrefix_length u v i
  exact ⟨ha, by omega⟩

theorem mechanicalWord_counts (u v : ℕ) (hn : 0 < u + v) :
    (mechanicalWord u v).count Letter.A = u ∧
      (mechanicalWord u v).count Letter.B = v := by
  change (mechanicalPrefix u v (u + v)).count Letter.A = u ∧
    (mechanicalPrefix u v (u + v)).count Letter.B = v
  rcases mechanicalPrefix_counts u v (u + v) hn with ⟨ha, hb⟩
  rw [floorA_full u v hn] at ha hb
  exact ⟨ha, by omega⟩

/-- Both clocks depend only on the letter counts. -/
theorem clocks_counts (w : List Letter) :
    wordClock w = 11 * w.count Letter.A + 16 * w.count Letter.B ∧
      wordTernary w = 7 * w.count Letter.A + 10 * w.count Letter.B := by
  induction w with
  | nil => constructor <;> rfl
  | cons a w ih =>
      rcases ih with ⟨hk, hp⟩
      cases a with
      | A =>
          simp only [wordClock, wordTernary, bitClock, ternaryClock,
            List.count_cons_self, List.count_cons_of_ne a_ne_b]
          constructor <;> omega
      | B =>
          simp only [wordClock, wordTernary, bitClock, ternaryClock,
            List.count_cons_self, List.count_cons_of_ne b_ne_a]
          constructor <;> omega

theorem mechanicalPrefix_clocks (u v i : ℕ) (hn : 0 < u + v) :
    wordClock (mechanicalPrefix u v i) =
      11 * floorA u v i + 16 * (i - floorA u v i) ∧
    wordTernary (mechanicalPrefix u v i) =
      7 * floorA u v i + 10 * (i - floorA u v i) := by
  rcases mechanicalPrefix_counts u v i hn with ⟨ha, hb⟩
  rcases clocks_counts (mechanicalPrefix u v i) with ⟨hk, hp⟩
  rw [ha, hb] at hk hp
  exact ⟨hk, hp⟩

theorem mechanicalWord_clocks (u v : ℕ) (hn : 0 < u + v) :
    wordClock (mechanicalWord u v) = 11 * u + 16 * v ∧
      wordTernary (mechanicalWord u v) = 7 * u + 10 * v := by
  rcases mechanicalWord_counts u v hn with ⟨ha, hb⟩
  rcases clocks_counts (mechanicalWord u v) with ⟨hk, hp⟩
  rw [ha, hb] at hk hp
  exact ⟨hk, hp⟩

theorem ternary_append (x y : List Letter) :
    wordTernary (x ++ y) = wordTernary x + wordTernary y := by
  induction x with
  | nil => simp [wordTernary]
  | cons a x ih =>
      simp only [List.cons_append, wordTernary, ih]
      omega

/-- Chronological composition: x is traversed before y. -/
theorem numerator_append (x y : List Letter) :
    wordNumerator (x ++ y) =
      3 ^ wordTernary y * wordNumerator x +
        2 ^ wordClock x * wordNumerator y := by
  induction x with
  | nil => simp [wordNumerator, wordClock]
  | cons a x ih =>
      simp only [List.cons_append, wordNumerator, ternary_append, wordClock,
        ih, pow_add]
      ring

theorem numerator_snoc (w : List Letter) (a : Letter) :
    wordNumerator (w ++ [a]) =
      3 ^ ternaryClock a * wordNumerator w +
        2 ^ wordClock w * offset a := by
  rw [numerator_append]
  simp [wordNumerator, wordTernary]


theorem mechanicalPrefix_numerator (u v i : ℕ) (hn : 0 < u + v) :
    wordNumerator (mechanicalPrefix u v i) = floorNumerator u v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      change wordNumerator (mechanicalPrefix u v i ++ [mechanicalLetter u v i]) =
        3 ^ ternaryClock (mechanicalLetter u v i) * floorNumerator u v i +
          2 ^ (11 * floorA u v i + 16 * (i - floorA u v i)) *
            offset (mechanicalLetter u v i)
      rw [numerator_snoc, ih, (mechanicalPrefix_clocks u v i hn).1]

theorem mechanicalWord_numerator (u v : ℕ) (hn : 0 < u + v) :
    wordNumerator (mechanicalWord u v) = floorNumerator u v (u + v) :=
  mechanicalPrefix_numerator u v (u + v) hn

/-- Common affine offset normalization. -/
theorem offset_normalization (a : Letter) :
    81 * offset a = 7 * 3 ^ ternaryClock a := by
  cases a <;> norm_num [offset, ternaryClock]

/-- A subtraction-free rotation identity for later divisibility proofs. -/
theorem numerator_rotation_transport (x y : List Letter) :
    2 ^ wordClock x * wordNumerator (y ++ x) +
        3 ^ wordTernary (x ++ y) * wordNumerator x =
      3 ^ wordTernary x * wordNumerator (x ++ y) +
        2 ^ wordClock (x ++ y) * wordNumerator x := by
  simp only [numerator_append, ternary_append, wordClock_append, pow_add]
  ring

/-- BA has the larger numerator, with the exact S-unit difference.
Parentheses make the prefix and suffix clocks explicit. -/
theorem numerator_adjacent_swap (x y : List Letter) :
    wordNumerator ((x ++ [Letter.B, Letter.A]) ++ y) =
      wordNumerator ((x ++ [Letter.A, Letter.B]) ++ y) +
        35 * 2 ^ (wordClock x + 11) * 3 ^ (wordTernary y + 3) := by
  simp only [numerator_append, wordClock_append, pow_add]
  norm_num [wordNumerator, wordClock, wordTernary, bitClock, ternaryClock, offset]
  ring

end StrictBoundedRuns.Christoffel

namespace StrictBoundedRuns.Christoffel


theorem clock_denominator_coprime (K P : ℕ)
    (hK : 0 < K) (hP : 0 < P) (hlt : (3 : ℕ) ^ P < 2 ^ K) :
    Nat.Coprime (2 ^ K - 3 ^ P) 2 ∧
      Nat.Coprime (2 ^ K - 3 ^ P) 3 := by
  have h23 : Nat.Coprime (2 ^ K) (3 ^ P) :=
    Nat.Coprime.pow K P (by decide : Nat.Coprime 2 3)
  have h2 : Nat.Coprime (2 ^ K - 3 ^ P) (2 ^ K) :=
    (Nat.coprime_self_sub_left hlt.le).2 h23.symm
  have h3 : Nat.Coprime (2 ^ K - 3 ^ P) (3 ^ P) :=
    (Nat.coprime_sub_self_left hlt.le).2 h23
  exact ⟨(Nat.coprime_pow_right_iff hK _ _).1 h2,
    (Nat.coprime_pow_right_iff hP _ _).1 h3⟩

theorem cycleDenominator_rotation (x y : List Letter) :
    cycleDenominator (x ++ y) = cycleDenominator (y ++ x) := by
  simp only [cycleDenominator, wordClock_append, ternary_append, Nat.add_comm]

/-- Transport a common divisor through a rotation.  Only the binary
factor needs to be cancelled in this direction. -/
theorem dvd_numerator_rotation {x y : List Letter} {g : ℕ}
    (hle : (3 : ℕ) ^ wordTernary (x ++ y) ≤ 2 ^ wordClock (x ++ y))
    (hc : Nat.Coprime g 2)
    (hD : g ∣ cycleDenominator (x ++ y))
    (hN : g ∣ wordNumerator (x ++ y)) :
    g ∣ wordNumerator (y ++ x) := by
  have hs : (2 : ℕ) ^ wordClock (x ++ y) =
      3 ^ wordTernary (x ++ y) + cycleDenominator (x ++ y) := by
    unfold cycleDenominator
    omega
  have ht := numerator_rotation_transport x y
  rw [hs, add_mul] at ht
  have he : (2 : ℕ) ^ wordClock x * wordNumerator (y ++ x) =
      3 ^ wordTernary x * wordNumerator (x ++ y) +
        cycleDenominator (x ++ y) * wordNumerator x := by
    omega
  have hd : g ∣ (2 : ℕ) ^ wordClock x * wordNumerator (y ++ x) := by
    rw [he]
    exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd hN _)
      (Nat.dvd_mul_right_of_dvd hD _)
  exact (hc.pow_right (wordClock x)).dvd_of_dvd_mul_left hd

theorem gcd_numerator_rotation (x y : List Letter)
    (hK : 0 < wordClock (x ++ y)) (hP : 0 < wordTernary (x ++ y))
    (hlt : (3 : ℕ) ^ wordTernary (x ++ y) < 2 ^ wordClock (x ++ y)) :
    Nat.gcd (cycleDenominator (x ++ y)) (wordNumerator (x ++ y)) =
      Nat.gcd (cycleDenominator (x ++ y)) (wordNumerator (y ++ x)) := by
  let D := cycleDenominator (x ++ y)
  let g₁ := Nat.gcd D (wordNumerator (x ++ y))
  let g₂ := Nat.gcd D (wordNumerator (y ++ x))
  change g₁ = g₂
  have hDrot := cycleDenominator_rotation x y
  have hc : Nat.Coprime D 2 :=
    (clock_denominator_coprime (wordClock (x ++ y))
      (wordTernary (x ++ y)) hK hP hlt).1
  have hd₁ : g₁ ∣ D := Nat.gcd_dvd_left _ _
  have hd₂ : g₂ ∣ D := Nat.gcd_dvd_left _ _
  have hn₁ : g₁ ∣ wordNumerator (x ++ y) := Nat.gcd_dvd_right _ _
  have hn₂ : g₂ ∣ wordNumerator (y ++ x) := Nat.gcd_dvd_right _ _
  have hc₁ : Nat.Coprime g₁ 2 := Nat.Coprime.of_dvd_left hd₁ hc
  have hc₂ : Nat.Coprime g₂ 2 := Nat.Coprime.of_dvd_left hd₂ hc
  have hlt' : (3 : ℕ) ^ wordTernary (y ++ x) < 2 ^ wordClock (y ++ x) := by
    simpa only [wordClock_append, ternary_append, Nat.add_comm] using hlt
  have hd₂' : g₂ ∣ cycleDenominator (y ++ x) := by
    rw [← hDrot]
    exact hd₂
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd hd₁
      (dvd_numerator_rotation (x := x) (y := y) hlt.le hc₁ hd₁ hn₁)
  · exact Nat.dvd_gcd hd₂
      (dvd_numerator_rotation (x := y) (y := x) hlt'.le hc₂ hd₂' hn₂)


theorem letterSegment_append (f : ℕ → Letter) (a p q : ℕ) :
    letterSegment f a (p + q) =
      letterSegment f a p ++ letterSegment f (a + p) q := by
  induction q with
  | zero => simp [letterSegment]
  | succ q ih =>
      rw [Nat.add_succ]
      change (letterSegment f a (p + q) ++ [f (a + (p + q))]) =
        letterSegment f a p ++ (letterSegment f (a + p) q ++ [f (a + p + q)])
      rw [ih, List.append_assoc, Nat.add_assoc a p q]

theorem letterSegment_congr (f g : ℕ → Letter) (a b l : ℕ)
    (h : ∀ i < l, f (a + i) = g (b + i)) :
    letterSegment f a l = letterSegment g b l := by
  induction l with
  | zero => rfl
  | succ l ih =>
      change letterSegment f a l ++ [f (a + l)] =
        letterSegment g b l ++ [g (b + l)]
      rw [ih (fun i hi => h i (by omega)), h l (by omega)]

theorem mechanicalPrefix_as_segment (u v i : ℕ) :
    mechanicalPrefix u v i = letterSegment (mechanicalLetter u v) 0 i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      simp only [mechanicalPrefix, letterSegment, zero_add, ih]

theorem letterSegment_pair (f : ℕ → Letter) (a n k : ℕ)
    (hk : k + 2 ≤ n) :
    letterSegment f a n =
      (letterSegment f a k ++ [f (a + k), f (a + (k + 1))]) ++
        letterSegment f (a + (k + 2)) (n - (k + 2)) := by
  have h := letterSegment_append f a (k + 2) (n - (k + 2))
  have he : k + 2 + (n - (k + 2)) = n := by omega
  rw [he] at h
  have hp : letterSegment f a (k + 2) =
      letterSegment f a k ++ [f (a + k), f (a + (k + 1))] := by
    change (letterSegment f a k ++ [f (a + k)]) ++ [f (a + (k + 1))] =
      letterSegment f a k ++ [f (a + k), f (a + (k + 1))]
    exact List.append_assoc (letterSegment f a k) [f (a + k)] [f (a + (k + 1))]
  rw [hp] at h
  exact h

theorem letterSegment_periodic_rotation (f : ℕ → Letter) (n t : ℕ)
    (ht : t ≤ n) (hper : ∀ i, f (n + i) = f i) :
    letterSegment f 0 n = letterSegment f 0 t ++ letterSegment f t (n - t) ∧
      letterSegment f t n = letterSegment f t (n - t) ++ letterSegment f 0 t := by
  have hs : t + (n - t) = n := by omega
  have hs' : (n - t) + t = n := by omega
  have h₁ := letterSegment_append f 0 t (n - t)
  rw [hs, zero_add] at h₁
  have h₂ := letterSegment_append f t (n - t) t
  rw [hs', hs] at h₂
  have h₃ : letterSegment f n t = letterSegment f 0 t := by
    apply letterSegment_congr
    intro i _
    simpa only [zero_add] using hper i
  rw [h₃] at h₂
  exact ⟨h₁, h₂⟩

theorem floorA_period_plus (u v i : ℕ) (hn : 0 < u + v) :
    floorA u v (u + v + i) = floorA u v i + u := by
  unfold floorA
  rw [show (u + v + i) * u = i * u + (u + v) * u by ring,
    Nat.add_mul_div_left _ _ hn]

theorem mechanicalLetter_period_plus (u v i : ℕ) (hn : 0 < u + v) :
    mechanicalLetter u v (u + v + i) = mechanicalLetter u v i := by
  have h₀ := floorA_period_plus u v i hn
  have h₁ := floorA_period_plus u v (i + 1) hn
  rw [← Nat.add_assoc (u + v) i 1] at h₁
  have hd : floorDelta u v (u + v + i) = floorDelta u v i := by
    unfold floorDelta
    rw [h₀, h₁]
    omega
  unfold mechanicalLetter
  rw [hd]

/-- Translating by a modular inverse of u adds one to the intercept. -/
theorem floorA_shift_of_mod (u v t i : ℕ) (hn : 0 < u + v)
    (ht : (t * u) % (u + v) = 1) :
    floorA u v (t + i) = floorA u v t + (i * u + 1) / (u + v) := by
  have h := Nat.div_add_mod (t * u) (u + v)
  rw [ht] at h
  have he : (t + i) * u =
      (i * u + 1) + (u + v) * ((t * u) / (u + v)) := by
    rw [Nat.add_mul]
    omega
  unfold floorA
  rw [he, Nat.add_mul_div_left _ _ hn]
  omega

/-- Increasing the intercept by one changes the floor precisely at the
residue immediately below the next multiple of the denominator. -/
theorem floorA_bumped (u v i : ℕ) (hn : 1 < u + v) :
    (i * u + 1) / (u + v) =
      floorA u v i + (if (i * u) % (u + v) = u + v - 1 then 1 else 0) := by
  have hp : 0 < u + v := by omega
  have hm := Nat.mod_lt (i * u) hp
  have he : u + v ≤ (i * u) % (u + v) + 1 ↔
      (i * u) % (u + v) = u + v - 1 := by omega
  rw [Nat.add_div hp, Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn,
    Nat.add_zero]
  simp only [he, floorA]

/-- Coprimality makes the exceptional interior cut unique. -/
theorem breakpoint_mod_iff (u v j i : ℕ)
    (hc : Nat.Coprime u (u + v)) (hj₀ : 0 < j) (hj : j < u + v)
    (hjm : (j * u) % (u + v) = u + v - 1) (hi : i ≤ u + v) :
    (i * u) % (u + v) = u + v - 1 ↔ i = j := by
  constructor
  · intro h
    have hmod : Nat.ModEq (u + v) (i * u) (j * u) :=
      h.trans hjm.symm
    have hcancel := Nat.ModEq.cancel_right_of_coprime hc.symm.gcd_eq_one hmod
    change i % (u + v) = j % (u + v) at hcancel
    rw [Nat.mod_eq_of_lt hj] at hcancel
    by_cases hilt : i < u + v
    · rw [Nat.mod_eq_of_lt hilt] at hcancel
      exact hcancel
    · have hie : i = u + v := by omega
      rw [hie, Nat.mod_self] at hcancel
      omega
  · rintro rfl
    exact hjm

/-- The two letters on either side of the exceptional cut exchange.
At all other positions the translated letter is unchanged. -/
theorem mechanical_breakpoint_letters (u v t j i : ℕ)
    (hn : 0 < u + v) (hi : i < u + v)
    (hF : ∀ s ≤ u + v, floorA u v (t + s) =
      floorA u v t + floorA u v s + (if s = j then 1 else 0)) :
    (mechanicalLetter u v i, mechanicalLetter u v (t + i)) =
      if i + 1 = j then (Letter.B, Letter.A)
      else if i = j then (Letter.A, Letter.B)
      else (mechanicalLetter u v i, mechanicalLetter u v i) := by
  have h₀ := hF i hi.le
  have h₁ := hF (i + 1) (by omega)
  rw [← Nat.add_assoc t i 1] at h₁
  rcases floorA_step u v i hn with ⟨hl, hh⟩
  rcases floorA_step u v (t + i) hn with ⟨hl', hh'⟩
  by_cases hprev : i + 1 = j
  · have hcur : i ≠ j := by omega
    rw [if_neg hcur] at h₀
    rw [if_pos hprev] at h₁
    have hd₀ : floorDelta u v i = 0 := by
      unfold floorDelta
      omega
    have hd₁ : floorDelta u v (t + i) = 1 := by
      unfold floorDelta
      omega
    rw [if_pos hprev]
    simp [mechanicalLetter, hd₀, hd₁]
  · by_cases hcur : i = j
    · rw [if_pos hcur] at h₀
      rw [if_neg hprev] at h₁
      have hd₀ : floorDelta u v i = 1 := by
        unfold floorDelta
        omega
      have hd₁ : floorDelta u v (t + i) = 0 := by
        unfold floorDelta
        omega
      rw [if_neg hprev, if_pos hcur]
      simp [mechanicalLetter, hd₀, hd₁]
    · rw [if_neg hcur] at h₀
      rw [if_neg hprev] at h₁
      have hd : floorDelta u v (t + i) = floorDelta u v i := by
        unfold floorDelta
        omega
      rw [if_neg hprev, if_neg hcur]
      simp only [mechanicalLetter, hd]

/-- In the lower-floor convention, raising the intercept by one swaps
BA to AB; the inverse rotation swaps AB to BA.  The split witnesses
give the rotation as y ++ x rather than introducing a new rotation
convention. -/
theorem mechanicalWord_one_breakpoint_rotation (u v : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hc : Nat.Coprime u v) :
    ∃ x y l r : List Letter,
      mechanicalWord u v = x ++ y ∧
      mechanicalWord u v = (l ++ [Letter.B, Letter.A]) ++ r ∧
      y ++ x = (l ++ [Letter.A, Letter.B]) ++ r := by
  have hn : 1 < u + v := by omega
  have hp : 0 < u + v := by omega
  have hcop : Nat.Coprime u (u + v) :=
    Nat.coprime_self_add_right.mpr hc
  obtain ⟨t, ht, htm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hn
  obtain ⟨j, hj, hjm⟩ := Nat.exists_mul_mod_eq_of_coprime (u + v - 1)
    hcop (by omega : u + v ≠ 0)
  have ht' : (t * u) % (u + v) = 1 := by
    rw [Nat.mul_comm t u, htm]
  have hj' : (j * u) % (u + v) = u + v - 1 := by
    rw [Nat.mul_comm j u, hjm, Nat.mod_eq_of_lt (by omega : u + v - 1 < u + v)]
  have hj₀ : 0 < j := by
    by_contra h
    have he : j = 0 := by omega
    have hz : (j * u) % (u + v) = 0 := by simp [he]
    omega
  have hF (i : ℕ) (hi : i ≤ u + v) :
      floorA u v (t + i) =
        floorA u v t + floorA u v i + (if i = j then 1 else 0) := by
    rw [floorA_shift_of_mod u v t i hp ht', floorA_bumped u v i hn]
    simp only [breakpoint_mod_iff u v j i hcop hj₀ hj hj' hi, Nat.add_assoc]
  let f : ℕ → Letter := mechanicalLetter u v
  let k : ℕ := j - 1
  have hk : k + 1 = j := by dsimp [k]; omega
  have hkn : k + 2 ≤ u + v := by omega
  have hrel (i : ℕ) (hi : i < u + v) :
      (f i, f (t + i)) =
        if i + 1 = j then (Letter.B, Letter.A)
        else if i = j then (Letter.A, Letter.B)
        else (f i, f i) :=
    mechanical_breakpoint_letters u v t j i hp hi hF
  have ha := hrel k (by omega)
  rw [if_pos hk] at ha
  have hb := hrel (k + 1) (by omega)
  rw [if_neg (show k + 1 + 1 ≠ j by omega), if_pos hk] at hb
  have hb₀ : f k = Letter.B := congrArg Prod.fst ha
  have ha₁ : f (k + 1) = Letter.A := congrArg Prod.fst hb
  have ht₀ : f (t + k) = Letter.A := congrArg Prod.snd ha
  have ht₁ : f (t + (k + 1)) = Letter.B := congrArg Prod.snd hb
  have hpre : letterSegment f t k = letterSegment f 0 k := by
    apply letterSegment_congr
    intro i hi
    have he := hrel i (by omega)
    rw [if_neg (show i + 1 ≠ j by omega), if_neg (show i ≠ j by omega)] at he
    have hs : f (t + i) = f i := congrArg Prod.snd he
    simpa only [zero_add] using hs
  have hpost : letterSegment f (t + (k + 2)) (u + v - (k + 2)) =
      letterSegment f (k + 2) (u + v - (k + 2)) := by
    apply letterSegment_congr
    intro i hi
    have he := hrel (k + 2 + i) (by omega)
    rw [if_neg (show k + 2 + i + 1 ≠ j by omega),
      if_neg (show k + 2 + i ≠ j by omega)] at he
    have hs : f (t + (k + 2 + i)) = f (k + 2 + i) := congrArg Prod.snd he
    simpa only [Nat.add_assoc] using hs
  have hbase := letterSegment_pair f 0 (u + v) k hkn
  simp only [zero_add] at hbase
  rw [hb₀, ha₁] at hbase
  have hshift := letterSegment_pair f t (u + v) k hkn
  rw [hpre, ht₀, ht₁, hpost] at hshift
  have hper (i : ℕ) : f (u + v + i) = f i :=
    mechanicalLetter_period_plus u v i hp
  have hrot := letterSegment_periodic_rotation f (u + v) t ht.le hper
  refine ⟨letterSegment f 0 t, letterSegment f t (u + v - t),
    letterSegment f 0 k, letterSegment f (k + 2) (u + v - (k + 2)), ?_, ?_, ?_⟩
  · unfold mechanicalWord
    rw [mechanicalPrefix_as_segment]
    exact hrot.1
  · unfold mechanicalWord
    rw [mechanicalPrefix_as_segment]
    exact hbase
  · exact hrot.2.symm.trans hshift

/-- Full gcd bound, including multiplicities of the primes 5 and 7.
The contracting hypothesis is necessary for the natural subtraction. -/
theorem christoffel_gcd_dvd_35 (u v : ℕ)
    (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v)) :
    Nat.gcd (2 ^ (11 * u + 16 * v) - 3 ^ (7 * u + 10 * v))
      (wordNumerator (mechanicalWord u v)) ∣ 35 := by
  by_cases hu : u = 0
  · subst u
    have hv : v = 1 := (Nat.coprime_zero_left v).1 hc
    subst v
    change Nat.gcd 6487 5103 ∣ 35
    decide
  by_cases hv : v = 0
  · subst v
    have hu' : u = 1 := (Nat.coprime_zero_right u).1 hc
    subst u
    norm_num at hlt
  have hu' : 0 < u := by omega
  have hv' : 0 < v := by omega
  have hn : 0 < u + v := by omega
  rcases mechanicalWord_clocks u v hn with ⟨hk, hp⟩
  have hK : 0 < wordClock (mechanicalWord u v) := by omega
  have hP : 0 < wordTernary (mechanicalWord u v) := by omega
  have hltw : (3 : ℕ) ^ wordTernary (mechanicalWord u v) <
      2 ^ wordClock (mechanicalWord u v) := by
    rw [hk, hp]
    exact hlt
  obtain ⟨x, y, l, r, hxy, hw, hrot⟩ :=
    mechanicalWord_one_breakpoint_rotation u v hu' hv' hc
  have hKxy : 0 < wordClock (x ++ y) := by rw [← hxy]; exact hK
  have hPxy : 0 < wordTernary (x ++ y) := by rw [← hxy]; exact hP
  have hltxy : (3 : ℕ) ^ wordTernary (x ++ y) < 2 ^ wordClock (x ++ y) := by
    rw [← hxy]
    exact hltw
  have hG := gcd_numerator_rotation x y hKxy hPxy hltxy
  rw [← hxy] at hG
  let G := Nat.gcd (cycleDenominator (mechanicalWord u v))
    (wordNumerator (mechanicalWord u v))
  have hd : G ∣ cycleDenominator (mechanicalWord u v) := Nat.gcd_dvd_left _ _
  have hN₁ : G ∣ wordNumerator ((l ++ [Letter.B, Letter.A]) ++ r) := by
    rw [← hw]
    exact Nat.gcd_dvd_right _ _
  have hN₂ : G ∣ wordNumerator ((l ++ [Letter.A, Letter.B]) ++ r) := by
    rw [← hrot]
    have h := Nat.gcd_dvd_right (cycleDenominator (mechanicalWord u v))
      (wordNumerator (y ++ x))
    rw [← hG] at h
    exact h
  rw [numerator_adjacent_swap] at hN₁
  have hprod : G ∣ 35 * 2 ^ (wordClock l + 11) * 3 ^ (wordTernary r + 3) :=
    (Nat.dvd_add_iff_right hN₂).2 hN₁
  have hcop := clock_denominator_coprime (wordClock (mechanicalWord u v))
    (wordTernary (mechanicalWord u v)) hK hP hltw
  have h₂ : Nat.Coprime G 2 := Nat.Coprime.of_dvd_left hd hcop.1
  have h₃ : Nat.Coprime G 3 := Nat.Coprime.of_dvd_left hd hcop.2
  have hg : G ∣ 35 :=
    (h₂.pow_right (wordClock l + 11)).dvd_of_dvd_mul_right
      ((h₃.pow_right (wordTernary r + 3)).dvd_of_dvd_mul_right hprod)
  simpa only [G, cycleDenominator, hk, hp] using hg

end StrictBoundedRuns.Christoffel

namespace StrictBoundedRuns.Christoffel

theorem christoffel_row_fixed_mod35 (a : Letter) :
    Nat.ModEq 35 (offset a + 14 * 3 ^ ternaryClock a)
      (14 * 2 ^ bitClock a) := by
  cases a <;> norm_num [Nat.ModEq, offset, ternaryClock, bitClock]

theorem christoffel_word_fixed_mod35 (w : List Letter) :
    Nat.ModEq 35 (wordNumerator w + 14 * 3 ^ wordTernary w)
      (14 * 2 ^ wordClock w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      simp only [wordNumerator, wordTernary, wordClock, pow_add]
      have h₁ := Nat.ModEq.add_right (2 ^ bitClock a * wordNumerator w)
        (Nat.ModEq.mul_left (3 ^ wordTernary w) (christoffel_row_fixed_mod35 a))
      rw [show 3 ^ wordTernary w * (14 * 2 ^ bitClock a) +
          2 ^ bitClock a * wordNumerator w =
          2 ^ bitClock a * (wordNumerator w + 14 * 3 ^ wordTernary w) by ring] at h₁
      rw [show 3 ^ wordTernary w * offset a + 2 ^ bitClock a * wordNumerator w +
          14 * (3 ^ ternaryClock a * 3 ^ wordTernary w) =
          3 ^ wordTernary w * (offset a + 14 * 3 ^ ternaryClock a) +
            2 ^ bitClock a * wordNumerator w by ring,
        show (14 : ℕ) * (2 ^ bitClock a * 2 ^ wordClock w) =
          2 ^ bitClock a * (14 * 2 ^ wordClock w) by ring]
      exact h₁.trans (Nat.ModEq.mul_left (2 ^ bitClock a) ih)

theorem christoffel_gcd35_dvd_numerator (w : List Letter)
    (hle : (3 : ℕ) ^ wordTernary w ≤ 2 ^ wordClock w) :
    Nat.gcd (cycleDenominator w) 35 ∣ wordNumerator w := by
  let g := Nat.gcd (cycleDenominator w) 35
  have h₁ : Nat.ModEq g (wordNumerator w + 14 * 3 ^ wordTernary w)
      (14 * 2 ^ wordClock w) :=
    Nat.ModEq.of_dvd (Nat.gcd_dvd_right (cycleDenominator w) 35)
      (christoffel_word_fixed_mod35 w)
  have h₂ : Nat.ModEq g (2 ^ wordClock w) (3 ^ wordTernary w) :=
    Nat.ModEq.of_dvd (Nat.gcd_dvd_left (cycleDenominator w) 35)
      (Nat.modEq_sub hle)
  have h₃ : Nat.ModEq g (wordNumerator w + 14 * 3 ^ wordTernary w)
      (0 + 14 * 3 ^ wordTernary w) := by
    simpa only [zero_add] using h₁.trans (Nat.ModEq.mul_left 14 h₂)
  exact Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.add_right_cancel' (14 * 3 ^ wordTernary w) h₃)

theorem christoffel_gcd_eq (u v : ℕ) (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v)) :
    Nat.gcd (2 ^ (11 * u + 16 * v) - 3 ^ (7 * u + 10 * v))
      (wordNumerator (mechanicalWord u v)) =
    Nat.gcd (2 ^ (11 * u + 16 * v) - 3 ^ (7 * u + 10 * v)) 35 := by
  have hn : 0 < u + v := by
    by_contra h
    have hu : u = 0 := by omega
    have hv : v = 0 := by omega
    subst u
    subst v
    norm_num at hlt
  rcases mechanicalWord_clocks u v hn with ⟨hk, hp⟩
  have hle : (3 : ℕ) ^ wordTernary (mechanicalWord u v) ≤
      2 ^ wordClock (mechanicalWord u v) := by
    rw [hk, hp]
    exact hlt.le
  have hd := christoffel_gcd35_dvd_numerator (mechanicalWord u v) hle
  rw [cycleDenominator, hk, hp] at hd
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (christoffel_gcd_dvd_35 u v hc hlt)
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd

end StrictBoundedRuns.Christoffel

namespace StrictBoundedRuns.Christoffel





theorem phaseClock_units (u v : ℕ) (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v)) :
    IsUnit (2 : ZMod (phaseClockD u v)) ∧
      IsUnit (3 : ZMod (phaseClockD u v)) := by
  have hn : 0 < u + v := by
    by_cases hu : u = 0
    · subst u
      have hv : v = 1 := (Nat.coprime_zero_left v).1 hc
      omega
    · omega
  have h := clock_denominator_coprime (11 * u + 16 * v)
    (7 * u + 10 * v) (by omega) (by omega) hlt
  exact ⟨(ZMod.isUnit_iff_coprime 2 (phaseClockD u v)).2 h.1.symm,
    (ZMod.isUnit_iff_coprime 3 (phaseClockD u v)).2 h.2.symm⟩

theorem phaseClock_powers_eq (u v : ℕ)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v)) :
    (2 : ZMod (phaseClockD u v)) ^ (11 * u + 16 * v) =
      (3 : ZMod (phaseClockD u v)) ^ (7 * u + 10 * v) := by
  have h : (2 : ℕ) ^ (11 * u + 16 * v) =
      3 ^ (7 * u + 10 * v) + phaseClockD u v := by
    unfold phaseClockD
    omega
  have hz := congrArg (fun x : ℕ => (x : ZMod (phaseClockD u v))) h
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
    ZMod.natCast_self, add_zero] using hz

theorem phaseClock_ratio_mul (D k p : ℕ) (h3 : IsUnit (3 : ZMod D)) :
    (3 : ZMod D) ^ p * ((2 : ZMod D) ^ k * ((3 : ZMod D) ^ p)⁻¹) =
      (2 : ZMod D) ^ k := by
  calc
    _ = (2 : ZMod D) ^ k * ((3 : ZMod D) ^ p * ((3 : ZMod D) ^ p)⁻¹) := by
      ac_rfl
    _ = _ := by rw [ZMod.mul_inv_of_unit _ (h3.pow p), mul_one]

theorem phaseClock_product (u v : ℕ) (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v)) :
    phaseClockX (phaseClockD u v) ^ u * phaseClockY (phaseClockD u v) ^ v = 1 := by
  let D := phaseClockD u v
  have h3 : IsUnit (3 : ZMod D) := (phaseClock_units u v hc hlt).2
  have hX : (3 : ZMod D) ^ 7 * phaseClockX D = 2 ^ 11 :=
    phaseClock_ratio_mul D 11 7 h3
  have hY : (3 : ZMod D) ^ 10 * phaseClockY D = 2 ^ 16 :=
    phaseClock_ratio_mul D 16 10 h3
  change phaseClockX D ^ u * phaseClockY D ^ v = 1
  apply (h3.pow (7 * u + 10 * v)).mul_left_cancel
  calc
    (3 : ZMod D) ^ (7 * u + 10 * v) *
        (phaseClockX D ^ u * phaseClockY D ^ v) =
        ((3 : ZMod D) ^ 7 * phaseClockX D) ^ u *
          ((3 : ZMod D) ^ 10 * phaseClockY D) ^ v := by
      simp only [pow_add, pow_mul, mul_pow]
      ac_rfl
    _ = (2 : ZMod D) ^ (11 * u + 16 * v) := by
      simp only [hX, hY, pow_add, pow_mul]
    _ = (3 : ZMod D) ^ (7 * u + 10 * v) :=
      phaseClock_powers_eq u v hlt
    _ = (3 : ZMod D) ^ (7 * u + 10 * v) * 1 := by rw [mul_one]

theorem phaseClock_bezout_pows {M : Type*} [CommMonoid M]
    (X Y : M) (u v a b : ℕ) (hXY : X ^ u * Y ^ v = 1)
    (hab : u * b = v * a + 1) :
    X * (X ^ a * Y ^ b) ^ v = 1 ∧ Y = (X ^ a * Y ^ b) ^ u := by
  have hv : a * v + 1 = u * b := by
    rw [Nat.mul_comm a v]
    exact hab.symm
  have hu : b * u = v * a + 1 := by
    rw [Nat.mul_comm b u]
    exact hab
  constructor
  · calc
      X * (X ^ a * Y ^ b) ^ v = X ^ (a * v + 1) * Y ^ (b * v) := by
        simp only [mul_pow, ← pow_mul, pow_succ]
        ac_rfl
      _ = X ^ (u * b) * Y ^ (v * b) := by rw [hv, Nat.mul_comm b v]
      _ = (X ^ u * Y ^ v) ^ b := by simp only [mul_pow, ← pow_mul]
      _ = 1 := by rw [hXY, one_pow]
  · calc
      Y = (X ^ u * Y ^ v) ^ a * Y := by rw [hXY, one_pow, one_mul]
      _ = X ^ (u * a) * Y ^ (v * a + 1) := by
        simp only [mul_pow, ← pow_mul, pow_succ]
        ac_rfl
      _ = X ^ (a * u) * Y ^ (b * u) := by rw [Nat.mul_comm u a, hu]
      _ = (X ^ a * Y ^ b) ^ u := by simp only [mul_pow, ← pow_mul]

theorem phaseClock_relations (u v a b : ℕ) (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (hab : u * b = v * a + 1) :
    phaseClockX (phaseClockD u v) * phaseClockT (phaseClockD u v) a b ^ v = 1 ∧
      phaseClockY (phaseClockD u v) = phaseClockT (phaseClockD u v) a b ^ u := by
  exact phaseClock_bezout_pows _ _ u v a b (phaseClock_product u v hc hlt) hab

theorem phaseClock_relations_cleared (u v a b : ℕ) (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (hab : u * b = v * a + 1) :
    (2 : ZMod (phaseClockD u v)) ^ 11 * phaseClockT (phaseClockD u v) a b ^ v =
      3 ^ 7 ∧
    (2 : ZMod (phaseClockD u v)) ^ 16 =
      3 ^ 10 * phaseClockT (phaseClockD u v) a b ^ u := by
  let D := phaseClockD u v
  have h3 : IsUnit (3 : ZMod D) := (phaseClock_units u v hc hlt).2
  have hX : (3 : ZMod D) ^ 7 * phaseClockX D = 2 ^ 11 :=
    phaseClock_ratio_mul D 11 7 h3
  have hY : (3 : ZMod D) ^ 10 * phaseClockY D = 2 ^ 16 :=
    phaseClock_ratio_mul D 16 10 h3
  obtain ⟨hA, hB⟩ := phaseClock_relations u v a b hc hlt hab
  change (2 : ZMod D) ^ 11 * phaseClockT D a b ^ v = 3 ^ 7 ∧
    (2 : ZMod D) ^ 16 = 3 ^ 10 * phaseClockT D a b ^ u
  constructor
  · calc
      _ = (3 : ZMod D) ^ 7 * (phaseClockX D * phaseClockT D a b ^ v) := by
        rw [← hX, mul_assoc]
      _ = _ := by rw [hA, mul_one]
  · calc
      (2 : ZMod D) ^ 16 = 3 ^ 10 * phaseClockY D := hY.symm
      _ = _ := by rw [hB]

theorem phaseClock_ratio27 {S : Type*} [CommRing S] (t : S) (u v : ℕ)
    (h2 : IsUnit (2 : S)) (h3 : IsUnit (3 : S))
    (hA : (2 : S) ^ 11 * t ^ v = 3 ^ 7)
    (hB : (2 : S) ^ 16 = 3 ^ 10 * t ^ u) :
    (27 : S) * t ^ (u + v) = 32 := by
  apply ((h2.pow 11).mul (h3.pow 7)).mul_left_cancel
  calc
    (2 : S) ^ 11 * (3 : S) ^ 7 * (27 * t ^ (u + v)) =
        (3 : S) ^ 10 * t ^ u * ((2 : S) ^ 11 * t ^ v) := by
      rw [pow_add t]
      ring
    _ = (2 : S) ^ 16 * (3 : S) ^ 7 := by rw [← hB, hA]
    _ = (2 : S) ^ 11 * (3 : S) ^ 7 * 32 := by ring

theorem phaseClock_power_cleared (u v a b : ℕ) (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (hab : u * b = v * a + 1) :
    (27 : ZMod (phaseClockD u v)) * phaseClockT (phaseClockD u v) a b ^ (u + v) = 32 := by
  obtain ⟨h2, h3⟩ := phaseClock_units u v hc hlt
  obtain ⟨hA, hB⟩ := phaseClock_relations_cleared u v a b hc hlt hab
  exact phaseClock_ratio27 _ u v h2 h3 hA hB

theorem phaseClock_power_eq (u v a b : ℕ) (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (hab : u * b = v * a + 1) :
    phaseClockT (phaseClockD u v) a b ^ (u + v) =
      (32 : ZMod (phaseClockD u v)) * (27 : ZMod (phaseClockD u v))⁻¹ := by
  let D := phaseClockD u v
  have h3 : IsUnit (3 : ZMod D) := (phaseClock_units u v hc hlt).2
  have h27 : IsUnit (27 : ZMod D) := by
    have he : (3 : ZMod D) ^ 3 = 27 := by norm_num
    simpa only [he] using h3.pow 3
  change phaseClockT D a b ^ (u + v) = (32 : ZMod D) * (27 : ZMod D)⁻¹
  apply h27.mul_left_cancel
  calc
    (27 : ZMod D) * phaseClockT D a b ^ (u + v) = 32 :=
      phaseClock_power_cleared u v a b hc hlt hab
    _ = (32 : ZMod D) * (27 * (27 : ZMod D)⁻¹) := by
      rw [ZMod.mul_inv_of_unit _ h27, mul_one]
    _ = (27 : ZMod D) * (32 * (27 : ZMod D)⁻¹) := by ac_rfl

theorem phaseClock_sub_one_unit_of_cleared {S : Type*} [CommRing S]
    (t : S) (u v : ℕ)
    (hA : (2 : S) ^ 11 * t ^ v = 3 ^ 7)
    (hB : (2 : S) ^ 16 = 3 ^ 10 * t ^ u) :
    IsUnit (t - 1) := by
  have hv : t - 1 ∣ t ^ v - 1 := by
    simpa only [one_pow] using sub_dvd_pow_sub_pow t (1 : S) v
  have hu : t - 1 ∣ t ^ u - 1 := by
    simpa only [one_pow] using sub_dvd_pow_sub_pow t (1 : S) u
  obtain ⟨p, hp⟩ := hv
  obtain ⟨q, hq⟩ := hu
  have h139 : (139 : S) = (t - 1) * ((2 : S) ^ 11 * p) := by
    calc
      (139 : S) = (3 : S) ^ 7 - (2 : S) ^ 11 := by norm_num
      _ = (2 : S) ^ 11 * (t ^ v - 1) := by rw [← hA, mul_sub, mul_one]
      _ = _ := by rw [hp]; ring
  have h6487 : (6487 : S) = (t - 1) * ((3 : S) ^ 10 * q) := by
    calc
      (6487 : S) = (2 : S) ^ 16 - (3 : S) ^ 10 := by norm_num
      _ = (3 : S) ^ 10 * (t ^ u - 1) := by rw [hB, mul_sub, mul_one]
      _ = _ := by rw [hq]; ring
  refine IsUnit.of_mul_eq_one (3 * ((3 : S) ^ 10 * q) - 140 * ((2 : S) ^ 11 * p)) ?_
  calc
    _ = 3 * ((t - 1) * ((3 : S) ^ 10 * q)) -
        140 * ((t - 1) * ((2 : S) ^ 11 * p)) := by ring
    _ = 3 * (6487 : S) - 140 * 139 := by rw [← h6487, ← h139]
    _ = 1 := by norm_num

theorem phaseClock_sub_one_unit (u v a b : ℕ) (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (hab : u * b = v * a + 1) :
    IsUnit (phaseClockT (phaseClockD u v) a b - 1) := by
  obtain ⟨hA, hB⟩ := phaseClock_relations_cleared u v a b hc hlt hab
  exact phaseClock_sub_one_unit_of_cleared _ u v hA hB

end StrictBoundedRuns.Christoffel

namespace StrictBoundedRuns.Christoffel

open scoped BigOperators

theorem phasePrefix_exponents (u v i : ℕ) (hn : 0 < u + v) :
    u * (i - floorA u v i) =
      v * floorA u v i + (i * u) % (u + v) := by
  have ha : floorA u v i ≤ i := by
    have h := count_partition (mechanicalPrefix u v i)
    rw [mechanicalPrefix_length, mechanicalPrefix_countA u v i hn] at h
    omega
  have hsplit : i - floorA u v i + floorA u v i = i :=
    Nat.sub_add_cancel ha
  have hd := Nat.div_add_mod' (i * u) (u + v)
  change i * u / (u + v) * (u + v) + (i * u) % (u + v) = i * u at hd
  change floorA u v i * (u + v) + (i * u) % (u + v) = i * u at hd
  have he : u * (i - floorA u v i + floorA u v i) = u * i := by
    rw [hsplit]
  rw [Nat.mul_add] at he
  rw [Nat.mul_add, Nat.mul_comm (floorA u v i) u,
    Nat.mul_comm (floorA u v i) v, Nat.mul_comm i u] at hd
  rw [Nat.mul_comm i u]
  omega

theorem phasePrefix_product {S : Type*} [CommMonoid S]
    (X Y t : S) (u v A B r : ℕ)
    (hA : X * t ^ v = 1) (hB : Y = t ^ u)
    (hr : u * B = v * A + r) :
    X ^ A * Y ^ B = t ^ r := by
  calc
    X ^ A * Y ^ B = X ^ A * t ^ (u * B) := by rw [hB, ← pow_mul]
    _ = (X * t ^ v) ^ A * t ^ r := by
      rw [hr, pow_add, pow_mul, mul_pow, mul_assoc]
    _ = t ^ r := by rw [hA, one_pow, one_mul]

theorem phasePrefix_clock_cleared (u v a b i : ℕ)
    (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (hab : u * b = v * a + 1) (hn : 0 < u + v) :
    (2 : ZMod (phaseClockD u v)) ^ wordClock (mechanicalPrefix u v i) =
      (3 : ZMod (phaseClockD u v)) ^ wordTernary (mechanicalPrefix u v i) *
        phaseClockT (phaseClockD u v) a b ^ ((i * u) % (u + v)) := by
  let D := phaseClockD u v
  let X := phaseClockX D
  let Y := phaseClockY D
  let t := phaseClockT D a b
  let A := floorA u v i
  let B := i - A
  have h3 : IsUnit (3 : ZMod D) := (phaseClock_units u v hc hlt).2
  have hX : (3 : ZMod D) ^ 7 * X = 2 ^ 11 :=
    phaseClock_ratio_mul D 11 7 h3
  have hY : (3 : ZMod D) ^ 10 * Y = 2 ^ 16 :=
    phaseClock_ratio_mul D 16 10 h3
  obtain ⟨hA, hB⟩ := phaseClock_relations u v a b hc hlt hab
  have hprod : X ^ A * Y ^ B = t ^ ((i * u) % (u + v)) :=
    phasePrefix_product X Y t u v A B _ hA hB
      (phasePrefix_exponents u v i hn)
  obtain ⟨hk, hp⟩ := mechanicalPrefix_clocks u v i hn
  rw [hk, hp]
  change (2 : ZMod D) ^ (11 * A + 16 * B) =
    3 ^ (7 * A + 10 * B) * t ^ ((i * u) % (u + v))
  calc
    _ = ((3 : ZMod D) ^ 7 * X) ^ A *
        ((3 : ZMod D) ^ 10 * Y) ^ B := by
      rw [hX, hY, pow_add, pow_mul, pow_mul]
    _ = (3 : ZMod D) ^ (7 * A + 10 * B) * (X ^ A * Y ^ B) := by
      simp only [pow_add, pow_mul, mul_pow]
      ac_rfl
    _ = _ := by rw [hprod]

theorem phasePrefix_numerator_cleared (u v a b i : ℕ)
    (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (hab : u * b = v * a + 1) (hn : 0 < u + v) :
    (81 : ZMod (phaseClockD u v)) * wordNumerator (mechanicalPrefix u v i) =
      7 * (3 : ZMod (phaseClockD u v)) ^ wordTernary (mechanicalPrefix u v i) *
        (∑ j ∈ Finset.range i,
          phaseClockT (phaseClockD u v) a b ^ ((j * u) % (u + v))) := by
  induction i with
  | zero => simp [mechanicalPrefix, wordNumerator]
  | succ i ih =>
      let D := phaseClockD u v
      let w := mechanicalPrefix u v i
      let e := mechanicalLetter u v i
      let t := phaseClockT D a b
      have hnorm : (81 : ZMod D) * (offset e : ZMod D) =
          7 * (3 : ZMod D) ^ ternaryClock e := by
        have hz := congrArg (fun x : ℕ => (x : ZMod D))
          (offset_normalization e)
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hz
      have hk := phasePrefix_clock_cleared u v a b i hc hlt hab hn
      change (81 : ZMod D) * (wordNumerator (w ++ [e]) : ZMod D) =
        7 * (3 : ZMod D) ^ wordTernary (w ++ [e]) *
          (∑ j ∈ Finset.range (i + 1), t ^ ((j * u) % (u + v)))
      rw [numerator_snoc, ternary_append, Finset.sum_range_succ]
      simp only [wordTernary, add_zero, Nat.cast_add, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat, pow_add]
      change (81 : ZMod D) *
        (3 ^ ternaryClock e * (wordNumerator w : ZMod D) +
          2 ^ wordClock w * (offset e : ZMod D)) =
        7 * (3 ^ wordTernary w * 3 ^ ternaryClock e) *
          ((∑ j ∈ Finset.range i, t ^ ((j * u) % (u + v))) +
            t ^ ((i * u) % (u + v)))
      change (81 : ZMod D) * (wordNumerator w : ZMod D) =
        7 * 3 ^ wordTernary w *
          (∑ j ∈ Finset.range i, t ^ ((j * u) % (u + v))) at ih
      change (2 : ZMod D) ^ wordClock w =
        3 ^ wordTernary w * t ^ ((i * u) % (u + v)) at hk
      calc
        _ = 3 ^ ternaryClock e * (81 * (wordNumerator w : ZMod D)) +
            2 ^ wordClock w * (81 * (offset e : ZMod D)) := by ring
        _ = _ := by rw [ih, hk, hnorm]; ring

theorem phaseResidue_sum {S : Type*} [CommSemiring S]
    (t : S) (u v : ℕ) (hc : Nat.Coprime u v) (hn : 0 < u + v) :
    (∑ i ∈ Finset.range (u + v), t ^ ((i * u) % (u + v))) =
      ∑ i ∈ Finset.range (u + v), t ^ i := by
  have hcop : Nat.Coprime u (u + v) := Nat.coprime_self_add_right.mpr hc
  classical
  refine Finset.sum_bij (fun i _ => (i * u) % (u + v)) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  · intro i hi j hj hij
    have hm : Nat.ModEq (u + v) (i * u) (j * u) := hij
    have he := Nat.ModEq.cancel_right_of_coprime hcop.symm.gcd_eq_one hm
    change i % (u + v) = j % (u + v) at he
    simpa only [Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using he
  · intro j hj
    obtain ⟨i, hi, he⟩ := Nat.exists_mul_mod_eq_of_coprime j hcop
      (Nat.ne_of_gt hn)
    have hij : (i * u) % (u + v) = j := by
      rw [Nat.mul_comm i u, he, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
    exact ⟨i, Finset.mem_range.mpr hi, hij⟩
  · intro i _
    rfl

theorem phaseGeometric_telescoping {S : Type*} [CommRing S]
    (t : S) (n : ℕ) :
    (t - 1) * (∑ j ∈ Finset.range n, t ^ j) = t ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring

theorem phaseClock_mechanical_numerator_cleared (u v a b : ℕ)
    (hc : Nat.Coprime u v)
    (hlt : (3 : ℕ) ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (hab : u * b = v * a + 1) :
    (3 : ZMod (phaseClockD u v)) ^ 7 *
      ((phaseClockT (phaseClockD u v) a b - 1) *
        (wordNumerator (mechanicalWord u v) : ZMod (phaseClockD u v))) =
      35 * (3 : ZMod (phaseClockD u v)) ^ (7 * u + 10 * v) := by
  have hn : 0 < u + v := by
    by_contra h
    have hu : u = 0 := by omega
    have hv : v = 0 := by omega
    subst u
    subst v
    norm_num at hlt
  let D := phaseClockD u v
  let t := phaseClockT D a b
  let N : ZMod D := wordNumerator (mechanicalWord u v)
  let V : ZMod D := 3 ^ (7 * u + 10 * v)
  let G : ZMod D := ∑ j ∈ Finset.range (u + v), t ^ j
  have hN := phasePrefix_numerator_cleared u v a b (u + v) hc hlt hab hn
  change (81 : ZMod D) * N =
    7 * (3 : ZMod D) ^ wordTernary (mechanicalWord u v) *
      (∑ j ∈ Finset.range (u + v), t ^ ((j * u) % (u + v))) at hN
  rw [(mechanicalWord_clocks u v hn).2, phaseResidue_sum t u v hc hn] at hN
  change 81 * N = 7 * V * G at hN
  have hG : (t - 1) * G = t ^ (u + v) - 1 :=
    phaseGeometric_telescoping t (u + v)
  have hT : (27 : ZMod D) * t ^ (u + v) = 32 :=
    phaseClock_power_cleared u v a b hc hlt hab
  change (3 : ZMod D) ^ 7 * ((t - 1) * N) = 35 * V
  calc
    _ = 27 * (t - 1) * (81 * N) := by ring
    _ = 7 * V * (27 * ((t - 1) * G)) := by rw [hN]; ring
    _ = 7 * V * (27 * t ^ (u + v) - 27) := by rw [hG, mul_sub, mul_one]
    _ = _ := by rw [hT]; ring

end StrictBoundedRuns.Christoffel

namespace StrictBoundedRuns


theorem _root_.StrictBoundedRuns.run_replicate_eq_repeatWord
    (k : ℕ) (a : Letter) :
    List.replicate k a = repeatWord k a := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, repeatWord, ih]

theorem _root_.StrictBoundedRuns.run_A_shift (k x : ℕ)
    (h : Successful (List.replicate k Letter.A) x) :
    (2 : ℕ) ^ (11 * k) *
        (139 * walk (List.replicate k Letter.A) x + 189) =
      2187 ^ k * (139 * x + 189) := by
  rw [run_replicate_eq_repeatWord] at h ⊢
  have hc := center_run Letter.A k x h.2
  change
    (2 : ℤ) ^ (11 * k) *
        (139 * (walk (repeatWord k Letter.A) x : ℤ) + 189) =
      (3 : ℤ) ^ (7 * k) * (139 * (x : ℤ) + 189) at hc
  rw [pow_mul (3 : ℤ) 7 k,
    show (3 : ℤ) ^ 7 = 2187 by norm_num] at hc
  exact_mod_cast hc

theorem _root_.StrictBoundedRuns.run_A_dvd (k x : ℕ)
    (h : Successful (List.replicate k Letter.A) x) :
    (2 : ℕ) ^ (11 * k) ∣ 139 * x + 189 := by
  have hc : Nat.Coprime (2 ^ (11 * k)) (2187 ^ k) := by
    have hp := Nat.Coprime.pow (11 * k) (7 * k)
      (by norm_num : Nat.Coprime 2 3)
    rw [pow_mul (3 : ℕ) 7 k,
      show (3 : ℕ) ^ 7 = 2187 by norm_num] at hp
    exact hp
  have hd :
      (2 : ℕ) ^ (11 * k) ∣ 2187 ^ k * (139 * x + 189) :=
    ⟨139 * walk (List.replicate k Letter.A) x + 189,
      (run_A_shift k x h).symm⟩
  exact hc.dvd_of_dvd_mul_left hd

theorem _root_.StrictBoundedRuns.run_B_shift (k x : ℕ)
    (h : Successful (List.replicate k Letter.B) x) :
    (65536 : ℤ) ^ k *
        (6487 * (walk (List.replicate k Letter.B) x : ℤ) - 5103) =
      59049 ^ k * (6487 * (x : ℤ) - 5103) := by
  rw [run_replicate_eq_repeatWord] at h ⊢
  have hc := center_run Letter.B k x h.2
  change
    (2 : ℤ) ^ (16 * k) *
        (6487 * (walk (repeatWord k Letter.B) x : ℤ) - 5103) =
      (3 : ℤ) ^ (10 * k) * (6487 * (x : ℤ) - 5103) at hc
  rw [pow_mul (2 : ℤ) 16 k, pow_mul (3 : ℤ) 10 k,
    show (2 : ℤ) ^ 16 = 65536 by norm_num,
    show (3 : ℤ) ^ 10 = 59049 by norm_num] at hc
  exact hc

theorem _root_.StrictBoundedRuns.run_B_dvd (k x : ℕ)
    (h : Successful (List.replicate k Letter.B) x) :
    (3 : ℤ) ^ (10 * k) ∣
      6487 * (walk (List.replicate k Letter.B) x : ℤ) - 5103 := by
  have hcNat : Nat.Coprime (3 ^ (10 * k)) (65536 ^ k) := by
    have hp := Nat.Coprime.pow (10 * k) (16 * k)
      (by norm_num : Nat.Coprime 3 2)
    rw [pow_mul (2 : ℕ) 16 k,
      show (2 : ℕ) ^ 16 = 65536 by norm_num] at hp
    exact hp
  have hcCast :
      Int.gcd (((3 : ℕ) ^ (10 * k) : ℕ) : ℤ)
        (((65536 : ℕ) ^ k : ℕ) : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hcNat
  have hc :
      Int.gcd ((3 : ℤ) ^ (10 * k)) ((65536 : ℤ) ^ k) = 1 := by
    simpa using hcCast
  have hd :
      (3 : ℤ) ^ (10 * k) ∣
        (6487 * (walk (List.replicate k Letter.B) x : ℤ) - 5103) *
          (65536 : ℤ) ^ k := by
    refine ⟨6487 * (x : ℤ) - 5103, ?_⟩
    calc
      _ = (65536 : ℤ) ^ k *
          (6487 * (walk (List.replicate k Letter.B) x : ℤ) - 5103) :=
        mul_comm _ _
      _ = (59049 : ℤ) ^ k * (6487 * (x : ℤ) - 5103) :=
        run_B_shift k x h
      _ = _ := by
        rw [pow_mul (3 : ℤ) 10 k,
          show (3 : ℤ) ^ 10 = 59049 by norm_num]
  exact Int.dvd_of_dvd_mul_left_of_gcd_one hd hc

end StrictBoundedRuns


namespace StrictBoundedRuns


theorem _root_.StrictBoundedRuns.run_capacity_of_power_lower
    (b c H : ℝ) (m k : ℕ)
    (hb : 1 < b) (hc : 1 ≤ c) (hm : 0 < m)
    (hpow : b ^ (m * k) ≤ H) :
    c ^ k * H ≤ H ^ (1 + Real.logb b c / (m : ℝ)) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hH : 0 < H := lt_of_lt_of_le (pow_pos hb0 _) hpow
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have ht : 0 ≤ Real.logb b c / (m : ℝ) :=
    div_nonneg (Real.logb_nonneg hb hc) hmR.le
  have hlog : ((m * k : ℕ) : ℝ) ≤ Real.logb b H := by
    apply (Real.rpow_le_rpow_left_iff hb).1
    rw [Real.rpow_natCast, Real.rpow_logb hb0 (ne_of_gt hb) hH]
    exact hpow
  have he :
      Real.logb b c * (k : ℝ) =
        ((m * k : ℕ) : ℝ) * (Real.logb b c / (m : ℝ)) := by
    rw [Nat.cast_mul]
    field_simp [ne_of_gt hmR]
  have hexp :
      Real.logb b c * (k : ℝ) ≤
        Real.logb b H * (Real.logb b c / (m : ℝ)) := by
    rw [he]
    exact mul_le_mul_of_nonneg_right hlog ht
  have hratio : c ^ k ≤ H ^ (Real.logb b c / (m : ℝ)) := by
    calc
      c ^ k = (b ^ Real.logb b c) ^ k :=
        congrArg (fun z : ℝ => z ^ k)
          (Real.rpow_logb hb0 (ne_of_gt hb) hc0).symm
      _ = b ^ (Real.logb b c * (k : ℝ)) := by
        rw [Real.rpow_mul hb0.le, Real.rpow_natCast]
      _ ≤ b ^ (Real.logb b H * (Real.logb b c / (m : ℝ))) :=
        (Real.rpow_le_rpow_left_iff hb).2 hexp
      _ = H ^ (Real.logb b c / (m : ℝ)) := by
        rw [Real.rpow_mul hb0.le, Real.rpow_logb hb0 (ne_of_gt hb) hH]
  calc
    c ^ k * H ≤ H ^ (Real.logb b c / (m : ℝ)) * H :=
      mul_le_mul_of_nonneg_right hratio hH.le
    _ = H ^ (1 + Real.logb b c / (m : ℝ)) := by
      rw [Real.rpow_add hH, Real.rpow_one]
      exact mul_comm _ _

theorem _root_.StrictBoundedRuns.run_A_capacity (k x : ℕ)
    (h : Successful (List.replicate k Letter.A) x) :
    ((139 * walk (List.replicate k Letter.A) x + 189 : ℕ) : ℝ) ≤
      ((139 * x + 189 : ℕ) : ℝ) ^
        (1 + Real.logb 2 (2187 / 2048) / 11) := by
  let H : ℕ := 139 * x + 189
  let Y : ℕ := 139 * walk (List.replicate k Letter.A) x + 189
  have hH : 0 < H := by
    dsimp [H]
    positivity
  have hpowN : (2 : ℕ) ^ (11 * k) ≤ H :=
    Nat.le_of_dvd hH (run_A_dvd k x h)
  have hpow : (2 : ℝ) ^ (11 * k) ≤ (H : ℝ) := by
    exact_mod_cast hpowN
  have hsN : (2 : ℕ) ^ (11 * k) * Y = 2187 ^ k * H :=
    run_A_shift k x h
  have hs : (2 : ℝ) ^ (11 * k) * (Y : ℝ) = 2187 ^ k * (H : ℝ) := by
    exact_mod_cast hsN
  rw [pow_mul (2 : ℝ) 11 k,
    show (2 : ℝ) ^ 11 = 2048 by norm_num] at hs
  have he : (Y : ℝ) = ((2187 : ℝ) / 2048) ^ k * (H : ℝ) := by
    calc
      (Y : ℝ) = ((2187 : ℝ) ^ k * (H : ℝ)) / (2048 : ℝ) ^ k := by
        apply (eq_div_iff (pow_ne_zero k (by norm_num : (2048 : ℝ) ≠ 0))).2
        calc
          (Y : ℝ) * (2048 : ℝ) ^ k = (2048 : ℝ) ^ k * (Y : ℝ) :=
            mul_comm _ _
          _ = _ := hs
      _ = _ := by
        rw [div_pow]
        field_simp
  change (Y : ℝ) ≤ (H : ℝ) ^ (1 + Real.logb 2 (2187 / 2048) / 11)
  rw [he]
  simpa only [Nat.cast_ofNat] using
    (run_capacity_of_power_lower 2 (2187 / 2048) (H : ℝ) 11 k
      (by norm_num) (by norm_num) (by norm_num) hpow)

theorem _root_.StrictBoundedRuns.run_B_capacity (k x : ℕ)
    (h : Successful (List.replicate k Letter.B) x)
    (hpos : 5103 < 6487 * walk (List.replicate k Letter.B) x) :
    ((6487 * (x : ℤ) - 5103 : ℤ) : ℝ) ≤
      ((6487 * (walk (List.replicate k Letter.B) x : ℤ) - 5103 : ℤ) : ℝ) ^
        (1 + Real.logb 3 (65536 / 59049) / 10) := by
  let H : ℤ := 6487 * (walk (List.replicate k Letter.B) x : ℤ) - 5103
  let X : ℤ := 6487 * (x : ℤ) - 5103
  have hpZ : (5103 : ℤ) < 6487 * (walk (List.replicate k Letter.B) x : ℤ) := by
    exact_mod_cast hpos
  have hH : 0 < H := by
    dsimp [H]
    exact sub_pos.mpr hpZ
  have hd : (3 : ℤ) ^ (10 * k) ∣ H := run_B_dvd k x h
  have hp : 0 < (3 : ℤ) ^ (10 * k) := pow_pos (by norm_num) _
  obtain ⟨j, hj⟩ := hd
  have hjpos : 0 < j := by
    by_contra hjbad
    have hjle : j ≤ 0 := le_of_not_gt hjbad
    have hnonpos : H ≤ 0 := by
      rw [hj]
      exact mul_nonpos_of_nonneg_of_nonpos hp.le hjle
    exact (not_le_of_gt hH) hnonpos
  have hpowZ : (3 : ℤ) ^ (10 * k) ≤ H := by
    have hj1 : 1 ≤ j := by omega
    calc
      (3 : ℤ) ^ (10 * k) = (3 : ℤ) ^ (10 * k) * 1 := (mul_one _).symm
      _ ≤ (3 : ℤ) ^ (10 * k) * j := mul_le_mul_of_nonneg_left hj1 hp.le
      _ = H := hj.symm
  have hpow : (3 : ℝ) ^ (10 * k) ≤ (H : ℝ) := by
    exact_mod_cast hpowZ
  have hsZ : (65536 : ℤ) ^ k * H = 59049 ^ k * X :=
    run_B_shift k x h
  have hs : (65536 : ℝ) ^ k * (H : ℝ) = 59049 ^ k * (X : ℝ) := by
    exact_mod_cast hsZ
  have he : (X : ℝ) = ((65536 : ℝ) / 59049) ^ k * (H : ℝ) := by
    calc
      (X : ℝ) = ((65536 : ℝ) ^ k * (H : ℝ)) / (59049 : ℝ) ^ k := by
        apply (eq_div_iff (pow_ne_zero k (by norm_num : (59049 : ℝ) ≠ 0))).2
        calc
          (X : ℝ) * (59049 : ℝ) ^ k = (59049 : ℝ) ^ k * (X : ℝ) :=
            mul_comm _ _
          _ = _ := hs.symm
      _ = _ := by
        rw [div_pow]
        field_simp
  change (X : ℝ) ≤ (H : ℝ) ^ (1 + Real.logb 3 (65536 / 59049) / 10)
  rw [he]
  simpa only [Nat.cast_ofNat] using
    (run_capacity_of_power_lower 3 (65536 / 59049) (H : ℝ) 10 k
      (by norm_num) (by norm_num) (by norm_num) hpow)

end StrictBoundedRuns

namespace StrictBoundedRuns

theorem _root_.StrictBoundedRuns.turn_identity (z : ℤ) :
    6487 * (139 * z + 189) - 139 * (6487 * z - 5103) =
      35 * 55296 := by
  ring

theorem _root_.StrictBoundedRuns.turn_B_arrival_dvd (w : ℕ)
    (hg : Guard Letter.B w) :
    (27 : ℕ) ∣ 139 * step Letter.B w + 189 := by
  obtain ⟨q, hq, _⟩ := hg
  have hs := step_eq_of_quotient Letter.B w q hq
  change step Letter.B w = 729 * q at hs
  rw [hs]
  refine ⟨3753 * q + 7, ?_⟩
  ring

theorem _root_.StrictBoundedRuns.turn_BA_dvd (k x w : ℕ)
    (hg : Guard Letter.B w) (hx : x = step Letter.B w)
    (h : Successful (List.replicate k Letter.A) x) :
    (2 : ℕ) ^ (11 * k) * 27 ∣ 139 * x + 189 := by
  have h27 : (27 : ℕ) ∣ 139 * x + 189 := by
    rw [hx]
    exact turn_B_arrival_dvd w hg
  have h2 := run_A_dvd k x h
  have hc : Nat.Coprime ((2 : ℕ) ^ (11 * k)) 27 := by
    have hp := Nat.Coprime.pow (11 * k) 3
      (by norm_num : Nat.Coprime 2 3)
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num] at hp
    exact hp
  obtain ⟨j, hj⟩ := h27
  rw [hj] at h2
  obtain ⟨m, hm⟩ := hc.dvd_of_dvd_mul_left h2
  refine ⟨m, ?_⟩
  rw [hj, hm]
  ring

end StrictBoundedRuns

namespace StrictBoundedRuns




theorem _root_.StrictBoundedRuns.gammaA_ge_one : 1 ≤ gammaA := by
  unfold gammaA
  have hlog : 0 ≤ Real.logb 2 (2187 / 2048) :=
    Real.logb_nonneg (by norm_num) (by norm_num)
  exact le_add_of_nonneg_right (div_nonneg hlog (by norm_num))

theorem _root_.StrictBoundedRuns.arm_HA_step_B_le
    (x : ℕ) (hx : 1 ≤ x) :
    (139 * (step Letter.B x : ℝ) + 189) ≤
      139 * (x : ℝ) + 189 := by
  have hs : step Letter.B x ≤ x := by
    change (59049 * x + 5103) / 65536 ≤ x
    apply Nat.div_le_of_le_mul
    have hc : 5103 ≤ 6487 * x := by
      calc
        5103 ≤ 6487 * 1 := by norm_num
        _ ≤ 6487 * x := Nat.mul_le_mul_left 6487 hx
    calc
      59049 * x + 5103 ≤ 59049 * x + 6487 * x :=
        Nat.add_le_add_left hc _
      _ = 65536 * x := by ring
  have hsR : (step Letter.B x : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast hs
  linarith only [hsR]

theorem _root_.StrictBoundedRuns.arm_A_capacity_repeat
    (n x : ℕ) (h : Successful (repeatWord n Letter.A) x) :
    (139 * (walk (repeatWord n Letter.A) x : ℝ) + 189) ≤
      (139 * (x : ℝ) + 189) ^ gammaA := by
  have hr : Successful (List.replicate n Letter.A) x := by
    rw [run_replicate_eq_repeatWord]
    exact h
  have hc := run_A_capacity n x hr
  rw [run_replicate_eq_repeatWord] at hc
  push_cast at hc
  exact hc

theorem _root_.StrictBoundedRuns.arm_A_capacity_length (m : ℕ) :
    ∀ (w : List Letter) (x : ℕ), w.length = m →
      Successful w x → 1 ≤ x →
      (139 * (walk w x : ℝ) + 189) ≤
        (139 * (x : ℝ) + 189) ^ (gammaA ^ aRuns w) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro w x hlen h hx
      have hg : 0 ≤ gammaA := zero_le_one.trans gammaA_ge_one
      cases w with
      | nil =>
          change (139 * (x : ℝ) + 189) ≤
            (139 * (x : ℝ) + 189) ^ (gammaA ^ (0 : ℕ))
          simp
      | cons a w =>
          cases a with
          | B =>
              have hs : Successful w (step Letter.B x) :=
                successful_tail h
              have hy : 1 ≤ step Letter.B x :=
                le_trans (by norm_num : (1 : ℕ) ≤ 9)
                  (native_ge_nine hs.1)
              have hlt : w.length < m := by
                rw [← hlen]
                simp
              have hi := ih w.length hlt w (step Letter.B x) rfl hs hy
              change (139 * (walk w (step Letter.B x) : ℝ) + 189) ≤
                (139 * (x : ℝ) + 189) ^ (gammaA ^ aRuns w)
              exact hi.trans
                (Real.rpow_le_rpow (by positivity)
                  (arm_HA_step_B_le x hx) (pow_nonneg hg _))
          | A =>
              obtain ⟨n, v, hn, heq, hshort, hv⟩ :=
                first_run_decomposition Letter.A w
              have hfull : Successful (repeatWord n Letter.A ++ v) x := by
                rw [← heq]
                exact h
              have hp : Successful (repeatWord n Letter.A) x :=
                successful_prefix hfull
              let y := walk (repeatWord n Letter.A) x
              have hs : Successful v y := successful_suffix hfull
              have hy : 1 ≤ y :=
                le_trans (by norm_num : (1 : ℕ) ≤ 9)
                  (native_ge_nine hs.1)
              have hlt : v.length < m := by
                rw [← hlen]
                exact hshort
              have hi := ih v.length hlt v y rfl hs hy
              have ha : (139 * (y : ℝ) + 189) ≤
                  (139 * (x : ℝ) + 189) ^ gammaA :=
                arm_A_capacity_repeat n x hp
              rw [heq, walk_append, aRuns_repeatA_boundary n v hn hv]
              change (139 * (walk v y : ℝ) + 189) ≤
                (139 * (x : ℝ) + 189) ^ (gammaA ^ (1 + aRuns v))
              calc
                _ ≤ (139 * (y : ℝ) + 189) ^ (gammaA ^ aRuns v) := hi
                _ ≤ ((139 * (x : ℝ) + 189) ^ gammaA) ^
                    (gammaA ^ aRuns v) :=
                  Real.rpow_le_rpow (by positivity) ha (pow_nonneg hg _)
                _ = _ := by
                  rw [← Real.rpow_mul
                    (by positivity : 0 ≤ 139 * (x : ℝ) + 189),
                    pow_add, pow_one]

theorem _root_.StrictBoundedRuns.arm_A_capacity (w : List Letter) (x : ℕ)
    (h : Successful w x) (hx : 1 ≤ x) :
    (139 * (walk w x : ℝ) + 189) ≤
      (139 * (x : ℝ) + 189) ^ (gammaA ^ countARuns w) :=
  arm_A_capacity_length w.length w x rfl h hx

end StrictBoundedRuns

namespace StrictBoundedRuns



theorem _root_.StrictBoundedRuns.effectiveRun_alpha_bound :
    Real.logb 2 (2187 / 2048) / 11 < alpha := by
  change logTwo ((2187 : ℝ) / 2048) / 11 < alpha
  linarith only [logTwo_A_multiplier_lt]

theorem _root_.StrictBoundedRuns.effectiveRun_beta_bound :
    beta < Real.logb 2 (1408 / 1269) / 16 := by
  have he : logTwo ((1408 : ℝ) / 1269) =
      -logTwo ((1269 : ℝ) / 1408) := by
    rw [logTwo_div (by norm_num : 0 < (1408 : ℝ))
        (by norm_num : 0 < (1269 : ℝ)),
      logTwo_div (by norm_num : 0 < (1269 : ℝ))
        (by norm_num : 0 < (1408 : ℝ))]
    ring
  change beta < logTwo ((1408 : ℝ) / 1269) / 16
  rw [he]
  linarith only [logTwo_B_multiplier_lt]

theorem _root_.StrictBoundedRuns.effectiveRunHeight_eq (x : ℕ) :
    effectiveRunHeight (x : ℝ) = logTwo 6487 + height (x : ℝ) := by
  change logTwo (6487 * ((x : ℝ) + shift)) =
    logTwo 6487 + logTwo ((x : ℝ) + shift)
  exact logTwo_mul (by norm_num) (by unfold shift; positivity)

theorem _root_.StrictBoundedRuns.effectiveRunHeight_nonneg
    (x : ℕ) (hx : 1 ≤ x) :
    0 ≤ effectiveRunHeight (x : ℝ) := by
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hH : (1 : ℝ) ≤ effectiveRunH (x : ℝ) := by
    unfold effectiveRunH shift
    linarith only [hxR]
  have hh := logTwo_mono (by norm_num : 0 < (1 : ℝ)) hH
  rw [r17_logTwo_one] at hh
  exact hh

theorem _root_.StrictBoundedRuns.effectiveRun_clock_le_height
    (a : Letter) (n x : ℕ) (h : Successful (repeatWord n a) x) :
    (wordClock (repeatWord n a) : ℝ) ≤ effectiveRunHeight (x : ℝ) := by
  have hz := terminal_run_power_bound a n x h
  have hx : 0 ≤ (x : ℝ) := by positivity
  have hp : (2 : ℝ) ^ (bitClock a * n + 1) ≤
      effectiveRunH (x : ℝ) := by
    cases a with
    | A =>
        change (2 : ℤ) ^ (11 * n + 1) ≤
          139 * (x : ℤ) + 189 at hz
        calc
          (2 : ℝ) ^ (11 * n + 1) ≤ 139 * (x : ℝ) + 189 := by
            exact_mod_cast hz
          _ ≤ effectiveRunH (x : ℝ) := by
            unfold effectiveRunH shift
            linarith only [hx]
    | B =>
        change (2 : ℤ) ^ (16 * n + 1) ≤
          6487 * (x : ℤ) - 5103 at hz
        calc
          (2 : ℝ) ^ (16 * n + 1) ≤ 6487 * (x : ℝ) - 5103 := by
            exact_mod_cast hz
          _ ≤ effectiveRunH (x : ℝ) := by
            unfold effectiveRunH shift
            linarith
  have hh := logTwo_mono
    (by positivity : 0 < (2 : ℝ) ^ (bitClock a * n + 1)) hp
  rw [logTwo_pow, logTwo_two, mul_one, Nat.cast_add, Nat.cast_one] at hh
  rw [wordClock_repeat]
  change ((bitClock a * n : ℕ) : ℝ) ≤ logTwo (effectiveRunH (x : ℝ))
  linarith only [hh]

theorem _root_.StrictBoundedRuns.effectiveRun_height_update
    (a : Letter) (n x : ℕ) (h : Successful (repeatWord n a) x) :
    effectiveRunHeight (walk (repeatWord n a) x : ℝ) ≤
      effectiveRunHeight (x : ℝ) +
        heightRate a * (wordClock (repeatWord n a) : ℝ) := by
  have hh := actual_run_height n a x h.2
  simp only [effectiveRunHeight_eq, wordClock_repeat]
  linarith only [hh]

theorem _root_.StrictBoundedRuns.effectiveRunHeight_le_logb
    (x : ℕ) (hx : 1 ≤ x) :
    effectiveRunHeight (x : ℝ) ≤ Real.logb 2 (x : ℝ) + 14 := by
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx0 : 0 < (x : ℝ) := lt_of_lt_of_le zero_lt_one hxR
  have hH : 0 < effectiveRunH (x : ℝ) := by
    unfold effectiveRunH shift
    positivity
  have hp : effectiveRunH (x : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ) * (x : ℝ) := by
    unfold effectiveRunH shift
    norm_num
    linarith only [hxR]
  have hh := logTwo_mono hH hp
  rw [logTwo_mul (by positivity) hx0, logTwo_pow, logTwo_two] at hh
  norm_num only [Nat.cast_ofNat, mul_one] at hh
  change logTwo (effectiveRunH (x : ℝ)) ≤ logTwo (x : ℝ) + 14
  linarith only [hh]



theorem _root_.StrictBoundedRuns.effectiveRunBudget_eq_max (r : ℕ) :
    effectiveRunBudget r =
      max (effectiveRunABudget r) (1 + (1 - beta) * effectiveRunABudget r) := by
  cases r with
  | zero =>
      change (1 : ℝ) = max 0 (1 + (1 - beta) * 0)
      rw [mul_zero, add_zero, max_eq_right zero_le_one]
  | succ r => rfl

theorem _root_.StrictBoundedRuns.effectiveRunBudget_nonneg (r : ℕ) :
    0 ≤ effectiveRunBudget r := by
  induction r with
  | zero => norm_num [effectiveRunBudget]
  | succ r ih =>
      change 0 ≤ max (1 + (1 + alpha) * effectiveRunBudget r)
        (1 + (1 - beta) * (1 + (1 + alpha) * effectiveRunBudget r))
      have hT : 0 ≤ 1 + (1 + alpha) * effectiveRunBudget r :=
        add_nonneg zero_le_one (mul_nonneg (by norm_num [alpha]) ih)
      exact hT.trans (le_max_left _ _)

theorem _root_.StrictBoundedRuns.effectiveRunABudget_nonneg (r : ℕ) :
    0 ≤ effectiveRunABudget r := by
  cases r with
  | zero => exact le_rfl
  | succ r =>
      change 0 ≤ 1 + (1 + alpha) * effectiveRunBudget r
      exact add_nonneg zero_le_one
        (mul_nonneg (by norm_num [alpha]) (effectiveRunBudget_nonneg r))

theorem _root_.StrictBoundedRuns.effectiveRunABudget_le (r : ℕ) :
    effectiveRunABudget r ≤ effectiveRunBudget r := by
  rw [effectiveRunBudget_eq_max]
  exact le_max_left _ _

theorem _root_.StrictBoundedRuns.effectiveRun_prepend_A
    {t k h y c : ℝ} (hc : 0 ≤ c) (ht : t ≤ h)
    (hy : y ≤ h + alpha * t) (hk : k ≤ c * y) :
    t + k ≤ (1 + (1 + alpha) * c) * h := by
  have ha : 0 ≤ alpha := by norm_num [alpha]
  have hcoef : 0 ≤ 1 + alpha * c :=
    add_nonneg zero_le_one (mul_nonneg ha hc)
  calc
    t + k ≤ t + c * y := add_le_add le_rfl hk
    _ ≤ t + c * (h + alpha * t) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hy hc)
    _ = c * h + (1 + alpha * c) * t := by ring
    _ ≤ c * h + (1 + alpha * c) * h :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hcoef)
    _ = (1 + (1 + alpha) * c) * h := by ring

theorem _root_.StrictBoundedRuns.effectiveRun_prepend_B
    {t k h y c : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h)
    (ht0 : 0 ≤ t) (ht : t ≤ h)
    (hy : y ≤ h - beta * t) (hk : k ≤ c * y) :
    t + k ≤ max c (1 + (1 - beta) * c) * h := by
  have hlin : t + k ≤ c * h + (1 - beta * c) * t := by
    calc
      t + k ≤ t + c * y := add_le_add le_rfl hk
      _ ≤ t + c * (h - beta * t) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hy hc)
      _ = c * h + (1 - beta * c) * t := by ring
  by_cases hcoef : 0 ≤ 1 - beta * c
  · calc
      t + k ≤ c * h + (1 - beta * c) * t := hlin
      _ ≤ c * h + (1 - beta * c) * h :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hcoef)
      _ = (1 + (1 - beta) * c) * h := by ring
      _ ≤ max c (1 + (1 - beta) * c) * h :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hh
  · calc
      t + k ≤ c * h + (1 - beta * c) * t := hlin
      _ ≤ c * h + 0 :=
        add_le_add le_rfl (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hcoef) ht0)
      _ = c * h := add_zero _
      _ ≤ max c (1 + (1 - beta) * c) * h :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hh

theorem _root_.StrictBoundedRuns.effectiveRun_budget_length (m : ℕ) :
    ∀ (w : List Letter) (x r : ℕ), w.length = m →
      Successful w x → 1 ≤ x → aRuns w ≤ r →
      ((wordClock w : ℝ) ≤ effectiveRunBudget r * effectiveRunHeight (x : ℝ)) ∧
      (RunBoundary Letter.B w →
        (wordClock w : ℝ) ≤ effectiveRunABudget r * effectiveRunHeight (x : ℝ)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro w x r hlen h hx hr
      have hh0 := effectiveRunHeight_nonneg x hx
      cases w with
      | nil =>
          constructor
          · simpa only [wordClock, Nat.cast_zero] using
              mul_nonneg (effectiveRunBudget_nonneg r) hh0
          · intro _
            simpa only [wordClock, Nat.cast_zero] using
              mul_nonneg (effectiveRunABudget_nonneg r) hh0
      | cons a w =>
          obtain ⟨n, v, hn, heq, hshort, hv⟩ :=
            first_run_decomposition a w
          have hfull : Successful (repeatWord n a ++ v) x := by
            rw [← heq]
            exact h
          have hp : Successful (repeatWord n a) x :=
            successful_prefix hfull
          have hs : Successful v (walk (repeatWord n a) x) :=
            successful_suffix hfull
          have hy : 1 ≤ walk (repeatWord n a) x :=
            le_trans (by norm_num : (1 : ℕ) ≤ 9) (native_ge_nine hs.1)
          have hlt : v.length < m := by
            rw [← hlen]
            exact hshort
          have hcap := effectiveRun_clock_le_height a n x hp
          have hmove := effectiveRun_height_update a n x hp
          cases a with
          | A =>
              cases r with
              | zero =>
                  change 1 + aRunsFrom true w ≤ 0 at hr
                  omega
              | succ r =>
                  have hcount : aRuns (Letter.A :: w) = 1 + aRuns v := by
                    rw [heq]
                    exact aRuns_repeatA_boundary n v hn hv
                  have htail : aRuns v ≤ r := by omega
                  have hi :=
                    (ih v.length hlt v (walk (repeatWord n Letter.A) x)
                      r rfl hs hy htail).1
                  have hbnd : (wordClock (Letter.A :: w) : ℝ) ≤
                      effectiveRunABudget (r + 1) * effectiveRunHeight (x : ℝ) := by
                    rw [heq, wordClock_append, Nat.cast_add]
                    change _ ≤ (1 + (1 + alpha) * effectiveRunBudget r) *
                      effectiveRunHeight (x : ℝ)
                    exact effectiveRun_prepend_A (effectiveRunBudget_nonneg r)
                      hcap (by simpa only [heightRate] using hmove) hi
                  exact ⟨hbnd.trans
                    (mul_le_mul_of_nonneg_right (effectiveRunABudget_le (r + 1)) hh0),
                    fun _ => hbnd⟩
          | B =>
              have htail : aRuns v ≤ r := by
                rw [heq, aRuns_repeatB_append] at hr
                exact hr
              have hi :=
                (ih v.length hlt v (walk (repeatWord n Letter.B) x)
                  r rfl hs hy htail).2 hv
              constructor
              · rw [heq, wordClock_append, Nat.cast_add, effectiveRunBudget_eq_max]
                exact effectiveRun_prepend_B (effectiveRunABudget_nonneg r)
                  hh0 (by positivity) hcap
                  (by simpa only [heightRate, neg_mul, sub_eq_add_neg] using hmove) hi
              · intro hb
                rcases hb with hnil | ⟨b, u, hcons, hne⟩
                · cases hnil
                · exact (hne (List.cons.inj hcons).1).elim

theorem _root_.StrictBoundedRuns.effective_run_budget
    (w : List Letter) (x r : ℕ) (h : Successful w x)
    (hx : 1 ≤ x) (hr : aRuns w ≤ r) :
    (wordClock w : ℝ) ≤ effectiveRunBudget r * Real.logb 2 (effectiveRunH (x : ℝ)) := by
  change (wordClock w : ℝ) ≤ effectiveRunBudget r * effectiveRunHeight (x : ℝ)
  exact (effectiveRun_budget_length w.length w x r rfl h hx hr).1

theorem _root_.StrictBoundedRuns.effective_run_budget_corollary
    (w : List Letter) (x r : ℕ) (h : Successful w x)
    (hx : 1 ≤ x) (hr : aRuns w ≤ r) :
    (wordClock w : ℝ) ≤ effectiveRunBudget r * (Real.logb 2 (x : ℝ) + 14) := by
  calc
    (wordClock w : ℝ) ≤ effectiveRunBudget r * effectiveRunHeight (x : ℝ) :=
      (effectiveRun_budget_length w.length w x r rfl h hx hr).1
    _ ≤ effectiveRunBudget r * (Real.logb 2 (x : ℝ) + 14) :=
      mul_le_mul_of_nonneg_left (effectiveRunHeight_le_logb x hx)
        (effectiveRunBudget_nonneg r)

end StrictBoundedRuns


namespace StrictBoundedRuns


theorem _root_.StrictBoundedRuns.periodicWindow_denominator_ne_zero
    {z : List Letter} (hz : z ≠ []) :
    stammeringDenominator z ≠ 0 := by
  have hK := wordClock_pos hz
  have hk : wordClock z = wordClock z - 1 + 1 := by omega
  have hodd : Odd ((3 : ℤ) ^ wordTernary z) :=
    (show Odd (3 : ℤ) by norm_num).pow
  obtain ⟨j, hj⟩ := hodd
  intro h
  change (2 : ℤ) ^ wordClock z - (3 : ℤ) ^ wordTernary z = 0 at h
  have he := sub_eq_zero.mp h
  rw [hk, pow_succ, hj] at he
  omega

theorem _root_.StrictBoundedRuns.periodicWindow_pow_dvd_pow
    {m n : ℕ} (h : m ≤ n) :
    (2 : ℤ) ^ m ∣ (2 : ℤ) ^ n := by
  refine ⟨(2 : ℤ) ^ (n - m), ?_⟩
  have he : m + (n - m) = n := by omega
  rw [← pow_add, he]

theorem _root_.StrictBoundedRuns.periodicWindow_native_two_dvd
    {x : ℕ} (hx : Native x) :
    (2 : ℤ) ^ (1 : ℕ) ∣ 81 * (x : ℤ) + 7 := by
  have hn : x = 10 * (x / 10) + 9 := by
    unfold Native at hx
    omega
  have he : (x : ℤ) = 10 * ((x / 10 : ℕ) : ℤ) + 9 := by
    exact_mod_cast hn
  refine ⟨405 * ((x / 10 : ℕ) : ℤ) + 368, ?_⟩
  rw [pow_one, he]
  ring

theorem _root_.StrictBoundedRuns.periodicWindow_guard_eleven_dvd
    {a : Letter} {x : ℕ} (hg : Guard a x) :
    (2 : ℤ) ^ (11 : ℕ) ∣ 81 * (x : ℤ) + 7 := by
  obtain ⟨q, hq, _⟩ := hg
  have he : 81 * (x : ℤ) + 7 = (2 : ℤ) ^ bitClock a * (q : ℤ) := by
    exact_mod_cast hq
  have hk : 11 ≤ bitClock a := by
    cases a <;> norm_num [bitClock]
  rw [he]
  exact (periodicWindow_pow_dvd_pow hk).mul_right _

theorem _root_.StrictBoundedRuns.periodicWindow_endpoint_dvd
    {z : List Letter} {x e : ℕ} (hz : z ≠ []) (he : e ≤ 11)
    (hx : (2 : ℤ) ^ e ∣ 81 * (x : ℤ) + 7) :
    (2 : ℤ) ^ e ∣ periodicWindowDefect z x := by
  cases z with
  | nil => exact (hz rfl).elim
  | cons a w =>
      have hk : 11 ≤ bitClock a := by
        cases a <;> norm_num [bitClock]
      have hrow :
          (3 : ℤ) ^ ternaryClock a * (x : ℤ) + (offset a : ℤ) =
            (quotientFactor a : ℤ) * (81 * (x : ℤ) + 7) := by
        cases a <;> norm_num [ternaryClock, offset, quotientFactor] <;> ring
      have hform :
          periodicWindowDefect (a :: w) x =
            (2 : ℤ) ^ bitClock a *
              ((2 : ℤ) ^ wordClock w * (x : ℤ) - (wordNumerator w : ℤ)) -
            (3 : ℤ) ^ wordTernary w *
              ((3 : ℤ) ^ ternaryClock a * (x : ℤ) + (offset a : ℤ)) := by
        simp only [periodicWindowDefect, stammeringDenominator,
          wordClock, wordTernary, wordNumerator, Nat.cast_add, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat, pow_add]
        ring
      obtain ⟨c, hc⟩ := periodicWindow_pow_dvd_pow (he.trans hk)
      obtain ⟨q, hq⟩ := hx
      rw [hform, hrow, hc, hq]
      refine ⟨c * ((2 : ℤ) ^ wordClock w * (x : ℤ) - (wordNumerator w : ℤ)) -
        (3 : ℤ) ^ wordTernary w * (quotientFactor a : ℤ) * q, ?_⟩
      ring

theorem _root_.StrictBoundedRuns.periodicWindow_rotate_transport
    (t u : List Letter) (x : ℕ) (ht : Successful t x) :
    (2 : ℤ) ^ wordClock t * periodicWindowDefect (u ++ t) (walk t x) =
      (3 : ℤ) ^ wordTernary t * periodicWindowDefect (t ++ u) x := by
  have hw :
      (2 : ℤ) ^ wordClock t * (walk t x : ℤ) =
        (3 : ℤ) ^ wordTernary t * (x : ℤ) + (wordNumerator t : ℤ) := by
    exact_mod_cast successful_word_equation ht
  have hD : stammeringDenominator (u ++ t) = stammeringDenominator (t ++ u) := by
    simp only [stammeringDenominator, wordClock_append,
      Christoffel.ternary_append, Nat.add_comm]
  have hN :
      (2 : ℤ) ^ wordClock t * (wordNumerator (u ++ t) : ℤ) +
        (3 : ℤ) ^ wordTernary (t ++ u) * (wordNumerator t : ℤ) =
      (3 : ℤ) ^ wordTernary t * (wordNumerator (t ++ u) : ℤ) +
        (2 : ℤ) ^ wordClock (t ++ u) * (wordNumerator t : ℤ) := by
    exact_mod_cast Christoffel.numerator_rotation_transport t u
  unfold periodicWindowDefect
  rw [hD]
  calc
    _ = stammeringDenominator (t ++ u) *
        ((2 : ℤ) ^ wordClock t * (walk t x : ℤ)) -
        (2 : ℤ) ^ wordClock t * (wordNumerator (u ++ t) : ℤ) := by ring
    _ = stammeringDenominator (t ++ u) *
        ((3 : ℤ) ^ wordTernary t * (x : ℤ) + (wordNumerator t : ℤ)) -
        (2 : ℤ) ^ wordClock t * (wordNumerator (u ++ t) : ℤ) := by rw [hw]
    _ = _ := by
      unfold stammeringDenominator
      linear_combination -hN

theorem _root_.StrictBoundedRuns.periodicWindow_one_period_transport
    (z : List Letter) (x : ℕ) (hz : Successful z x) :
    (2 : ℤ) ^ wordClock z * periodicWindowDefect z (walk z x) =
      (3 : ℤ) ^ wordTernary z * periodicWindowDefect z x := by
  simpa only [List.append_nil, List.nil_append] using
    periodicWindow_rotate_transport z [] x hz

theorem _root_.StrictBoundedRuns.periodicWindow_power_transport
    (z : List Letter) (k x : ℕ) (hs : Successful (repeatBlock z k) x) :
    (2 : ℤ) ^ wordClock (repeatBlock z k) *
        periodicWindowDefect z (walk (repeatBlock z k) x) =
      (3 : ℤ) ^ wordTernary (repeatBlock z k) * periodicWindowDefect z x := by
  induction k generalizing x with
  | zero => simp [repeatBlock, wordClock, wordTernary, walk]
  | succ k ih =>
      change Successful (z ++ repeatBlock z k) x at hs
      have hp : Successful z x := successful_prefix hs
      have ht : Successful (repeatBlock z k) (walk z x) := successful_suffix hs
      have h1 := periodicWindow_one_period_transport z x hp
      have h2 := ih (walk z x) ht
      calc
        _ = (2 : ℤ) ^ wordClock z *
            ((2 : ℤ) ^ wordClock (repeatBlock z k) *
              periodicWindowDefect z (walk (repeatBlock z k) (walk z x))) := by
                rw [repeatBlock, wordClock_append, pow_add, walk_append] ; ring
        _ = (2 : ℤ) ^ wordClock z *
            ((3 : ℤ) ^ wordTernary (repeatBlock z k) *
              periodicWindowDefect z (walk z x)) := by rw [h2]
        _ = (3 : ℤ) ^ wordTernary (repeatBlock z k) *
            ((2 : ℤ) ^ wordClock z * periodicWindowDefect z (walk z x)) := by ring
        _ = (3 : ℤ) ^ wordTernary (repeatBlock z k) *
            ((3 : ℤ) ^ wordTernary z * periodicWindowDefect z x) := by rw [h1]
        _ = _ := by
          rw [repeatBlock, Christoffel.ternary_append, pow_add] ; ring

theorem _root_.StrictBoundedRuns.periodicWindow_prefix_transport
    (t u : List Letter) (k x : ℕ)
    (hs : Successful (repeatBlock (t ++ u) k ++ t) x) :
    (2 : ℤ) ^ wordClock (repeatBlock (t ++ u) k ++ t) *
        periodicWindowDefect (u ++ t) (walk (repeatBlock (t ++ u) k ++ t) x) =
      (3 : ℤ) ^ wordTernary (repeatBlock (t ++ u) k ++ t) *
        periodicWindowDefect (t ++ u) x := by
  have hp : Successful (repeatBlock (t ++ u) k) x := successful_prefix hs
  have ht : Successful t (walk (repeatBlock (t ++ u) k) x) := successful_suffix hs
  have h1 := periodicWindow_power_transport (t ++ u) k x hp
  have h2 := periodicWindow_rotate_transport t u (walk (repeatBlock (t ++ u) k) x) ht
  calc
    _ = (2 : ℤ) ^ wordClock (repeatBlock (t ++ u) k) *
        ((2 : ℤ) ^ wordClock t *
          periodicWindowDefect (u ++ t) (walk t (walk (repeatBlock (t ++ u) k) x))) := by
            rw [wordClock_append, pow_add, walk_append] ; ring
    _ = (2 : ℤ) ^ wordClock (repeatBlock (t ++ u) k) *
        ((3 : ℤ) ^ wordTernary t *
          periodicWindowDefect (t ++ u) (walk (repeatBlock (t ++ u) k) x)) := by
            rw [h2]
    _ = (3 : ℤ) ^ wordTernary t *
        ((2 : ℤ) ^ wordClock (repeatBlock (t ++ u) k) *
          periodicWindowDefect (t ++ u) (walk (repeatBlock (t ++ u) k) x)) := by ring
    _ = (3 : ℤ) ^ wordTernary t *
        ((3 : ℤ) ^ wordTernary (repeatBlock (t ++ u) k) *
          periodicWindowDefect (t ++ u) x) := by rw [h1]
    _ = _ := by rw [Christoffel.ternary_append, pow_add] ; ring

theorem _root_.StrictBoundedRuns.periodicWindow_pullback_dvd
    {K P e : ℕ} {a b : ℤ}
    (ht : (2 : ℤ) ^ K * b = (3 : ℤ) ^ P * a)
    (hb : (2 : ℤ) ^ e ∣ b) :
    (2 : ℤ) ^ (K + e) ∣ a := by
  obtain ⟨q, hq⟩ := hb
  have hd : (2 : ℤ) ^ (K + e) ∣ (3 : ℤ) ^ P * a := by
    refine ⟨q, ?_⟩
    rw [← ht, hq, pow_add]
    ring
  have hcNat : Nat.Coprime (2 ^ (K + e)) (3 ^ P) :=
    Nat.Coprime.pow (K + e) P (by norm_num : Nat.Coprime 2 3)
  have hcCast :
      Int.gcd (((2 : ℕ) ^ (K + e) : ℕ) : ℤ) (((3 : ℕ) ^ P : ℕ) : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hcNat
  have hc : Int.gcd ((2 : ℤ) ^ (K + e)) ((3 : ℤ) ^ P) = 1 := by
    simpa using hcCast
  exact Int.dvd_of_dvd_mul_left_of_gcd_one (by simpa [mul_comm] using hd) hc

theorem _root_.StrictBoundedRuns.periodicWindow_prefix_dvd
    (t u : List Letter) (k x e : ℕ) (hz : t ++ u ≠ []) (he : e ≤ 11)
    (hs : Successful (repeatBlock (t ++ u) k ++ t) x)
    (hx : (2 : ℤ) ^ e ∣ 81 * (walk (repeatBlock (t ++ u) k ++ t) x : ℤ) + 7) :
    (2 : ℤ) ^ (wordClock (repeatBlock (t ++ u) k ++ t) + e) ∣
      periodicWindowDefect (t ++ u) x := by
  have hr : u ++ t ≠ [] := by
    intro h
    cases u with
    | nil =>
        have ht : t = [] := by simpa only [List.nil_append] using h
        exact hz (by simp [ht])
    | cons a v => simp at h
  exact periodicWindow_pullback_dvd (periodicWindow_prefix_transport t u k x hs)
    (periodicWindow_endpoint_dvd hr he hx)

theorem _root_.StrictBoundedRuns.periodicWindow_prefix_dvd_finite
    (t u : List Letter) (k x : ℕ) (hz : t ++ u ≠ [])
    (hs : Successful (repeatBlock (t ++ u) k ++ t) x) :
    (2 : ℤ) ^ (wordClock (repeatBlock (t ++ u) k ++ t) + 1) ∣
      periodicWindowDefect (t ++ u) x := by
  exact periodicWindow_prefix_dvd t u k x 1 hz (by norm_num) hs
    (periodicWindow_native_two_dvd (successful_endpoint _ _ hs))

theorem _root_.StrictBoundedRuns.periodicWindow_prefix_dvd_guarded
    (t u : List Letter) (k x : ℕ) (a : Letter) (hz : t ++ u ≠ [])
    (hs : Successful (repeatBlock (t ++ u) k ++ t) x)
    (hg : Guard a (walk (repeatBlock (t ++ u) k ++ t) x)) :
    (2 : ℤ) ^ (wordClock (repeatBlock (t ++ u) k ++ t) + 11) ∣
      periodicWindowDefect (t ++ u) x := by
  exact periodicWindow_prefix_dvd t u k x 11 hz le_rfl hs
    (periodicWindow_guard_eleven_dvd hg)

theorem _root_.StrictBoundedRuns.periodicWindow_abs_of_dvd
    {e : ℕ} {v : ℤ} (hd : (2 : ℤ) ^ e ∣ v) (hv : v ≠ 0) :
    (2 : ℤ) ^ e ≤ |v| := by
  have hp : 0 < |v| := abs_pos.mpr hv
  have hda : (2 : ℤ) ^ e ∣ |v| := by
    obtain ⟨q, hq⟩ := hd
    refine ⟨|q|, ?_⟩
    rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ e)]
  exact pow_two_le_of_dvd_pos hp hda

theorem _root_.StrictBoundedRuns.periodicWindow_prefix_bound_finite
    (t u : List Letter) (k x : ℕ) (hz : t ++ u ≠ [])
    (hs : Successful (repeatBlock (t ++ u) k ++ t) x)
    (hne : stammeringDenominator (t ++ u) * (x : ℤ) ≠
      (wordNumerator (t ++ u) : ℤ)) :
    (2 : ℤ) ^ (wordClock (repeatBlock (t ++ u) k ++ t) + 1) ≤
      |stammeringDenominator (t ++ u) * (x : ℤ) - (wordNumerator (t ++ u) : ℤ)| := by
  exact periodicWindow_abs_of_dvd (periodicWindow_prefix_dvd_finite t u k x hz hs)
    (sub_ne_zero.mpr hne)

theorem _root_.StrictBoundedRuns.periodicWindow_prefix_bound_guarded
    (t u : List Letter) (k x : ℕ) (a : Letter) (hz : t ++ u ≠ [])
    (hs : Successful (repeatBlock (t ++ u) k ++ t) x)
    (hg : Guard a (walk (repeatBlock (t ++ u) k ++ t) x))
    (hne : stammeringDenominator (t ++ u) * (x : ℤ) ≠
      (wordNumerator (t ++ u) : ℤ)) :
    (2 : ℤ) ^ (wordClock (repeatBlock (t ++ u) k ++ t) + 11) ≤
      |stammeringDenominator (t ++ u) * (x : ℤ) - (wordNumerator (t ++ u) : ℤ)| := by
  exact periodicWindow_abs_of_dvd
    (periodicWindow_prefix_dvd_guarded t u k x a hz hs hg) (sub_ne_zero.mpr hne)

theorem _root_.StrictBoundedRuns.periodicWindow_power_dvd_finite
    (z : List Letter) (k x : ℕ) (hz : z ≠ [])
    (hs : Successful (repeatBlock z k) x) :
    (2 : ℤ) ^ (k * wordClock z + 1) ∣
      stammeringDenominator z * (x : ℤ) - (wordNumerator z : ℤ) := by
  have hn := successful_endpoint (repeatBlock z k) x hs
  have hd := periodicWindow_pullback_dvd (periodicWindow_power_transport z k x hs)
    (periodicWindow_endpoint_dvd hz (by norm_num : (1 : ℕ) ≤ 11)
      (periodicWindow_native_two_dvd hn))
  simpa only [wordClock_repeatBlock, periodicWindowDefect] using hd

theorem _root_.StrictBoundedRuns.periodicWindow_power_dvd_guarded
    (z : List Letter) (k x : ℕ) (a : Letter) (hz : z ≠ [])
    (hs : Successful (repeatBlock z k) x)
    (hg : Guard a (walk (repeatBlock z k) x)) :
    (2 : ℤ) ^ (k * wordClock z + 11) ∣
      stammeringDenominator z * (x : ℤ) - (wordNumerator z : ℤ) := by
  have hd := periodicWindow_pullback_dvd (periodicWindow_power_transport z k x hs)
    (periodicWindow_endpoint_dvd hz (by norm_num : (11 : ℕ) ≤ 11)
      (periodicWindow_guard_eleven_dvd hg))
  simpa only [wordClock_repeatBlock, periodicWindowDefect] using hd

theorem _root_.StrictBoundedRuns.periodicWindow_power_bound_finite
    (z : List Letter) (k x : ℕ) (hz : z ≠ [])
    (hs : Successful (repeatBlock z k) x)
    (hne : stammeringDenominator z * (x : ℤ) ≠ (wordNumerator z : ℤ)) :
    (2 : ℤ) ^ (k * wordClock z + 1) ≤
      |stammeringDenominator z * (x : ℤ) - (wordNumerator z : ℤ)| := by
  exact periodicWindow_abs_of_dvd (periodicWindow_power_dvd_finite z k x hz hs)
    (sub_ne_zero.mpr hne)

theorem _root_.StrictBoundedRuns.periodicWindow_power_bound_guarded
    (z : List Letter) (k x : ℕ) (a : Letter) (hz : z ≠ [])
    (hs : Successful (repeatBlock z k) x)
    (hg : Guard a (walk (repeatBlock z k) x))
    (hne : stammeringDenominator z * (x : ℤ) ≠ (wordNumerator z : ℤ)) :
    (2 : ℤ) ^ (k * wordClock z + 11) ≤
      |stammeringDenominator z * (x : ℤ) - (wordNumerator z : ℤ)| := by
  exact periodicWindow_abs_of_dvd (periodicWindow_power_dvd_guarded z k x a hz hs hg)
    (sub_ne_zero.mpr hne)

end StrictBoundedRuns


namespace StrictBoundedRuns


theorem _root_.StrictBoundedRuns.macroscopicAClock_le_wordClock
    (w : List Letter) : macroscopicAClock w ≤ wordClock w := by
  unfold macroscopicAClock
  rw [(Christoffel.clocks_counts w).1]
  omega

theorem _root_.StrictBoundedRuns.macroscopicAClock_cons_A
    (w : List Letter) :
    macroscopicAClock (Letter.A :: w) = 11 + macroscopicAClock w := by
  simp only [macroscopicAClock, List.count_cons_self]
  omega

theorem _root_.StrictBoundedRuns.macroscopicAClock_cons_B
    (w : List Letter) :
    macroscopicAClock (Letter.B :: w) = macroscopicAClock w := by
  have hne : Letter.B ≠ Letter.A := by
    intro he
    cases he
  simp only [macroscopicAClock, List.count_cons_of_ne hne]

theorem _root_.StrictBoundedRuns.macroscopic_prefix_height
    (w : List Letter) (x : ℕ) (hs : Successful w x) :
    effectiveRunHeight (walk w x : ℝ) ≤
      effectiveRunHeight (x : ℝ) + alpha * (macroscopicAClock w : ℝ) := by
  induction w generalizing x with
  | nil => simp [walk, macroscopicAClock]
  | cons a w ih =>
      have htail := ih (step a x) (successful_tail hs)
      have hrow := guarded_height_step a x hs.2.1
      have hmove :
          effectiveRunHeight (step a x : ℝ) ≤
            effectiveRunHeight (x : ℝ) + heightRate a * (bitClock a : ℝ) := by
        simp only [effectiveRunHeight_eq]
        linarith only [hrow]
      cases a with
      | A =>
          rw [macroscopicAClock_cons_A, Nat.cast_add]
          change effectiveRunHeight (walk w (step Letter.A x) : ℝ) ≤
            effectiveRunHeight (x : ℝ) + alpha * ((11 : ℝ) + (macroscopicAClock w : ℝ))
          change effectiveRunHeight (step Letter.A x : ℝ) ≤
            effectiveRunHeight (x : ℝ) + alpha * 11 at hmove
          calc
            _ ≤ effectiveRunHeight (step Letter.A x : ℝ) +
                alpha * (macroscopicAClock w : ℝ) := htail
            _ ≤ (effectiveRunHeight (x : ℝ) + alpha * 11) +
                alpha * (macroscopicAClock w : ℝ) := add_le_add hmove le_rfl
            _ = _ := by ring
      | B =>
          rw [macroscopicAClock_cons_B]
          change effectiveRunHeight (walk w (step Letter.B x) : ℝ) ≤
            effectiveRunHeight (x : ℝ) + alpha * (macroscopicAClock w : ℝ)
          change effectiveRunHeight (step Letter.B x : ℝ) ≤
            effectiveRunHeight (x : ℝ) + (-beta) * 16 at hmove
          have hb : 0 ≤ beta := by norm_num [beta]
          have hle : effectiveRunHeight (step Letter.B x : ℝ) ≤
              effectiveRunHeight (x : ℝ) := by
            linarith only [hmove, hb]
          exact htail.trans (add_le_add hle le_rfl)

theorem _root_.StrictBoundedRuns.macroscopic_run_height
    (u v : List Letter) (a : Letter) (k x : ℕ)
    (hs : Successful (u ++ (repeatWord k a ++ v)) x) :
    ((bitClock a * k : ℕ) : ℝ) ≤
      effectiveRunHeight (x : ℝ) + alpha * (macroscopicAClock u : ℝ) := by
  have hp : Successful u x := successful_prefix hs
  have ht : Successful (repeatWord k a ++ v) (walk u x) :=
    successful_suffix hs
  have hr : Successful (repeatWord k a) (walk u x) :=
    successful_prefix ht
  have hc := effectiveRun_clock_le_height a k (walk u x) hr
  rw [wordClock_repeat] at hc
  exact hc.trans (macroscopic_prefix_height u x hp)

theorem _root_.StrictBoundedRuns.macroscopic_run_logb
    (u v : List Letter) (a : Letter) (k x : ℕ)
    (hs : Successful (u ++ (repeatWord k a ++ v)) x)
    (hx : 1 ≤ x) :
    ((bitClock a * k : ℕ) : ℝ) - alpha * (macroscopicAClock u : ℝ) - 14 ≤
      Real.logb 2 (x : ℝ) := by
  have hc := macroscopic_run_height u v a k x hs
  have hh := effectiveRunHeight_le_logb x hx
  linarith only [hc, hh]

theorem _root_.StrictBoundedRuns.macroscopic_run_clock_budget
    (u v : List Letter) (a : Letter) (k : ℕ) :
    macroscopicAClock u + bitClock a * k ≤
      wordClock (u ++ (repeatWord k a ++ v)) := by
  rw [wordClock_append, wordClock_append, wordClock_repeat]
  have hu := macroscopicAClock_le_wordClock u
  omega

theorem _root_.StrictBoundedRuns.macroscopic_run_coefficient
    (K t A L : ℝ) (hK : 0 ≤ K) (hbudget : A + t ≤ K)
    (hlarge : (13 / 1000 : ℝ) * K ≤ t)
    (hheight : t - alpha * A - 14 ≤ L) :
    (25 / 5867 : ℝ) * K - 14 ≤ L := by
  have ha : 0 ≤ alpha := by norm_num [alpha]
  have hA : A ≤ K - t := by linarith only [hbudget]
  have hmul := mul_le_mul_of_nonneg_left hA ha
  have hscale := mul_le_mul_of_nonneg_left hlarge (add_nonneg zero_le_one ha)
  have hc : (25 / 5867 : ℝ) ≤ (1 + alpha) * (13 / 1000) - alpha := by
    norm_num [alpha]
  have hcoeff := mul_le_mul_of_nonneg_right hc hK
  calc
    (25 / 5867 : ℝ) * K - 14 ≤
        ((1 + alpha) * (13 / 1000) - alpha) * K - 14 :=
      sub_le_sub_right hcoeff 14
    _ ≤ (1 + alpha) * t - alpha * K - 14 := by
      linarith only [hscale]
    _ ≤ t - alpha * A - 14 := by
      linarith only [hmul]
    _ ≤ L := hheight

theorem _root_.StrictBoundedRuns.macroscopic_run_corollary
    (w u v : List Letter) (a : Letter) (k x : ℕ)
    (hw : w = u ++ (repeatWord k a ++ v))
    (hs : Successful w x) (hx : 1 ≤ x)
    (hlarge : (13 / 1000 : ℝ) * (wordClock w : ℝ) ≤
      ((bitClock a * k : ℕ) : ℝ)) :
    (25 / 5867 : ℝ) * (wordClock w : ℝ) - 14 ≤ Real.logb 2 (x : ℝ) := by
  subst w
  have hbudget :
      (macroscopicAClock u : ℝ) + ((bitClock a * k : ℕ) : ℝ) ≤
        (wordClock (u ++ (repeatWord k a ++ v)) : ℝ) := by
    exact_mod_cast macroscopic_run_clock_budget u v a k
  exact macroscopic_run_coefficient _ _ _ _ (by positivity) hbudget hlarge
    (macroscopic_run_logb u v a k x hs hx)

end StrictBoundedRuns

open StrictBoundedRuns StrictBoundedRuns.Christoffel in
theorem solution
    (t u : List Letter) (k x : ℕ) (a : Letter) (hz : t ++ u ≠ [])
    (hs : Successful (repeatBlock (t ++ u) k ++ t) x)
    (hg : Guard a (walk (repeatBlock (t ++ u) k ++ t) x))
    (hne : stammeringDenominator (t ++ u) * (x : ℤ) ≠
      (wordNumerator (t ++ u) : ℤ)) :
    (2 : ℤ) ^ (wordClock (repeatBlock (t ++ u) k ++ t) + 11) ≤
      |stammeringDenominator (t ++ u) * (x : ℤ) - (wordNumerator (t ++ u) : ℤ)| := by
  exact StrictBoundedRuns.periodicWindow_prefix_bound_guarded t u k x a hz hs hg hne

end
