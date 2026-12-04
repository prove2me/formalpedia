-- Prove2me | solution 1 for StrictBoundedRuns.existsUnique_successful_clockCutoff
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-03T15:36:16.637148+00:00
-- url     : https://prove2.me/submissions/994903f5-5ab9-4695-b3a3-37d666095265

import Mathlib
import Definitions.hex_09.hex_68.Def_collatzStrictBoundedRunsEscape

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


def IsClockCutoff (h : ℕ) (w : List Letter) : Prop :=
  h ≤ wordClock w ∧
    ∀ u : List Letter, List.IsPrefix u w → u ≠ w → wordClock u < h

theorem isClockCutoff_zero_iff (w : List Letter) :
    IsClockCutoff 0 w ↔ w = [] := by
  constructor
  · intro hw
    by_contra hne
    have hlt := hw.2 [] List.nil_prefix (fun he => hne he.symm)
    change 0 < 0 at hlt
    omega
  · rintro rfl
    constructor
    · simp [wordClock]
    · intro u hp hne
      exact False.elim (hne (List.eq_nil_of_prefix_nil hp))

theorem isClockCutoff_nil_iff (h : ℕ) :
    IsClockCutoff h [] ↔ h = 0 := by
  constructor
  · intro hh
    have hle := hh.1
    change h ≤ 0 at hle
    omega
  · rintro rfl
    exact (isClockCutoff_zero_iff []).2 rfl

theorem isClockCutoff_cons_iff
    (h : ℕ) (a : Letter) (w : List Letter) :
    IsClockCutoff h (a :: w) ↔
      0 < h ∧ IsClockCutoff (h - bitClock a) w := by
  constructor
  · intro hw
    have hpos : 0 < h := by
      have hlt := hw.2 [] List.nil_prefix (by simp)
      simpa only [wordClock] using hlt
    refine ⟨hpos, ?_⟩
    constructor
    · have hle := hw.1
      change h ≤ bitClock a + wordClock w at hle
      omega
    · intro u hu hne
      have hp : List.IsPrefix (a :: u) (a :: w) :=
        List.cons_prefix_cons.mpr ⟨rfl, hu⟩
      have hlt := hw.2 (a :: u) hp (by
        intro he
        exact hne (List.cons.inj he).2)
      change bitClock a + wordClock u < h at hlt
      omega
  · rintro ⟨hpos, hw⟩
    constructor
    · have hle := hw.1
      change h ≤ bitClock a + wordClock w
      omega
    · intro u hu hne
      rcases List.prefix_cons_iff.mp hu with rfl | ⟨v, rfl, hv⟩
      · simpa only [wordClock] using hpos
      · have hvne : v ≠ w := by
          intro he
          apply hne
          rw [he]
        have hlt := hw.2 v hv hvne
        change bitClock a + wordClock v < h
        omega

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

theorem exists_clockCutoff_prefix
    {h : ℕ} {w : List Letter} (hw : h ≤ wordClock w) :
    ∃ u : List Letter, IsClockCutoff h u ∧ List.IsPrefix u w := by
  induction w generalizing h with
  | nil =>
      change h ≤ 0 at hw
      have hzero : h = 0 := by omega
      subst h
      exact ⟨[], (isClockCutoff_zero_iff []).2 rfl, List.prefix_rfl⟩
  | cons a w ih =>
      by_cases hzero : h = 0
      · subst h
        exact ⟨[], (isClockCutoff_zero_iff []).2 rfl, List.nil_prefix⟩
      · have htail : h - bitClock a ≤ wordClock w := by
          change h ≤ bitClock a + wordClock w at hw
          omega
        rcases ih (h := h - bitClock a) htail with ⟨u, hu, hup⟩
        refine ⟨a :: u, ?_, List.cons_prefix_cons.mpr ⟨rfl, hup⟩⟩
        exact (isClockCutoff_cons_iff h a u).2 ⟨by omega, hu⟩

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

def r17Multiplier : Letter → ℝ
  | .A => 2187 / 2048
  | .B => 59049 / 65536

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

end StrictBoundedRuns

open StrictBoundedRuns in
theorem solution
    {h x : ℕ}
    (hex : ∃ w : List Letter, Successful w x ∧ h ≤ wordClock w) :
    ∃! w : List Letter, w ∈ clockCutoffWords h ∧ Successful w x := by
  exact StrictBoundedRuns.existsUnique_successful_clockCutoff hex

end
