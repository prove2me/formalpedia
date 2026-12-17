-- Prove2me | solution 1 for brocard_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @Tariolle
-- created : 2026-12-17T08:32:09.257764+00:00
-- url     : https://prove2.me/submissions/90defde1-f4b6-4974-b3bd-5952c01061c2

import Definitions.hex_0a.hex_d1.Def_OAI_NumberTheory_Beal_Numerics_Raw
import Definitions.hex_6c.hex_8a.Def_OAI_NumberTheory_Beal_Numerics_Interval
import Definitions.hex_e4.hex_2b.Def_OAI_NumberTheory_Beal_Numerics_Exp
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- inlined from BrocardEndpoint
open Real

/- Numerical endpoint only: the spectral-height input is not used in this file. -/

/-- The elementary lower bound log(n!) ≥ n (log n - 1). -/
private theorem brocard_fact_log (n : ℕ) :
    (n:ℝ) * (log (n:ℝ) - 1) ≤ log (n.factorial:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne')]
    by_cases hn : n = 0
    · subst n
      simp
    have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hv : 0 < (n:ℝ) + 1 := by positivity
    have hb := Real.log_le_sub_one_of_pos (div_pos hv hn')
    rw [Real.log_div hv.ne' hn'.ne'] at hb
    have hd := mul_le_mul_of_nonneg_right hb hn'.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hn'.ne'] at hd
    rw [Nat.cast_succ]
    linarith only [hd, ih]

private theorem brocard_log_primorial (n : ℕ) :
    log (primorial n) ≤ 1.388 * n := by
  have hp : (0:ℝ) < primorial n := by exact_mod_cast primorial_pos n
  have hc : (primorial n:ℝ) ≤ (4:ℝ) ^ n := by exact_mod_cast primorial_le_four_pow n
  have hb := Real.log_le_log hp hc
  rw [Real.log_pow] at hb
  have hu : log 4 ≤ (1.388 : ℝ) :=
    OAI.NumberTheory.Beal.Numerics.P.le
        (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 4)) (nat_lit 72)
          (nat_lit 383123885216472214589586756787577295904684780545900543)
          { l := { n := Int.ofNat (nat_lit 1636647506585939924452), d := nat_lit 1180591620717411303424 },
            u := { n := Int.ofNat (nat_lit 1636647506585939924454), d := nat_lit 1180591620717411303424 } }
          (Eq.refl true))
        (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 1388) true (nat_lit 3)) (Eq.refl true)
  rw [mul_comm (1.388:ℝ)]
  exact hb.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n))

private theorem brocard_log_binomial (n : ℕ) :
    log ((n.choose (n/2) * (n+1):ℕ):ℝ) ≤ 0.695 * n + 14 := by
  have hp : (0:ℝ) < n.choose (n/2) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have hc : (n.choose (n/2):ℝ) ≤ (2:ℝ) ^ n := by
    exact_mod_cast Nat.choose_le_two_pow n (n/2)
  have hb := Real.log_le_log hp hc
  rw [Real.log_pow] at hb
  have hu : log 2 ≤ (0.694 : ℝ) :=
    OAI.NumberTheory.Beal.Numerics.P.le
        (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 2)) (nat_lit 72)
          (nat_lit 95780971304118053647396689196894323976171195136475135)
          { l := { n := Int.ofNat (nat_lit 818323753292969962226), d := nat_lit 1180591620717411303424 },
            u := { n := Int.ofNat (nat_lit 818323753292969962227), d := nat_lit 1180591620717411303424 } }
          (Eq.refl true))
        (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 694) true (nat_lit 3)) (Eq.refl true)
  have h2 := hb.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n))
  have hv : 0 < (n:ℝ) + 1 := by positivity
  have hi := Real.log_le_sub_one_of_pos (div_pos hv (by norm_num : (0:ℝ) < 1000000))
  rw [Real.log_div hv.ne' (by norm_num)] at hi
  have ht : log 1000000 ≤ (14 : ℝ) :=
    OAI.NumberTheory.Beal.Numerics.P.le
        (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 1000000)) (nat_lit 72)
          (nat_lit 6582018229284824168619876730229402019930943462534319453394436095)
          { l := { n := Int.ofNat (nat_lit 16310476000665549703526), d := nat_lit 1180591620717411303424 },
            u := { n := Int.ofNat (nat_lit 16310476000665549703574), d := nat_lit 1180591620717411303424 } }
          (Eq.refl true))
        (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 14)) (Eq.refl true)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.log_mul hp.ne' hv.ne']
  linarith only [h2, hi, ht, Nat.cast_nonneg (α := ℝ) n]

section
open Real

theorem solution {n X : ℕ} (hn : 1000000 ≤ n) (hx : 0 < X)
    (hf : n.factorial = 4 * (X * (X+1))) :
    2 * (max (log ((X+1:ℕ):ℝ) / 3) 10 + 2.333) + 0.928 * log (primorial n) +
      0.536 * log ((n.choose (n/2) * (n+1):ℕ):ℝ) + 1.392 * log 3 <
    0.464 * (log X + log ((X+1:ℕ):ℝ)) := by
  have hn' : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hlog : (13.8:ℝ) ≤ log n :=
    le_trans (OAI.NumberTheory.Beal.Numerics.P.le (OAI.NumberTheory.Beal.Numerics.P.sci (nat_lit 138) true (nat_lit 1))
          (OAI.NumberTheory.Beal.Numerics.P.log (OAI.NumberTheory.Beal.Numerics.P.natCast (nat_lit 1000000)) (nat_lit 72)
            (nat_lit 6582018229284824168619876730229402019930943462534319453394436095)
            { l := { n := Int.ofNat (nat_lit 16310476000665549703526), d := nat_lit 1180591620717411303424 },
              u := { n := Int.ofNat (nat_lit 16310476000665549703574), d := nat_lit 1180591620717411303424 } }
            (Eq.refl true))
          (Eq.refl true) : (13.8:ℝ) ≤ log 1000000)
      (Real.log_le_log (by norm_num) hn')
  have hf' : (n.factorial:ℝ) = 4 * (X * ((X+1:ℕ):ℝ)) := by exact_mod_cast hf
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast Nat.succ_le_of_lt hx
  have hxp : (0:ℝ) < X := by exact_mod_cast hx
  have hyp : (0:ℝ) < ((X+1:ℕ):ℝ) := by positivity
  have h1 := brocard_fact_log n
  rw [hf', Real.log_mul (by norm_num) (mul_pos hxp hyp).ne',
    Real.log_mul hxp.ne' hyp.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have hxy : 12.8 * (n:ℝ) - 3 ≤ log X + log ((X+1:ℕ):ℝ) := by
    linarith only [h1,h2,h3]
  have hyx : log ((X+1:ℕ):ℝ) ≤ 1 + log X := by
    have hle : ((X+1:ℕ):ℝ) ≤ 2 * X := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hx']
    have hle' := Real.log_le_log hyp hle
    rw [Real.log_mul (by norm_num) hxp.ne'] at hle'
    linarith only [hle', Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hmy : max (log ((X+1:ℕ):ℝ) / 3) 10 ≤ log ((X+1:ℕ):ℝ) / 3 + 10 := by
    have hny := Real.log_nonneg (by exact_mod_cast Nat.succ_pos X : (1:ℝ) ≤ ((X+1:ℕ):ℝ))
    exact max_le (by linarith only) (by linarith only [hny])
  linarith only [hn', hxy, hyx, hmy, brocard_log_primorial n,
    brocard_log_binomial n, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

end
