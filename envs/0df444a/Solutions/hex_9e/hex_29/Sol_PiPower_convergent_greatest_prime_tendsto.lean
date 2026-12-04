-- Prove2me | solution 1 for PiPower.convergent_greatest_prime_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:04:41.176218+00:00
-- url     : https://prove2.me/submissions/1461c9ff-f7e0-4700-9c76-104e40ee1332

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_6b.hex_58.Thm_PiPower_greatest_prime_tendsto
open Filter GenContFract

namespace PiNormality.Convergents

private theorem not_terminated {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ¬(GenContFract.of x).TerminatedAt n := by
  intro h
  obtain ⟨r, hr⟩ := GenContFract.exists_rat_eq_of_terminates (v := x) ⟨n, h⟩
  exact hx.ne_rat r hr

private theorem integral_contsAux (x : ℝ) (n : ℕ) :
    ∃ c : GenContFract.Pair ℤ, (GenContFract.of x).contsAux n = c.map (↑) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · exact ⟨⟨1, 0⟩, by simp [contsAux, Pair.map]⟩
    · exact ⟨⟨⌊x⌋, 1⟩, by simp [contsAux, Pair.map, of_h_eq_floor]⟩
    · obtain ⟨p, hp⟩ := ih (n + 1) (by omega)
      cases hs : (GenContFract.of x).s.get? n with
      | none =>
        exact ⟨p, (contsAux_stable_of_terminated (n + 1).le_succ hs).trans hp⟩
      | some gp =>
        obtain ⟨pp, hpp⟩ := ih n (by omega)
        obtain ⟨ha, z, hb⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
        refine ⟨⟨z * p.a + pp.a, z * p.b + pp.b⟩, ?_⟩
        rw [contsAux_recurrence hs hpp hp, ha, hb]
        simp [Pair.map]

private theorem integral_conts (x : ℝ) (n : ℕ) :
    ∃ a b : ℤ, (GenContFract.of x).nums n = (a : ℝ) ∧
      (GenContFract.of x).dens n = (b : ℝ) := by
  obtain ⟨c, hc⟩ := integral_contsAux x (n + 1)
  rw [← nth_cont_eq_succ_nth_contAux] at hc
  exact ⟨c.a, c.b, congrArg Pair.a hc, congrArg Pair.b hc⟩

/-- For an irrational, the continuant denominator is already reduced. -/
private theorem den_eq {x : ℝ} (hx : Irrational x) (n : ℕ) :
    ((x.convergent n).den : ℝ) = (GenContFract.of x).dens n := by
  obtain ⟨a, b, ha, hb⟩ := integral_conts x n
  obtain ⟨c, d, hc, hd⟩ := integral_conts x (n + 1)
  have hdet := (SimpContFract.of x).determinant (not_terminated hx n)
  change (GenContFract.of x).nums n * (GenContFract.of x).dens (n + 1) -
    (GenContFract.of x).dens n * (GenContFract.of x).nums (n + 1) = _ at hdet
  rw [ha, hb, hc, hd] at hdet
  have hdet' : a * d - b * c = (-1 : ℤ) ^ (n + 1) := by exact_mod_cast hdet
  have hcop : IsCoprime a b := by
    refine ⟨d * (-1) ^ (n + 1), -c * (-1) ^ (n + 1), ?_⟩
    calc
      _ = (a * d - b * c) * (-1) ^ (n + 1) := by ring
      _ = 1 := by rw [hdet', ← mul_pow]; simp
  have hpos : 0 < b := by
    have h := GenContFract.succ_nth_fib_le_of_nth_den (n := n)
      (Or.inr (not_terminated hx (n - 1)))
    rw [hb] at h
    have h' : (0 : ℝ) < Nat.fib (n + 1) := by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
    exact_mod_cast h'.trans_le h
  have hconv : x.convergent n = (a : ℚ) / b := by
    apply Rat.cast_injective (α := ℝ)
    rw [← Real.convs_eq_convergent, GenContFract.conv_eq_num_div_den, ha, hb]
    norm_cast
  rw [hconv, hb]
  exact_mod_cast Rat.den_div_eq_of_coprime hpos (Int.isCoprime_iff_nat_coprime.mp hcop)

/-- Reduced denominators of the regular continued fraction of an irrational tend to infinity. -/
theorem den_tendsto {x : ℝ} (hx : Irrational x) :
    Tendsto (fun n => (x.convergent n).den) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  filter_upwards [eventually_ge_atTop (max B 5)] with n hn
  have h := GenContFract.succ_nth_fib_le_of_nth_den (n := n)
    (Or.inr (not_terminated hx (n - 1)))
  rw [← den_eq hx n] at h
  calc
    B ≤ n := (le_max_left _ _).trans hn
    _ ≤ Nat.fib (n + 1) := (Nat.le_fib_self ((le_max_right _ _).trans hn)).trans Nat.fib_le_fib_succ
    _ ≤ (x.convergent n).den := by exact_mod_cast h

/-- The numerator and reduced denominator of each convergent give the inverse-square bound. -/
theorem error_le {x : ℝ} (hx : Irrational x) (n : ℕ) :
    |x - ((x.convergent n).num : ℝ) / (x.convergent n).den| ≤
      ((x.convergent n).den : ℝ) ^ (-(2 : ℝ)) := by
  have hp : (0 : ℝ) < (x.convergent n).den := by exact_mod_cast (x.convergent n).pos
  have hmono := GenContFract.of_den_mono (v := x) (n := n)
  have h := GenContFract.abs_sub_convs_le (not_terminated hx n)
  rw [Real.convs_eq_convergent, ← den_eq hx n] at h
  rw [← den_eq hx n] at hmono
  rw [← Rat.cast_def, Real.rpow_neg hp.le, Real.rpow_two, ← one_div]
  apply h.trans
  apply one_div_le_one_div_of_le (sq_pos_of_pos hp)
  rw [sq]
  exact mul_le_mul_of_nonneg_left hmono hp.le

end PiNormality.Convergents
open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution :
    Tendsto (fun k => (Real.pi.convergent k).den.maxPrimeFac) atTop atTop := by
  apply greatest_prime_tendsto (p := fun k => (Real.pi.convergent k).num)
    (PiNormality.Convergents.den_tendsto irrational_pi) (δ := 1) (by norm_num)
  exact Eventually.of_forall fun n => by
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using PiNormality.Convergents.error_le irrational_pi n
