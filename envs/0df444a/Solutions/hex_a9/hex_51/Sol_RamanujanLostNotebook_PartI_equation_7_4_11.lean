-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_7_4_11
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-08T22:42:12.342324+00:00
-- url     : https://prove2.me/submissions/23080d67-e4e0-410e-9217-8bb0d0741c96

import Definitions.hex_bb.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07CFConverges
import Definitions.hex_e9.hex_fd.Def_RamanujanLostNotebook_PartI_ch07_ch07Continuants
import Definitions.hex_93.hex_27.Def_RamanujanLostNotebook_PartI_ch07_ch07Convergent
import Definitions.hex_d6.hex_4b.Def_RamanujanLostNotebook_PartI_ch07_ch07Poch
import Definitions.hex_00.hex_a9.Def_RamanujanLostNotebook_PartI_ch07_ch07PochConverges
import Definitions.hex_48.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07RR
import Definitions.hex_c8.hex_84.Def_RamanujanLostNotebook_PartI_ch07_ch07RRNumerator
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_89.hex_e8.Def_RNotes_P2M_PartI_entry_7_4_1_all_orders_aux
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_7_4_11`

Title: Rogers–Ramanujan all-order flat remainder.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Theorem (7.4.11), p. 195, eq. (7.4.11).
Follows from: only in part, from `RNotes.PartI.Chapter03.RRThetaBridge.F_eq_rrUnitC`. The product conjunct R(1,e^-x) = (q;q^5)(q^4;q^5)/((q^2;q^5)(q^3;q^5)) at q=e^-x is the case q=exp(-x) of `F_eq_rrUnitC` (with `Fapprox_tendsto_H_div_G` for convergence). The all-order flat remainder O(x^N) for every N is not in rnote; only `Entry_7_4_1_Proof.entry_7_4_1_cubic` at a=1 (o(x^3)). Confidence medium for the product part, none for the flat remainder.
Difference: rnote has no all-orders statement log(R/rho) - x/5 = O(x^N) for all N; the cubic theorem at a=1 gives only o(x^3).
Difference: rnote's product identity is for complex q with ‖q‖<1 (F q = rrUnitC q), so the node's real e^-x case needs q = exp(-x) cast to C and the identification of the real CF `Entry_7_4_1.R 1 x` with `F (exp (-x))` (unchecked); platform `ch07Poch 5 r x` and `ch07PochConverges 5 x` are not in rnote (poch ratios there are infinite products over complex q).
Difference: Positivity `0 < ch07RR 1 x` and `ch07CFConverges` for every x>0 are not stated in rnote in that form (R_converges gives existence of the limit for a>0).
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI
open Topology

/-- `ch07Poch k r x` is the real `(e^{-rx};e^{-kx})_∞`. -/
private lemma ch07Poch_eq_qPochR {k r : ℕ} (x : ℝ) (hx : 0 < x) (hk : 0 < k) :
    ch07Poch k r x =
      RNotes.PartI.Chapter02.qPochR (Real.exp (-(r : ℝ) * x))
        (Real.exp (-(k : ℝ) * x)) := by
  have hq0 : 0 < Real.exp (-(k : ℝ) * x) := Real.exp_pos _
  have hq1 : Real.exp (-(k : ℝ) * x) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hq : |Real.exp (-(k : ℝ) * x)| < 1 := by
    simpa [abs_of_pos hq0] using hq1
  have hcast := RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast
    (Real.exp (-(r : ℝ) * x)) (Real.exp (-(k : ℝ) * x)) hq
  have hre := congrArg Complex.re hcast
  simpa [ch07Poch, qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor,
    RNotes.PartI.Chapter03.poch] using hre.symm

/-- Positivity of the four residue products used in the product identity. -/
private lemma ch07Poch_pos {k r : ℕ} (x : ℝ) (hx : 0 < x) (hk : 0 < k)
    (hr : 0 < r) : 0 < ch07Poch k r x := by
  rw [ch07Poch_eq_qPochR x hx hk]
  apply RNotes.PartI.Chapter02.qPochR_pos
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    nlinarith
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    nlinarith

/-- The real continued fraction `R 1 x` is the RR unit product at `q = e^{-x}`. -/
private lemma R_one_eq_rrUnitR (x : ℝ) (hx : 0 < x) :
    RNotes.PartI.Chapter07.Entry_7_4_1.R 1 x =
      RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR (Real.exp (-x)) := by
  let q : ℝ := Real.exp (-x)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    dsimp [q]
    rw [Real.exp_lt_one_iff]
    linarith
  have hqabs : |q| < 1 := by simpa [abs_of_pos hq0] using hq1
  have hqnorm : ‖(q : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hqabs
  -- Cast the finite backward tails to the complex `cfTail`.
  have htail_cast : ∀ n k : ℕ,
      ((RNotes.PartI.Chapter07.Entry_7_4_1.tail 1 x n k : ℝ) : ℂ) =
        RNotes.PartI.Chapter03.cfTail (q : ℂ) n k := by
    intro n
    induction n with
    | zero =>
        intro k
        simp [RNotes.PartI.Chapter07.Entry_7_4_1.tail, RNotes.PartI.Chapter03.cfTail]
    | succ n ih =>
        intro k
        simp only [RNotes.PartI.Chapter07.Entry_7_4_1.tail,
          RNotes.PartI.Chapter03.cfTail]
        push_cast
        rw [ih (k + 1)]
        congr 1
        rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring_nf
  have hcast_fun : (fun n : ℕ =>
        ((1 / RNotes.PartI.Chapter07.Entry_7_4_1.tail 1 x n 0 : ℝ) : ℂ)) =
      fun n => RNotes.PartI.Chapter03.Fapprox (q : ℂ) n := by
    funext n
    rw [RNotes.PartI.Chapter03.Fapprox, ← htail_cast n 0]
    push_cast
    ring
  have htendstoC : Tendsto (fun n : ℕ =>
        ((1 / RNotes.PartI.Chapter07.Entry_7_4_1.tail 1 x n 0 : ℝ) : ℂ))
      atTop (nhds (RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC (q : ℂ))) := by
    rw [hcast_fun]
    have h := RNotes.PartI.Chapter03.RRConvergentBridge.Fapprox_tendsto_H_div_G (q : ℂ) hqnorm
    rwa [RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_eq_rrUnitC (q : ℂ) hqnorm] at h
  have htendstoR : Tendsto
      (fun n : ℕ => 1 / RNotes.PartI.Chapter07.Entry_7_4_1.tail 1 x n 0)
      atTop (nhds (RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR q)) := by
    rw [← Filter.tendsto_ofReal_iff]
    have hcast_rr : (RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR q : ℂ) =
        RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC (q : ℂ) :=
      RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast q hqabs
    rw [hcast_rr]
    exact htendstoC
  rw [RNotes.PartI.Chapter07.Entry_7_4_1.R]
  exact htendstoR.limUnder_eq

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Topology
theorem solution :
    (∀ x : ℝ, 0 < x → ch07PochConverges 5 x ∧ 0 < ch07RR 1 x ∧
      ch07CFConverges (ch07RRNumerator 1 x) (fun _ => 1) ((ch07RR 1 x : ℝ) : ℂ) ∧
      ch07RR 1 x = ch07Poch 5 1 x * ch07Poch 5 4 x /
        (ch07Poch 5 2 x * ch07Poch 5 3 x)) ∧
    ∀ N : ℕ, 1 ≤ N →
      (fun x : ℝ => Real.log (ch07RR 1 x / ((Real.sqrt 5 - 1) / 2)) - x / 5)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ N) := by
  constructor
  · intro x hx
    have hpoch : ch07PochConverges 5 x := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrpos : 0 < r := lt_of_lt_of_le (by norm_num) hr1
      constructor
      · have hq0 : 0 < Real.exp (-(5 : ℝ) * x) := Real.exp_pos _
        have hq1 : Real.exp (-(5 : ℝ) * x) < 1 := by
          rw [Real.exp_lt_one_iff]
          nlinarith
        have hq : ‖((Real.exp (-(5 : ℝ) * x) : ℝ) : ℂ)‖ < 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
          exact hq1
        exact RNotes.qPochhammer_converges
          ((Real.exp (-(r : ℝ) * x) : ℝ) : ℂ) ((Real.exp (-(5 : ℝ) * x) : ℝ) : ℂ) hq |>.multipliable
      · exact ch07Poch_pos x hx (by norm_num) hrpos
    refine ⟨hpoch, ?_, ?_, ?_⟩
    · have hb := Entry741AllOrders.p741bridge 1 x (by norm_num) hx
      rw [hb.1]
      exact Entry741AllOrders.p741R_pos 1 x (by norm_num) hx
    · have hb := Entry741AllOrders.p741bridge 1 x (by norm_num) hx
      rw [hb.1]
      exact hb.2
    · have hb := Entry741AllOrders.p741bridge 1 x (by norm_num) hx
      rw [hb.1, R_one_eq_rrUnitR x hx]
      unfold RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR
      rw [ch07Poch_eq_qPochR (k := 5) (r := 1) x hx (by norm_num),
        ch07Poch_eq_qPochR (k := 5) (r := 4) x hx (by norm_num),
        ch07Poch_eq_qPochR (k := 5) (r := 2) x hx (by norm_num),
        ch07Poch_eq_qPochR (k := 5) (r := 3) x hx (by norm_num)]
      have hpow : ∀ n : ℕ, (Real.exp (-x)) ^ n = Real.exp (-(n : ℝ) * x) := by
        intro n
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hpow 5, hpow 4, hpow 2, hpow 3]
      ring_nf
  · intro N hN
    have h := Entry741AllOrders.one_parameter_flat N
    have hlead : ch07Leading 1 = (Real.sqrt 5 - 1) / 2 := by
      unfold ch07Leading
      norm_num only [one_mul, mul_one]
      field_simp
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
    have hO : (fun x : ℝ => Real.log (ch07RR 1 x / ((Real.sqrt 5 - 1) / 2)) - x / 5)
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ N) := by
      apply h.isBigO.congr'
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : 0 < x := hx
        rw [ch07RLog, hlead]
      · exact EventuallyEq.rfl
    simpa [RNotes.PartI.Chapter07.Entry_7_4_1.atZeroPos] using hO

