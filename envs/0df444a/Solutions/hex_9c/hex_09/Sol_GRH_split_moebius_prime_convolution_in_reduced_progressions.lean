-- Prove2me | solution 1 for GRH.split_moebius_prime_convolution_in_reduced_progressions
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T07:57:18.218861+00:00
-- url     : https://prove2.me/submissions/8d426b34-01fc-46d3-ac6a-17a88a357786

import Definitions.hex_9e.hex_07.Def_GRH_MoebiusLogMoments
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology ArithmeticFunction GRH.LogarithmicMoebius
open GRH.LogMoments
open scoped Classical

/- The reduced-class convolution and unweighting argument are from the fixed-modulus proof.
https://prove2.me/submissions/0e0662ae-ea84-4eff-8b41-859f42ec5397 -/
private noncomputable def logMu : ArithmeticFunction ℝ :=
  ⟨fun n => (ArithmeticFunction.moebius n : ℝ)*Real.log n,by simp⟩

private theorem logConvolution : logMu = -((ArithmeticFunction.moebius : ArithmeticFunction ℝ)*vonMangoldt) := by
  have e : logMu*(ArithmeticFunction.zeta : ArithmeticFunction ℝ) = -vonMangoldt := by
    ext n
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    exact ArithmeticFunction.sum_moebius_mul_log_eq
  calc
    logMu = (logMu*(ArithmeticFunction.zeta : ArithmeticFunction ℝ))*(ArithmeticFunction.moebius : ArithmeticFunction ℝ) := by
      rw [mul_assoc,ArithmeticFunction.coe_zeta_mul_coe_moebius,mul_one]
    _ = _ := by rw [e]; ring

/- Divisor-pair reindexing follows the public exact remainder proof
https://prove2.me/submissions/d3678297-aaf8-42d1-8177-c9a80f031779 . -/
private theorem weighted_convolution (n : ℕ) (w : ℕ → ℝ) (f g : ArithmeticFunction ℝ) :
    (∑ k ∈ Ioc 0 n, w k * (f * g) k) =
    ∑ d ∈ Ioc 0 n, f d * ∑ e ∈ Ioc 0 (n / d), w (d * e) * g e := by
  classical
  let box := (Ioc 0 n) ×ˢ (Ioc 0 n)
  calc
    _ = ∑ k ∈ Ioc 0 n, ∑ p ∈ box, if p.1 * p.2 = k then
          w (p.1 * p.2) * (f p.1 * g p.2) else 0 := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hk0, hkn⟩ := mem_Ioc.mp hk
      rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_eq_prod_filter_of_le hk0.ne' hkn,
        mul_sum, ← sum_filter]
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2]
    _ = ∑ p ∈ box, if p.1 * p.2 ≤ n then w (p.1 * p.2) * (f p.1 * g p.2) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      have hp' := mem_product.mp hp
      have hpos := Nat.mul_pos (mem_Ioc.mp hp'.1).1 (mem_Ioc.mp hp'.2).1
      simp [mem_Ioc, hpos]
    _ = _ := by
      rw [show box = _ from rfl, sum_product]
      refine sum_congr rfl fun d hd => ?_
      have hd0 := (mem_Ioc.mp hd).1
      rw [mul_sum]
      have heq : (Ioc 0 (n / d)) = (Ioc 0 n).filter (fun e => d * e ≤ n) := by
        ext e
        simp only [mem_Ioc, mem_filter]
        rw [Nat.le_div_iff_mul_le hd0, Nat.mul_comm e d]
        constructor
        · rintro ⟨he, h⟩
          exact ⟨⟨he, ((Nat.le_div_iff_mul_le hd0).mpr (by simpa [Nat.mul_comm] using h)).trans
            (Nat.div_le_self n d)⟩, h⟩
        · rintro ⟨⟨he, _⟩, h⟩
          exact ⟨he, h⟩
      rw [heq, sum_filter]
      apply sum_congr rfl
      intro e _
      dsimp only
      split_ifs <;> ring

private theorem productRow {q : ℕ} (a : (ZMod q)ˣ) (d m : ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 m, (if ((d*n : ℕ) : ZMod q) = (a : ZMod q) then (1:ℝ) else 0)*g n) =
    if IsUnit (d : ZMod q) then ∑ n ∈ Ioc 0 m, if (n:ZMod q)=(divided a d : ZMod q) then g n else 0 else 0 := by
  classical
  by_cases h : IsUnit (d : ZMod q)
  · rw [if_pos h]
    apply sum_congr rfl
    intro n _
    have eq : ((d*n : ℕ) : ZMod q) = (a : ZMod q) ↔ (n : ZMod q) = (divided a d : ZMod q) := by
      have lemma_u (u : (ZMod q)ˣ) : (u:ZMod q)*(n:ZMod q) = a ↔
          (n:ZMod q) = (↑u⁻¹:ZMod q)*(a:ZMod q) := by
        constructor
        · intro he
          calc
            _ = (↑u⁻¹ : ZMod q)*(↑u*(n:ZMod q)) := by simp [← mul_assoc]
            _ = _ := by rw [he]
        · intro he
          rw [he,← mul_assoc]
          simp
      simpa only [Nat.cast_mul,divided,dif_pos h,Units.val_mul,h.unit_spec] using lemma_u h.unit
    by_cases he : ((d*n : ℕ) : ZMod q) = (a : ZMod q)
    · simp [he,eq.mp he]
    · rw [if_neg he,if_neg (mt eq.mpr he),zero_mul]
  · rw [if_neg h]
    apply sum_eq_zero
    intro n _
    have e : ((d*n : ℕ) : ZMod q) ≠ (a : ZMod q) := by
      intro he
      rw [Nat.cast_mul] at he
      exact h (IsUnit.mul_iff.mp (he.symm ▸ a.isUnit)).1
    rw [if_neg e,zero_mul]

private noncomputable def early (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ D then (moebius n:ℝ) else 0, by simp⟩

private noncomputable def late (D : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if D < n then (moebius n:ℝ) else 0, by simp⟩

private theorem cut (D : ℕ) : (moebius : ArithmeticFunction ℝ) = early D + late D := by
  ext n
  change (moebius n:ℝ) = (if n ≤ D then (moebius n:ℝ) else 0) + (if D<n then (moebius n:ℝ) else 0)
  by_cases h : n ≤ D
  · simp [h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

private theorem intervalSplit {d m : ℕ} (h : d ≤ m) (f : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 m, if d < n then f n else 0) =
    (∑ n ∈ Ioc 0 m, f n) - ∑ n ∈ Ioc 0 d, f n := by
  classical
  have lo : (Ioc 0 m).filter (fun n => ¬d < n) = Ioc 0 d := by
    ext n; simp only [mem_filter,mem_Ioc,not_lt];omega
  have both := sum_filter_add_sum_filter_not (Ioc 0 m) (fun n => d < n) f
  rw [lo,sum_filter] at both
  linarith only [both]

theorem solution (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (N Y : ℕ) (hY : 0 < Y) :
    let D := N/Y
    |residueLog (a : ZMod q) N| ≤
      ((N : ℝ)/q.totient) * |GRH.reducedMoebiusHarmonic q D| +
      (∑ d ∈ Ioc 0 D, |psi (divided a d : ZMod q) (N/d) - (N:ℝ)/d/q.totient|) +
      ∑ e ∈ Ioc 0 Y, ArithmeticFunction.vonMangoldt e *
        (|residue (divided a e : ZMod q) (N/e)| + |residue (divided a e : ZMod q) D|) := by
  classical
  let D := N/Y
  let w := fun n : ℕ => if (n:ZMod q)=(a:ZMod q) then (1:ℝ) else 0
  let f := fun d : ℕ => if IsUnit (d:ZMod q) then (moebius d:ℝ) else 0
  let v := fun d : ℕ => psi (divided a d : ZMod q) (N/d)
  let main := fun d : ℕ => (N:ℝ)/d/q.totient
  let tail := fun e : ℕ => if IsUnit (e:ZMod q) then
    residue (divided a e : ZMod q) (N/e) - residue (divided a e : ZMod q) D else 0
  let eval := fun (F : ArithmeticFunction ℝ) => ∑ n ∈ Ioc 0 N, w n*F n
  have convertLog : residueLog (a:ZMod q) N = -eval ((moebius : ArithmeticFunction ℝ)*vonMangoldt) := by
    calc
      _ = eval logMu := by
        apply sum_congr rfl
        intro n _
        dsimp [w,logMu]
        split_ifs <;> simp
      _ = _ := by simp [eval,logConvolution,sum_neg_distrib]
  have splitConv : eval ((moebius : ArithmeticFunction ℝ)*vonMangoldt) =
      eval (early D*vonMangoldt) + eval (vonMangoldt*late D) := by
    rw [cut D,add_mul,mul_comm (late D)]
    simp [eval,mul_add,sum_add_distrib]
  have earlySum : eval (early D*vonMangoldt) = ∑ d ∈ Ioc 0 D, f d*v d := by
    change (∑ n ∈ Ioc 0 N, w n*(early D*vonMangoldt) n) = _
    rw [weighted_convolution]
    have I : Ioc 0 D=(Ioc 0 N).filter (fun d => d ≤ D) := by
      ext d;simp only [mem_Ioc,mem_filter];have := Nat.div_le_self N Y;dsimp [D];omega
    rw [I,sum_filter]
    apply sum_congr rfl
    intro d _
    rw [show (∑ n ∈ Ioc 0 (N/d), w (d*n)*vonMangoldt n) = _ from productRow a d _ vonMangoldt]
    by_cases hu : IsUnit (d:ZMod q) <;> by_cases hd : d ≤ D <;> simp [early,f,v,psi,hu,hd]
  have lateSum : eval (vonMangoldt*late D) = ∑ e ∈ Ioc 0 Y, vonMangoldt e * tail e := by
    change (∑ n ∈ Ioc 0 N, w n*(vonMangoldt*late D) n) = _
    rw [weighted_convolution]
    let term := fun e : ℕ => vonMangoldt e * (∑ n ∈ Ioc 0 (N/e), w (e*n)*late D n)
    change (∑ e ∈ Ioc 0 N, term e) = _
    have zeroLate (e : ℕ) (h : N/e ≤ D) : term e=0 := by
      have z : (∑ n ∈ Ioc 0 (N/e), w (e*n)*late D n)=0 := by
        apply sum_eq_zero
        intro n hn
        simp [late,not_lt.mpr ((mem_Ioc.mp hn).2.trans h)]
      simp [term,z]
    have row (e : ℕ) (he : e ∈ Ioc 0 Y) : term e = vonMangoldt e * tail e := by
      have h : D ≤ N/e := Nat.div_le_div_left (mem_Ioc.mp he).2 (mem_Ioc.mp he).1
      apply congrArg (vonMangoldt e * ·)
      rw [show (∑ n ∈ Ioc 0 (N/e), w (e*n)*late D n)=_ from productRow a e _ (late D)]
      by_cases u : IsUnit (e:ZMod q)
      · simp only [tail,if_pos u]
        unfold residue
        rw [← intervalSplit (d:=D) h]
        apply sum_congr rfl
        intro n _
        dsimp [late]
        split_ifs <;> rfl
      · simp [u,tail]
    have extSum (Z : ℕ) (hZ : Z ≤ max N Y) (z : ∀ e ∈ Ioc 0 (max N Y), Z < e → term e=0) :
        (∑ e ∈ Ioc 0 Z, term e) = ∑ e ∈ Ioc 0 (max N Y), term e := by
      apply sum_subset (by intro e he; exact mem_Ioc.mpr ⟨(mem_Ioc.mp he).1,(mem_Ioc.mp he).2.trans hZ⟩)
      intro e he hn
      exact z e he (by have := (mem_Ioc.mp he).1; simp only [mem_Ioc,not_and] at hn;omega)
    rw [extSum N (le_max_left ..) (fun e _ he => zeroLate e (by rw [Nat.div_eq_of_lt he];exact Nat.zero_le D)),
        ← extSum Y (le_max_right ..) (fun e _ he => zeroLate e (Nat.div_le_div_left he.le hY))]
    exact sum_congr rfl row
  have hmain : ∑ d ∈ Ioc 0 D, f d*main d =
      ((N:ℝ)/q.totient)*GRH.reducedMoebiusHarmonic q D := by
    unfold GRH.reducedMoebiusHarmonic
    rw [mul_sum]
    apply sum_congr rfl
    intro d _
    by_cases h : IsUnit (d:ZMod q) <;> simp only [f,main,h,if_true,if_false,zero_mul,mul_zero]
    ring
  have hab (d : ℕ) : |f d| ≤ 1 := by
    dsimp [f]
    split_ifs
    · exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
    · norm_num
  have earlyCap : |∑ d ∈ Ioc 0 D, f d*v d| ≤
      ((N:ℝ)/q.totient)*|GRH.reducedMoebiusHarmonic q D| + ∑ d ∈ Ioc 0 D, |v d-main d| := by
    have e : (∑ d ∈ Ioc 0 D, f d*v d) = (∑ d ∈ Ioc 0 D, f d*main d) +
        ∑ d ∈ Ioc 0 D, f d*(v d-main d) := by simp only [mul_sub,sum_sub_distrib];ring
    rw [e]
    apply (abs_add_le ..).trans
    apply add_le_add
    · rw [hmain,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/q.totient)]
    · apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum (fun d _ => by rw [abs_mul];exact mul_le_of_le_one_left (abs_nonneg _) (hab d))
  rw [convertLog,splitConv,earlySum,lateSum,abs_neg]
  apply (abs_add_le ..).trans (add_le_add earlyCap ?_)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e _
  rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]
  apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
  by_cases hu : IsUnit (e:ZMod q)
  · simpa only [tail,if_pos hu] using abs_sub (residue (divided a e : ZMod q) (N/e)) (residue (divided a e : ZMod q) D)
  · simp only [tail,if_neg hu,abs_zero]
    positivity
