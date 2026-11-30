-- Prove2me | solution 1 for GRH.uniform_square_divisor_block_error_for_balanced_moebius
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T21:39:49.815833+00:00
-- url     : https://prove2.me/submissions/3b80ed7f-43bd-4a49-a653-3970ad5e27d7

import Definitions.hex_06.hex_d1.Def_GRH_SquareDivisorSieve
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset GRH.BalancedMoebius GRH.RoughMoebiusPairs GRH.SquareDivisorSieve
open scoped Classical

private noncomputable def countR (q v M : ℕ) := ((Ioc 0 M).filter (fun r => r ≡ v [MOD q])).card

private theorem countedPeriod {q : ℕ} (hq : 0<q) (v t : ℕ) : countR q v (q*t)=t := by
  have hq' : (0:ℚ)<q := by exact_mod_cast hq
  have h := Nat.Ioc_filter_modEq_card 0 (q*t) hq v
  have id : (((q*t:ℕ):ℚ)-v)/q=((0:ℚ)-v)/q+t := by
    push_cast
    field_simp
    ring
  rw [id,Int.floor_add_natCast] at h
  have eq : ((countR q v (q*t):ℕ):ℤ)=t := by
    simpa [countR,add_sub_cancel_left] using h
  exact_mod_cast eq

private theorem countMono (q v A B : ℕ) (le : A ≤ B) : countR q v A ≤ countR q v B :=
  card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right le))

private noncomputable def pairMain (q N d e : ℕ) : ℝ :=
  if IsUnit (d:ZMod q) ∧ IsUnit (e:ZMod q) then (N:ℝ)/((d:ℝ)*e*q) else 0

private theorem nonunitCount (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (N d e : ℕ) (h : ¬(IsUnit (d:ZMod q) ∧ IsUnit (e:ZMod q))) :
    GRH.moebiusProgressionCount q a N d e = 0 := by
  unfold GRH.moebiusProgressionCount
  have empty : ((Ioc 0 (N/(d*e))).filter (fun r => ((d*e*r:ℕ):ZMod q)=a))=∅ := by
    apply filter_eq_empty_iff.mpr
    intro r _ hr
    have hu : IsUnit (((d:ZMod q)*e)*r) := by simpa only [←Nat.cast_mul,hr] using ha
    exact h (IsUnit.mul_iff.mp (isUnit_of_mul_isUnit_left hu))
  rw [empty]
  norm_num

private theorem countError (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (N d e : ℕ) (hd : 0<d) (he : 0<e) :
    |GRH.moebiusProgressionCount q a N d e - pairMain q N d e| ≤ 1 := by
  by_cases hu : IsUnit (d:ZMod q) ∧ IsUnit (e:ZMod q)
  · let u := (hu.1.mul hu.2).unit
    let b : ZMod q := (↑u⁻¹:ZMod q)*a
    have eqr (r : ℕ) : ((d*e*r:ℕ):ZMod q)=a ↔ r ≡ b.val [MOD q] := by
      rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,Nat.cast_mul,Nat.cast_mul]
      change (↑u:ZMod q)*r=a ↔ (r:ZMod q)=↑u⁻¹*a
      constructor
      · intro h;rw [←h,←mul_assoc];simp
      · intro h;rw [h,←mul_assoc];simp
    let M := N/(d*e)
    let t := M/q
    have lower : q*t≤ M := Nat.mul_div_le M q
    have higher : M≤q*(t+1) := (Nat.lt_mul_div_succ M (NeZero.pos q)).le
    have cc0 := countMono q b.val _ _ lower
    have cc1 := countMono q b.val _ _ higher
    rw [countedPeriod (NeZero.pos q)] at cc0 cc1
    have low : (t:ℝ)≤ countR q b.val M := by exact_mod_cast cc0
    have high : (countR q b.val M:ℝ)≤ (t:ℝ)+1 := by exact_mod_cast cc1
    have prod : 0<d*e*q := Nat.mul_pos (Nat.mul_pos hd he) (NeZero.pos q)
    have hp : (0:ℝ)<(d:ℝ)*e*q := by exact_mod_cast prod
    have ht : t=N/(d*e*q) := Nat.div_div_eq_div_mul N (d*e) q
    have xl : (t:ℝ)≤ (N:ℝ)/((d:ℝ)*e*q) := by
      rw [ht];exact_mod_cast (Nat.cast_div_le (α:=ℝ) (m:=N) (n:=d*e*q))
    have xh : (N:ℝ)/((d:ℝ)*e*q)≤ (t:ℝ)+1 := by
      apply (div_le_iff₀ hp).mpr
      rw [ht,mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ N prod).le
    have cc : GRH.moebiusProgressionCount q a N d e=countR q b.val M := by
      simp only [GRH.moebiusProgressionCount,countR,M,eqr]
    rw [cc,pairMain,if_pos hu,abs_le]
    constructor <;> linarith
  · simp [pairMain,hu,nonunitCount q a ha N d e hu]

private theorem progCount (q : ℕ) [NeZero q] (a : ZMod q) (N d e : ℕ) (h : 0<d*e) :
    GRH.moebiusProgressionCount q a N d e =
      (((Ioc 0 N).filter (fun n => d*e ∣ n ∧ (n:ZMod q)=a)).card:ℝ) := by
  let c := d*e
  let T := (Ioc 0 (N/c)).filter (fun r => ((c*r:ℕ):ZMod q)=a)
  have eq : T.image (c*·) = (Ioc 0 N).filter (fun n => c ∣ n ∧ (n:ZMod q)=a) := by
    ext n
    constructor
    · intro hn
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hn
      obtain ⟨ri,hit⟩ := mem_filter.mp hr
      have cap := (Nat.le_div_iff_mul_le h).mp (mem_Ioc.mp ri).2
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos h (mem_Ioc.mp ri).1,by simpa [Nat.mul_comm] using cap⟩,dvd_mul_right _ _,hit⟩
    · intro hn
      obtain ⟨ini,⟨r,rfl⟩,hit⟩ := mem_filter.mp hn
      have hr : 0<r := Nat.pos_of_mul_pos_left (mem_Ioc.mp ini).1
      exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hr,(Nat.le_div_iff_mul_le h).mpr
        (by simpa [Nat.mul_comm] using (mem_Ioc.mp ini).2)⟩,hit⟩,rfl⟩
  change (T.card:ℝ)=(((Ioc 0 N).filter (fun n => c ∣ n ∧ (n:ZMod q)=a)).card:ℝ)
  rw [←eq,card_image_of_injective _ (fun i j h' => Nat.eq_of_mul_eq_mul_left h h')]

private theorem block (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (N V D : ℕ) (hD : 0 < D) :
    |siftBox a N V D [] - blockMain q N V D| ≤ (V : ℝ) ^ 2 := by
  let c (d e : ℕ) := Nat.lcm D (d * e)
  let count (L : ℕ) : ℝ := (((Ioc 0 N).filter (fun n => L ∣ n ∧ (n : ZMod q) = a)).card : ℝ)
  have discrepancy (L : ℕ) (hL : 0 < L) : |count L - densityCount q N L| ≤ 1 := by
    have eq := progCount q a N L 1 (by simpa using hL)
    have est := countError q a ha N L 1 hL Nat.zero_lt_one
    rw [eq] at est
    by_cases unit : IsUnit (L : ZMod q) <;>
      simpa [count, pairMain, densityCount, unit] using est
  let f (n d e : ℕ) : ℝ := if c d e ∣ n ∧ (n : ZMod q) = a then mu d * mu e else 0
  have each (n : ℕ) : (if D ∣ n ∧ (n : ZMod q) = a ∧ sift [] n then box V n else 0) =
      ∑ d ∈ Ioc 0 V, ∑ e ∈ Ioc 0 V, f n d e := by
    by_cases hD' : D ∣ n <;> by_cases hn : (n : ZMod q) = a
    · simp only [hD', hn, sift, List.not_mem_nil, false_implies, implies_true, and_self, if_true, box]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      exact sum_congr rfl (fun e _ => by by_cases hd : d * e ∣ n <;> simp [f, c, Nat.lcm_dvd_iff, hD', hn, hd])
    all_goals simp [f, c, Nat.lcm_dvd_iff, hD', hn]
  have counted : siftBox a N V D [] =
      ∑ d ∈ Ioc 0 V, ∑ e ∈ Ioc 0 V, mu d * mu e * count (c d e) := by
    unfold siftBox
    simp_rw [each]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    unfold f count
    rw [←sum_filter]
    simp [mul_comm]
  have hm (n : ℕ) : |mu n| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have bound (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
      |mu d * mu e * (count (c d e) - densityCount q N (c d e))| ≤ 1 := by
    rw [abs_mul, abs_mul]
    simpa only [one_mul] using
      (mul_le_mul (mul_le_mul (hm d) (hm e) (abs_nonneg _) zero_le_one)
        (discrepancy _ (Nat.lcm_pos hD (Nat.mul_pos hd he))) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1))
  rw [counted, blockMain, ←sum_sub_distrib]
  simp_rw [←sum_sub_distrib, ←mul_sub]
  calc
    _ ≤ ∑ d ∈ Ioc 0 V, ∑ _e ∈ Ioc 0 V, (1 : ℝ) :=
      (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun d hd =>
        (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun e he =>
          bound d e (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1))))
    _ = _ := by simp [pow_two]

private theorem signedBlock (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (N V D : ℕ) (hD : 0 < D) (ns : ¬ Squarefree D) :
    |(∑ n ∈ Ioc 0 N, if D ∣ n then term a V n else 0) - blockMain q N V D| ≤ (V : ℝ) ^ 2 := by
  have eq : (∑ n ∈ Ioc 0 N, if D ∣ n then term a V n else 0) = siftBox a N V D [] := by
    apply sum_congr rfl
    intro n _
    by_cases hd : D ∣ n
    · have z : mu n = 0 := by
        simp [mu, ArithmeticFunction.moebius_eq_zero_of_not_squarefree (fun h => ns (h.squarefree_of_dvd hd))]
      simp [hd, term, coef, z, sift]
    · simp [hd]
  rw [eq]
  exact block q a ha N V D hD

theorem solution :
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ N V D : ℕ, 0 < D →
      |siftBox a N V D [] - blockMain q N V D| ≤ (V : ℝ) ^ 2) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a → ∀ N V D : ℕ, 0 < D → ¬ Squarefree D →
      |(∑ n ∈ Ioc 0 N, if D ∣ n then term a V n else 0) - blockMain q N V D| ≤ (V : ℝ) ^ 2) := by
  exact ⟨block, signedBlock⟩
