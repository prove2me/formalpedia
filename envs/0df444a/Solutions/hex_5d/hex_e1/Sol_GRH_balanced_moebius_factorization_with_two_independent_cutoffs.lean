-- Prove2me | solution 1 for GRH.balanced_moebius_factorization_with_two_independent_cutoffs
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T16:47:09.849002+00:00
-- url     : https://prove2.me/submissions/c485696d-97c2-4baf-a6a1-3a401c4c7b11

import Definitions.hex_4e.hex_4b.Def_GRH_BalancedMoebius
import Theorems.hex_1c.hex_35.Thm_GRH_truncated_moebius_divisor_sum_cancels_outside_a_prime_window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The weighted divisor-pair reindexing is adapted from the accepted proof at
https://prove2.me/submissions/d3678297-aaf8-42d1-8177-c9a80f031779 .
The truncation follows the convolution identity in Helfgott and Thompson, section 2,
https://doi.org/10.1007/s40993-022-00408-8 . Here both cutoffs vary independently. -/
open Finset GRH.BalancedMoebius GRH.OneSidedMoebius GRH.FactorialMoebius
private abbrev muAF : ArithmeticFunction ℝ := ArithmeticFunction.moebius
private abbrev zetaAF : ArithmeticFunction ℝ := ArithmeticFunction.zeta
private noncomputable def short (u : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun k => if k ≤ u then mu k else 0, by simp [mu]⟩

-- Weighted version of the divisor-pair reindexing in Mathlib's
-- ArithmeticFunction.sum_Ioc_mul_eq_sum_sum. The weight need not be multiplicative.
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

private theorem truncate_sum (N u : ℕ) (hu : u ≤ N) (F : ℕ → ℝ) :
    (∑ k ∈ Ioc 0 N, short u k * F k) = ∑ k ∈ Ioc 0 u, muAF k * F k := by
  calc
    _ = ∑ k ∈ Ioc 0 u, short u k * F k := by
      symm
      apply sum_subset
      · intro k hk
        exact mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1, (mem_Ioc.mp hk).2.trans hu⟩
      · intro k hk hk'
        have h : ¬ k ≤ u := fun h => hk' (mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1,h⟩)
        simp [short, h]
    _ = _ := by
      refine sum_congr rfl fun k hk => ?_
      simp [short, (mem_Ioc.mp hk).2, muAF]

private noncomputable def residueWeight {q : ℕ} (a : ZMod q) (k : ℕ) : ℝ :=
  if (k : ZMod q) = a then 1 else 0


private theorem rawPrefix {q : ℕ} (a : ZMod q) (N : ℕ) :
    (∑ k ∈ Ioc 0 N, residueWeight a k*muAF k) = residue a N := by
  classical
  have he : range (N+1) = insert 0 (Ioc 0 N) := by ext k;simp
  unfold residue
  rw [he,sum_insert (by simp)]
  simp only [ArithmeticFunction.map_zero,Int.cast_zero,ite_self,zero_add]
  exact sum_congr rfl (fun k _ => by by_cases h : (k:ZMod q)=a <;> simp [residueWeight,h,muAF])

private theorem shortPrefix {q : ℕ} (a : ZMod q) (N U : ℕ) (h : U≤N) :
    (∑ k ∈ Ioc 0 N, residueWeight a k*short U k) = residue a U := by
  simp_rw [mul_comm (residueWeight a _) _]
  rw [truncate_sum N U h]
  simp_rw [mul_comm (muAF _) _]
  exact rawPrefix a U

private theorem shortConvolution (q : ℕ) [NeZero q] (a : ZMod q) (N U V : ℕ)
    (hU : U ≤ N) (hUV : U*V ≤ N) :
    (∑ k ∈ Ioc 0 N, residueWeight a k*(short U*(short V*zetaAF)) k) =
      rawShort q a N U V := by
  rw [weighted_convolution,truncate_sum N U hU]
  unfold rawShort
  apply sum_congr rfl
  intro d hd
  have hv : V ≤ N/d := (Nat.le_div_iff_mul_le (mem_Ioc.mp hd).1).mpr
    ((Nat.mul_le_mul_left V (mem_Ioc.mp hd).2).trans (by simpa [Nat.mul_comm] using hUV))
  congr 1
  rw [weighted_convolution (N/d) (fun k => residueWeight a (d*k)),truncate_sum _ V hv]
  apply sum_congr rfl
  intro e _
  congr 1
  rw [GRH.moebiusProgressionCount,Nat.div_div_eq_div_mul,←sum_boole]
  apply sum_congr rfl
  intro r hr
  simp [residueWeight,zetaAF,ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply_ne (mem_Ioc.mp hr).1.ne',Nat.mul_assoc]

private theorem tailZeta (V m : ℕ) : ((muAF-short V)*zetaAF) m=tailDiv V m := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  unfold tailDiv
  apply sum_congr rfl
  intro e _
  change mu e - (if e≤V then mu e else 0) = _
  by_cases h : e≤V
  · simp [h,not_lt.mpr h]
  · simp [h,lt_of_not_ge h]

private theorem cutoffTrim (B M : ℕ) (f : ℕ → ℝ)
    (hz : ∀ k ∈ Ioc 0 M, k≤B → f k=0) :
    (∑ k ∈ Ioc 0 M, f k) = ∑ k ∈ Ioc B M, f k := by
  symm
  apply sum_subset
  · intro k hk
    exact mem_Ioc.mpr ⟨(Nat.zero_le B).trans_lt (mem_Ioc.mp hk).1,(mem_Ioc.mp hk).2⟩
  · intro k hk hn
    exact hz k hk (le_of_not_gt (fun h => hn (mem_Ioc.mpr ⟨h,(mem_Ioc.mp hk).2⟩)))

private theorem longConvolution {q : ℕ} (a : ZMod q) (N U V : ℕ) (hv : 1≤V) :
    (∑ k ∈ Ioc 0 N, residueWeight a k*((muAF-short U)*((muAF-short V)*zetaAF)) k) =
      longSum a N U V := by
  classical
  let row (d : ℕ) := ∑ m ∈ Ioc V (N/d),
    if V < rad m ∧ ((d*m:ℕ):ZMod q)=a then primeWindow m.minFac V m else 0
  have inner (d : ℕ) : (∑ m ∈ Ioc 0 (N/d), residueWeight a (d*m)*((muAF-short V)*zetaAF) m) = row d := by
    rw [cutoffTrim V]
    · apply sum_congr rfl
      intro m hm
      have lt : 1<m := hv.trans_lt (mem_Ioc.mp hm).1
      have pw := (GRH.truncated_moebius_divisor_sum_cancels_outside_a_prime_window.1 m.minFac m V
        (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)).1
      rw [tailZeta]
      by_cases kr : V < rad m
      · rw [pw]
        by_cases h : ((d*m:ℕ):ZMod q)=a <;> simp [residueWeight,kr,h]
      · have hz := (GRH.truncated_moebius_divisor_sum_cancels_outside_a_prime_window.2.2 m V
          (by omega)).2 (le_of_not_gt kr)
        simp [hz,kr]
    · intro m _ h
      rw [tailZeta]
      have z : tailDiv V m=0 := sum_eq_zero (fun e he => if_neg (not_lt.mpr
        ((Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2) (Nat.dvd_of_mem_divisors he)).trans h)))
      rw [z,mul_zero]
  have zeroHigh (d : ℕ) (hd : U<d) (hc : N/(V+1)<d) : row d=0 := by
    have hd0 : 0<d := (Nat.zero_le _).trans_lt hd
    apply sum_eq_zero
    intro m hm
    have cap := (Nat.le_div_iff_mul_le hd0).mp (mem_Ioc.mp hm).2
    have lower := Nat.mul_le_mul_right d (show V+1 ≤ m from (mem_Ioc.mp hm).1)
    have contrad : d≤N/(V+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
      (by simpa [Nat.mul_comm] using lower.trans cap)
    exact (not_lt_of_ge contrad hc).elim
  rw [weighted_convolution]
  simp_rw [inner]
  rw [cutoffTrim U _ _ (fun k _ h => by
    change (mu k - (if k≤U then mu k else 0))*row k=0
    simp [h])]
  have reduced : (∑ d ∈ Ioc U N, (muAF-short U) d * row d) = ∑ d ∈ Ioc U N, mu d*row d := by
    exact sum_congr rfl (fun d hd => by
      change (mu d - (if d≤U then mu d else 0))*row d=mu d*row d
      simp [not_le.mpr (mem_Ioc.mp hd).1])
  rw [reduced]
  symm
  change (∑ d ∈ Ioc U (N/(V+1)), mu d*row d)=_
  apply sum_subset
  · intro d hd
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1,(mem_Ioc.mp hd).2.trans (Nat.div_le_self ..)⟩
  · intro d hd hn
    have gt : N/(V+1)<d := lt_of_not_ge (fun h => hn (mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1,h⟩))
    rw [zeroHigh d (mem_Ioc.mp hd).1 gt,mul_zero]

theorem solution (q : ℕ) [NeZero q] (a : ZMod q) (N U V : ℕ)
    (hU : U ≤ N) (hV : 1 ≤ V) (hVN : V ≤ N) (hUV : U*V ≤ N) :
    residue a N = residue a U + residue a V - rawShort q a N U V + longSum a N U V := by
  let s := short U
  let t := short V
  have inv : muAF*zetaAF=1 := ArithmeticFunction.coe_moebius_mul_coe_zeta
  have alg : (muAF-s)*((muAF-t)*zetaAF)=muAF-s-t+s*(t*zetaAF) := by
    calc
      _ = muAF*(muAF*zetaAF)-s*(muAF*zetaAF)-t*(muAF*zetaAF)+s*(t*zetaAF) := by ring
      _ = _ := by rw [inv];simp
  have point (k : ℕ) : residueWeight a k*muAF k =
      residueWeight a k*s k + residueWeight a k*t k - residueWeight a k*(s*(t*zetaAF)) k +
        residueWeight a k*((muAF-s)*((muAF-t)*zetaAF)) k := by
    rw [alg]
    change _ = _ + _ - _ + residueWeight a k*(muAF k-s k-t k+(s*(t*zetaAF)) k)
    ring
  have total := sum_congr (s₁:=Ioc 0 N) rfl (fun k _ => point k)
  simp only [sum_add_distrib,sum_sub_distrib] at total
  exact (rawPrefix a N).symm.trans (total.trans (by
    rw [shortPrefix a N U hU,shortPrefix a N V hVN,shortConvolution q a N U V hU hUV,
      longConvolution a N U V hV]))
