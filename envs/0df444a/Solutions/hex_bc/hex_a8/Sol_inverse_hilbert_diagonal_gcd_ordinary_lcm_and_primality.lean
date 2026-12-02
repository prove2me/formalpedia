-- Prove2me | solution 1 for inverse_hilbert_diagonal_gcd_ordinary_lcm_and_primality
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-02T03:04:57.350808+00:00
-- url     : https://prove2.me/submissions/7ca0e016-39db-4431-b944-c050629b373e

import Mathlib
import Theorems.hex_b0.hex_5d.Thm_inverse_hilbert_diagonal_fourth_gcd_von_mangoldt
namespace HilbertGcd
private theorem ppAux {b q a : ℕ} (qq : q.Prime) (eq : 2*(b+1)+1=q^(a+1)) :
    ((q^(a+1)).gcd (Nat.lcmUpto (b+1)))=q^a := by
  have hlow : q^a≤b+1 := by
    rw [pow_succ] at eq
    by_contra! hh
    nlinarith [Nat.mul_le_mul_left (q^a) qq.two_le]
  have logq : Nat.log q (b+1)=a := by
    have h1 := Nat.le_log_of_pow_le qq.one_lt hlow
    have h2 := (Nat.log_lt_iff_lt_pow qq.one_lt (by omega : b+1≠0)).2 (by omega : b+1<q^(a+1))
    omega
  have hn:=Nat.lcmUpto_ne_zero (b+1)
  apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_left _ (pow_pos qq.pos _)).ne' (pow_ne_zero _ qq.ne_zero)
  intro p
  rw [Nat.factorization_gcd (pow_ne_zero _ qq.ne_zero) hn]
  by_cases e : q=p
  · subst p
    simp [Nat.factorization_pow,qq.factorization_self,Nat.factorization_lcmUpto _ qq,logq]
  · simp [Nat.factorization_pow,qq.factorization,e,Ne.symm e]
private theorem multi {b : ℕ} (h : ¬IsPrimePow (2*(b+1)+1)) :
    (2*(b+1)+1) ∣ Nat.lcmUpto (b+1) := by
  let P:=2*(b+1)+1
  apply (Nat.factorization_le_iff_dvd (by omega) (Nat.lcmUpto_ne_zero _)).mp
  intro p
  by_cases pp : p.Prime
  · rw [Nat.factorization_lcmUpto _ pp]
    change P.factorization p≤_
    apply Nat.le_log_of_pow_le pp.one_lt
    obtain ⟨m,hm⟩:=Nat.ordProj_dvd P p
    change P=p^(P.factorization p)*m at hm
    have ne : p^(P.factorization p)≠P := by
      intro e
      have h0 : P.factorization p≠0 := by intro z;rw [z,pow_zero] at e;dsimp [P] at e;omega
      apply h;change IsPrimePow P;rw [←e];exact pp.prime.isPrimePow.pow h0
    have m2 : 2 ≤ m := by
      by_contra! sm
      rcases (by omega : m=0 ∨ m=1) with zz|oo
      · rw [zz,mul_zero] at hm;change 2*(b+1)+1=0 at hm;omega
      · rw [oo,mul_one] at hm;exact ne hm.symm
    have := Nat.mul_le_mul_left (p^(P.factorization p)) m2
    change 2*(b+1)+1=_ at hm
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
end HilbertGcd

theorem solution (b : ℕ) :
    let P := 2*(b+1)+1
    let D := (Finset.range (b+1)).lcm (fun i =>
      (i+i+1)*(b+1+i).choose (b-i)*(b+1+i).choose (b-i)*((i+i).choose i)^2)
    (P^4).gcd D=(P.gcd (Nat.lcmUpto (b+1)))^4 ∧
    P.gcd D=(if P.Prime then 1 else P) := by
  let P := 2*(b+1)+1
  let D := (Finset.range (b+1)).lcm (fun i =>
    (i+i+1)*(b+1+i).choose (b-i)*(b+1+i).choose (b-i)*((i+i).choose i)^2)
  change (P^4).gcd D=(P.gcd (Nat.lcmUpto (b+1)))^4 ∧ _
  have gold := (inverse_hilbert_diagonal_fourth_gcd_von_mangoldt b).1
  change (P^4).gcd D*(if IsPrimePow P then P.minFac else 1)^4=P^4 at gold
  have proj : P.gcd ((P^4).gcd D)=P.gcd D := by rw [←Nat.gcd_assoc,Nat.gcd_eq_left (dvd_pow_self P (by decide : 4≠0))]
  by_cases pp : IsPrimePow P
  · have qq:=Nat.minFac_prime (show P≠1 by dsimp [P];omega)
    have e := (isPrimePow_iff_minFac_pow_factorization_eq (show P≠1 by dsimp [P];omega)).mp pp
    cases h : P.factorization P.minFac with
    | zero => rw [h,pow_zero] at e;dsimp [P] at e;omega
    | succ a =>
      rw [h] at e
      have small := HilbertGcd.ppAux qq (b:=b) e.symm
      rw [e] at small
      rw [if_pos pp] at gold
      have val : (P^4).gcd D=(P.minFac^a)^4 := by
        apply Nat.eq_of_mul_eq_mul_right (pow_pos qq.pos 4)
        rw [gold,←mul_pow,←pow_succ,e]
      refine ⟨by rw [small,val],?_⟩
      change P.gcd D = if P.Prime then 1 else P
      rw [←proj,val]
      cases a with
      | zero =>
        simp only [zero_add,pow_one] at e
        have prime : P.Prime := e ▸ qq
        simp [prime]
      | succ j =>
        have np : ¬P.Prime := by
          intro hp
          have := hp.minFac_eq
          have f:= congrArg (fun x : ℕ=> x.factorization P) e
          rw [this,Nat.factorization_pow_self hp,hp.factorization_self] at f
          omega
        rw [if_neg np,Nat.gcd_eq_left]
        rw [←pow_mul]
        calc
          P = P.minFac^(j+1+1) := e.symm
          _ ∣ _ := pow_dvd_pow P.minFac (by omega)
  · rw [if_neg pp,one_pow,mul_one] at gold
    have l:=Nat.gcd_eq_left (HilbertGcd.multi pp)
    have np : ¬P.Prime := fun h=> pp h.prime.isPrimePow
    change (P^4).gcd D=(_)^4 ∧ P.gcd D=if P.Prime then 1 else P
    rw [gold,l,if_neg np,←proj,gold,Nat.gcd_eq_left (dvd_pow_self P (by decide : 4≠0))]
    exact ⟨rfl,rfl⟩
