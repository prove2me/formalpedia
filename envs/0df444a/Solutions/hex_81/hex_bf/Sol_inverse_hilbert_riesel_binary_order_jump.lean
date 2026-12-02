-- Prove2me | solution 1 for inverse_hilbert_riesel_binary_order_jump
-- status  : ACCEPTED   (prove)
-- author  : @bueno_ricardo
-- created : 2026-12-02T02:58:14.010148+00:00
-- url     : https://prove2.me/submissions/a556b3f2-9436-4f2d-9940-00e190528816

import Mathlib
import Theorems.hex_9f.hex_82.Thm_inverse_hilbert_lcm_square_iff_composite
import Theorems.hex_31.hex_60.Thm_inverse_hilbert_lcm_diagonal_and_gcd
import Theorems.hex_45.hex_c3.Thm_inverse_hilbert_normalized_row_lcm_valuation

namespace HilbertRiesel
private def C (n : ℕ) := n * (Finset.range n).lcm (fun i => n*(n-1).choose i*(n+i).choose i)
private def D (n : ℕ) := (Finset.range n).lcm (fun i =>
  (i+i+1)*(n+i).choose (n-1-i)*(n+i).choose (n-1-i)*((i+i).choose i)^2)
private def K (n : ℕ) := if (2*n-1).Prime then 2*n-1 else 1
private theorem Cv {n p k : ℕ} (pp : p.Prime) (lo : p^k≤n) (hi : n<p^(k+1)) :
    (C n).factorization p=2*k+ if p^(k+1)<n+n/p^k*p^k then 1 else 0 := by
  cases n with
  | zero => have := pow_pos pp.pos k;omega
  | succ r => simpa only [C,Nat.succ_eq_add_one,Nat.add_sub_cancel] using
      inverse_hilbert_normalized_row_lcm_valuation r p k pp lo hi
private theorem Cpos {n : ℕ} (hn : 0<n) : 0<C n := by
  apply Nat.mul_pos hn
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro i hi
  have := Finset.mem_range.mp hi
  exact (Nat.mul_pos (Nat.mul_pos hn (Nat.choose_pos (by omega))) (Nat.choose_pos (by omega))).ne'
private theorem connection {n : ℕ} (hn : 2≤n) : (n^2*D n)*K n=(C n)^2 := by
  have d := (inverse_hilbert_lcm_diagonal_and_gcd n hn).1
  have s := (inverse_hilbert_lcm_square_iff_composite n hn).1
  dsimp only at d s
  unfold D K C
  rw [d,mul_assoc,s,mul_pow]
private theorem stable {n p k : ℕ} (pp : p.Prime) (hk : 0<k) (hd : ¬p^k∣n)
    (par : 2∣n) (lo : p^k≤n) (hi : n<p^(k+1)) :
    (C n).factorization p=(C (n-1)).factorization p := by
  let t:=p^k
  have tp : 0<t := pow_pos pp.pos _
  have rem := Nat.mod_lt n tp
  have nz : n%t≠0 := fun e=> hd (Nat.dvd_of_mod_eq_zero e)
  have parts := Nat.mod_add_div n t
  let H:=n/t*t
  have hh : n%t+H=n := by simpa [H,mul_comm] using parts
  have lt : t<n := lt_of_le_of_ne lo (by rintro rfl;exact hd dvd_rfl)
  have low : p^k≤n-1 := by change t≤_;omega
  rw [Cv pp lo hi,Cv pp low (by omega)]
  have quot : (n-1)/t=n/t := by
    have rep : n-1=(n%t-1)+t*(n/t) := by rw [mul_comm t];change _=_+H;omega
    rw [rep,Nat.add_mul_div_left _ _ tp,Nat.div_eq_of_lt (by omega : n%t-1<t),zero_add]
  change (2*k + if p^(k+1)<n+H then 1 else 0) = 2*k + if p^(k+1)<n-1+(n-1)/t*t then 1 else 0
  rw [quot]
  change (2*k + if p^(k+1)<n+H then 1 else 0) = 2*k + if p^(k+1)<n-1+H then 1 else 0
  by_cases bad : n-1+H=p^(k+1)
  · exfalso
    have eq : (n%t-1)+t*(2*(n/t))=t*p := by
      have z : t*(2*(n/t))=2*H := by dsimp [H];ring
      rw [z]; rw [pow_succ] at bad;change _=t*p at bad;omega
    have red := congrArg (fun a=>a%t) eq
    simp only [Nat.add_mul_mod_self_left,Nat.mul_mod_right,Nat.mod_eq_of_lt (by omega : n%t-1<t)] at red
    have rr : n%t=1 := by omega
    have eqp : 2*(n/t)=p := by rw [rr] at eq;simp only [Nat.sub_self,zero_add] at eq;exact Nat.eq_of_mul_eq_mul_left tp eq
    have p2 : p=2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp ⟨n/t,eqp.symm⟩ |>.symm
    have ht2 : 2∣t := by dsimp [t];rw [p2];exact dvd_pow_self _ hk.ne'
    have hH : 2∣H := ht2.trans (dvd_mul_left t (n/t))
    rw [rr] at hh
    omega
  · split_ifs <;> omega
private theorem scale (a : ℕ) :
    let n := 3*2^(a+2)
    C n=C (n-1)*K n := by
  let n:=3*2^(a+2)
  change C n=C (n-1)*K n
  have zpow : 2^(a+2)=4*2^a := by rw [pow_add];ring
  have hn : 12≤n := by dsimp [n];rw [zpow];have := Nat.one_le_pow a 2 (by decide);omega
  have evenN : 2∣n := by use 6*2^a;dsimp [n];rw [zpow];ring
  have kpos : 0<K n := by unfold K;split_ifs <;> omega
  apply Nat.eq_of_factorization_eq (Cpos (by omega)).ne' (Nat.mul_pos (Cpos (by omega)) kpos).ne'
  intro p
  rw [Nat.factorization_mul (Cpos (by omega)).ne' kpos.ne',Finsupp.add_apply]
  by_cases pp : p.Prime
  · let k:=Nat.log p n
    have lo : p^k≤n := Nat.pow_log_le_self _ (by omega)
    have hi : n<p^(k+1) := Nat.lt_pow_succ_log_self pp.one_lt _
    by_cases hk : k=0
    · rw [hk,pow_one] at hi
      have c := Cv (k:=0) pp (by omega : 1≤n) (by simpa using hi)
      have b := Cv (k:=0) pp (by omega : 1≤n-1) (by simpa using (show n-1<p by omega))
      simp only [pow_zero,pow_one,Nat.div_one,mul_one,mul_zero,zero_add] at b c
      rw [c,b]
      by_cases e : p=2*n-1
      · subst p
        simp only [K,if_pos pp,pp.factorization_self]
        split_ifs <;> omega
      · have kk : (K n).factorization p=0 := by
          unfold K;split_ifs with prime
          · simp [prime.factorization,e,Ne.symm e]
          · simp
        have ho := (Nat.Prime.mod_two_eq_one_iff_ne_two pp).mpr (show p≠2 by omega)
        rw [kk];split_ifs <;> omega
    · have hkpos : 0<k:=Nat.pos_of_ne_zero hk
      have hd : ¬p^k∣n := by
        intro dv
        have pd := (dvd_pow_self p hk).trans dv
        have casesp : p=3 ∨ p=2 := by
          rcases pp.dvd_mul.mp pd with h|h
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 3)).mp h)
          · exact Or.inr ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow h))
        have val := Nat.factorization_le_factorization_of_dvd_right (a:=p) dv (pow_ne_zero _ pp.ne_zero) (by omega)
        rw [Nat.factorization_pow_self pp] at val
        change k ≤ (3*2^(a+2)).factorization p at val
        rcases casesp with e|e <;> subst p
        · simp [Nat.factorization_mul, Nat.factorization_pow, Nat.prime_two.factorization,
            (by decide : Nat.Prime 3).factorization] at val
          have small := Nat.pow_le_pow_right (by decide : 0<3) (show k+1≤2 by omega)
          omega
        · simp [Nat.factorization_mul, Nat.factorization_pow, Nat.prime_two.factorization,
            (by decide : Nat.Prime 3).factorization] at val
          have small := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤(a+2)+1 by omega)
          rw [pow_succ 2 (a+2)] at small; dsimp [n] at hi;omega
      have val:=stable pp hkpos hd evenN lo hi
      have pk : p≤n := (Nat.le_self_pow hk p).trans lo
      have kk : (K n).factorization p=0 := by
        unfold K;split_ifs with prime
        · have e : 2*n-1≠p := by omega
          simp [prime.factorization,e,Ne.symm e]
        · simp
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
end HilbertRiesel

theorem solution (a : ℕ) :
    let n := 3*2^(a+2)
    let D (m : ℕ) := (Finset.range m).lcm (fun i =>
      (i+i+1)*(m+i).choose (m-1-i)*(m+i).choose (m-1-i)*((i+i).choose i)^2)
    n^2*D n=(n-1)^2*D (n-1)*(if (2*n-1).Prime then 2*n-1 else 1) := by
  let n:=3*2^(a+2)
  have h : 12≤n := by dsimp [n];rw [pow_add];have := Nat.one_le_pow a 2 (by decide);simp only [Nat.reducePow];omega
  have prev := HilbertRiesel.connection (n:=n-1) (by omega)
  have cur := HilbertRiesel.connection (n:=n) (by omega)
  have kp : HilbertRiesel.K (n-1)=1 := by
    unfold HilbertRiesel.K
    rw [if_neg]
    intro prime
    have eq : 2*(n-1)-1=3*(2^(a+3)-1) := by
      dsimp [n];rw [pow_succ 2 (a+2)];have := Nat.one_le_pow (a+2) 2 (by decide);omega
    have dvd : 3∣2*(n-1)-1 := ⟨_,eq⟩
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) prime).mp dvd
    omega
  rw [kp,mul_one] at prev
  have sc : HilbertRiesel.C n=HilbertRiesel.C (n-1)*HilbertRiesel.K n := HilbertRiesel.scale a
  rw [sc,mul_pow (HilbertRiesel.C (n-1)),←prev] at cur
  have pk : 0<HilbertRiesel.K n := by unfold HilbertRiesel.K;split_ifs <;> omega
  change n^2*HilbertRiesel.D n=(n-1)^2*HilbertRiesel.D (n-1)*HilbertRiesel.K n
  apply Nat.eq_of_mul_eq_mul_right pk
  linear_combination cur
