-- Prove2me | solution 1 for central_pure_saddle_for_odd_hypergeometric_sampling
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:42:18.700399+00:00
-- url     : https://prove2.me/submissions/998bbd8a-904b-4971-a1bb-9b15d11d70cd

import Definitions.hex_cd.hex_10.Def_B66P0502
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OddSampling

private def f (a : ℕ) : ℚ := a.factorial
private theorem fp (a : ℕ) : 0 < f a := by unfold f; exact_mod_cast Nat.factorial_pos a
private theorem fn (a : ℕ) : f a ≠ 0 := (fp a).ne'
private theorem fs (a : ℕ) : f (a+1) = ((a:ℚ)+1)*f a := by
  simp [f,Nat.factorial_succ,Nat.cast_add,Nat.cast_one]
private theorem fprev {a : ℕ} (h : 0<a) : f a=(a:ℚ)*f (a-1) := by
  conv_lhs => rw [←show a-1+1=a by omega,fs]
  have E : ((a-1:ℕ):ℚ)+1=(a:ℚ) := by exact_mod_cast (show a-1+1=a by omega)
  rw [E]

private theorem chooseQuot {n k : ℕ} (h : k≤n) :
    (n.choose k:ℚ)=f n/(f k*f (n-k)) := by
  apply (eq_div_iff (mul_ne_zero (fn _) (fn _))).mpr
  unfold f
  have e := Nat.choose_mul_factorial_mul_factorial h
  exact_mod_cast (Nat.mul_assoc (n.choose k) k.factorial (n-k).factorial).symm.trans e

private def raw (n p k t : ℕ) : ℚ :=
  2*f (p-1)*f (n-p-1)*f k*f (n-k)/(f t*f (p-t-1)*f (k-t-1)*f ((n-p)-(k-t))*f n)

private theorem raw_eq {n p k t : ℕ} (ht : p*k/n=t) (hp : 0<p) (hpn : p<n)
    (hk : k≤n) (htp : t<p) (htk : t<k) (hle : k-t≤n-p) : boundary n p k=raw n p k t := by
  unfold boundary raw
  dsimp only
  rw [ht,chooseQuot htp.le,chooseQuot hle,chooseQuot hk,
    fprev hp,fprev (Nat.sub_pos_of_lt hpn),fprev (Nat.sub_pos_of_lt htp),fprev (Nat.sub_pos_of_lt htk)]
  have h1 : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
  have h2 : ((n-p:ℕ):ℚ)≠0 := by exact_mod_cast (Nat.sub_pos_of_lt hpn).ne'
  have h3 : ((p-t:ℕ):ℚ)≠0 := by exact_mod_cast (Nat.sub_pos_of_lt htp).ne'
  have h4 : ((k-t:ℕ):ℚ)≠0 := by exact_mod_cast (Nat.sub_pos_of_lt htk).ne'
  field_simp [fn,h1,h2,h3,h4]
  <;> ring

private def row (h k : ℕ) : ℚ := boundary (2*h+1) h k
private def col (h k : ℕ) : ℚ := boundary (2*h+1) k h

private def rowC (h : ℕ) : ℚ := 2*f (h-1)*f h / f (2*h+1)
private def colC (h : ℕ) : ℚ := 2*f h*f (h+1) / f (2*h+1)
private def re (j a : ℕ) : ℚ := f (2*j)*f (2*a+1)/(f (j-1)*f j*f a*f a)
private def ro (j a : ℕ) : ℚ := f (2*j+1)*f (2*a)/(f j*f j*f (a-1)*f a)
private def ce (j a : ℕ) : ℚ := f (2*j-1)*f (2*a)/(f (j-1)*f j*f a*f a)
private def co (j a : ℕ) : ℚ := f (2*j)*f (2*a-1)/(f j*f j*f (a-1)*f a)

private theorem evenForm {h j : ℕ} (hj : 0<j) (hb : 2*j≤h) :
    row h (2*j)=rowC h*re j (h-j) ∧ col h (2*j)=colC h*ce j (h-j) := by
  have ht : h*(2*j)/(2*h+1)=j-1 := by
    have E : j-1+1=j := by omega
    apply Nat.div_eq_of_lt_le
    · zify [show 1≤j by omega]; nlinarith
    · rw [E]; nlinarith
  have hr := raw_eq ht (show 0<h by omega) (show h<2*h+1 by omega)
    (show 2*j≤2*h+1 by omega) (show j-1<h by omega) (show j-1<2*j by omega)
    (show 2*j-(j-1)≤2*h+1-h by omega)
  have ht' : (2*j)*h/(2*h+1)=j-1 := by rw [Nat.mul_comm (2*j) h]; exact ht
  have hc := raw_eq ht' (show 0<2*j by omega) (show 2*j<2*h+1 by omega)
    (show h≤2*h+1 by omega) (show j-1<2*j by omega) (show j-1<h by omega)
    (show h-(j-1)≤2*h+1-2*j by omega)
  constructor
  · change boundary (2*h+1) h (2*j)=_
    rw [hr]
    simp only [raw,rowC,re,show 2*h+1-h-1=h by omega,
      show 2*h+1-2*j=2*(h-j)+1 by omega,show h-(j-1)-1=h-j by omega,
      show 2*j-(j-1)-1=j by omega,show 2*h+1-h-(2*j-(j-1))=h-j by omega]
    field_simp [fn]
  · change boundary (2*h+1) (2*j) h=_
    rw [hc]
    simp only [raw,colC,ce,show 2*h+1-2*j-1=2*(h-j) by omega,
      show 2*h+1-h=h+1 by omega,show h-(j-1)-1=h-j by omega,
      show 2*j-(j-1)-1=j by omega,show 2*h+1-2*j-(h-(j-1))=h-j by omega]
    field_simp [fn]

private theorem oddForm {h j : ℕ} (hb : 2*j+1≤h) :
    row h (2*j+1)=rowC h*ro j (h-j) ∧ col h (2*j+1)=colC h*co j (h-j) := by
  have ht : h*(2*j+1)/(2*h+1)=j := by apply Nat.div_eq_of_lt_le <;> nlinarith
  have hr := raw_eq ht (show 0<h by omega) (show h<2*h+1 by omega)
    (show 2*j+1≤2*h+1 by omega) (show j<h by omega) (show j<2*j+1 by omega)
    (show 2*j+1-j≤2*h+1-h by omega)
  have ht' : (2*j+1)*h/(2*h+1)=j := by rw [Nat.mul_comm (2*j+1) h]; exact ht
  have hc := raw_eq ht' (show 0<2*j+1 by omega) (show 2*j+1<2*h+1 by omega)
    (show h≤2*h+1 by omega) (show j<2*j+1 by omega) (show j<h by omega)
    (show h-j≤2*h+1-(2*j+1) by omega)
  constructor
  · change boundary (2*h+1) h (2*j+1)=_
    rw [hr]
    simp only [raw,rowC,ro,show 2*h+1-h-1=h by omega,
      show 2*h+1-(2*j+1)=2*(h-j) by omega,
      show 2*j+1-j-1=j by omega,show 2*h+1-h-(2*j+1-j)=h-j by omega]
    field_simp [fn]
  · change boundary (2*h+1) (2*j+1) h=_
    rw [hc]
    simp only [raw,colC,co,show 2*j+1-1=2*j by omega,show 2*h+1-(2*j+1)-1=2*(h-j)-1 by omega,
      show 2*h+1-h=h+1 by omega,show 2*j+1-j-1=j by omega,
      show 2*h+1-(2*j+1)-(h-j)=h-j by omega]
    field_simp [fn]

private theorem evenStep {j a : ℕ} (hj : 0<j) (ha : j<a) : re j a ≤ ro j a ∧ ce j a=co j a := by
  have ha0 : 0<a := by omega
  have hk1 : (j:ℚ)<a := by exact_mod_cast ha
  have hj0 : 0<(j:ℚ) := by exact_mod_cast hj
  have ha1 : 0<(a:ℚ) := by exact_mod_cast ha0
  constructor
  · have E : ro j a = re j a * ((a:ℚ)*(2*j+1)/((j:ℚ)*(2*a+1))) := by
      unfold re ro
      rw [fs (2*j),fs (2*a),fprev hj,fprev ha0]
      push_cast
      field_simp [fn,hj0.ne',ha1.ne']
      <;> ring
    rw [E]
    have L : 1 ≤ (a:ℚ)*(2*j+1)/((j:ℚ)*(2*a+1)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    calc
      re j a = re j a * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left L (by
        unfold re
        exact div_nonneg (mul_nonneg (fp _).le (fp _).le)
          (mul_nonneg (mul_nonneg (mul_nonneg (fp _).le (fp _).le) (fp _).le) (fp _).le))
  · unfold ce co
    have h2j : 0<2*j := by omega
    have h2a : 0<2*a := by omega
    rw [fprev h2j,fprev h2a,fprev hj,fprev ha0]
    push_cast
    field_simp [fn,hj0.ne',ha1.ne']
    <;> ring

private theorem oddStep {j a : ℕ} (ha : j+1<a) :
    ro j a = re (j+1) (a-1) ∧ ce (j+1) (a-1) ≤ co j a := by
  have ha0 : 0<a := by omega
  have hja : (j:ℚ)+1<a := by exact_mod_cast ha
  have ha1 : 1<(a:ℚ) := by
    have h0 : (0:ℚ)≤j := Nat.cast_nonneg _
    linarith
  have e1 : 2*(j+1)=2*j+1+1 := by omega
  have e2 : 2*(a-1)+1=2*a-1 := by omega
  have e3 : 2*(a-1)=2*a-1-1 := by omega
  have e4 : 2*(j+1)-1=2*j+1 := by omega
  have e5 : j+1-1=j := by omega
  have ha2 : 0<2*a := by omega
  have ha3 : 0<2*a-1 := by omega
  constructor
  · unfold ro re
    rw [e1,e2,e5,fs (2*j+1),fs j,fprev ha2,fprev ha0]
    push_cast
    field_simp [fn,show (a:ℚ)≠0 by linarith]
    <;> ring
  · have E : ce (j+1) (a-1) = co j a * ((a:ℚ)*(2*j+1)/(((j:ℚ)+1)*(2*a-1))) := by
      unfold ce co
      rw [e3,e4,e5,fs (2*j),fs j,fprev ha3,fprev ha0]
      push_cast [Nat.cast_sub (show 1≤2*a by omega)]
      field_simp [fn,show (a:ℚ)≠0 by linarith,show 2*(a:ℚ)-1≠0 by linarith]
      <;> ring
    rw [E]
    have L : (a:ℚ)*(2*j+1)/(((j:ℚ)+1)*(2*a-1)) ≤ 1 := by
      apply (div_le_iff₀ (by apply mul_pos <;> linarith [show (0:ℚ)≤j by positivity])).mpr
      nlinarith
    calc
      _ ≤ co j a * 1 := mul_le_mul_of_nonneg_left L (by
        unfold co
        exact div_nonneg (mul_nonneg (fp _).le (fp _).le)
          (mul_nonneg (mul_nonneg (mul_nonneg (fp _).le (fp _).le) (fp _).le) (fp _).le))
      _ = _ := by ring

private theorem adjacent {h k : ℕ} (hk : 0<k) (hh : k+1≤h) :
    row h k ≤ row h (k+1) ∧ col h (k+1) ≤ col h k := by
  let j := k/2
  have parity : k=2*j ∨ k=2*j+1 := by dsimp [j]; omega
  rcases parity with E|E
  · have e := evenForm (show 0<j by omega) (show 2*j≤h by omega)
    have o := oddForm (show 2*j+1≤h by omega)
    have s := evenStep (show 0<j by omega) (show j<h-j by omega)
    rw [E,e.1,e.2,o.1,o.2,s.2]
    exact ⟨mul_le_mul_of_nonneg_left s.1 (by
      unfold rowC
      exact div_nonneg (mul_nonneg (mul_nonneg (by decide) (fp _).le) (fp _).le) (fp _).le),le_rfl⟩
  · have F : 2*j+1+1=2*(j+1) := by omega
    have e := evenForm (show 0<j+1 by omega) (show 2*(j+1)≤h by omega)
    have o := oddForm (show 2*j+1≤h by omega)
    have s := oddStep (show j+1<h-j by omega)
    rw [E,F,e.1,e.2,o.1,o.2,show h-(j+1)=h-j-1 by omega,s.1]
    exact ⟨le_rfl,mul_le_mul_of_nonneg_left s.2 (by
      unfold colC
      exact div_nonneg (mul_nonneg (mul_nonneg (by decide) (fp _).le) (fp _).le) (fp _).le)⟩

private theorem response {h k : ℕ} (hk : 0<k) (hb : k≤h) :
    row h k≤row h h ∧ col h h≤col h k := by
  have chain : ∀ z, k≤z → z≤h → row h k≤row h z ∧ col h z≤col h k := by
    intro z
    induction z with
    | zero => intro h; omega
    | succ z ih =>
      intro hz huv
      by_cases he : k=z+1
      · rw [he]
        exact ⟨le_rfl,le_rfl⟩
      · have E := adjacent (show 0<z by omega) huv
        obtain ⟨l,u⟩ := ih (by omega) (by omega)
        exact ⟨l.trans E.1,E.2.trans u⟩
  exact chain h hb le_rfl
private theorem foldRange {h p : ℕ} (hp : 0<p) (hu : p<2*h+1) :
    0<min p (2*h+1-p) ∧ min p (2*h+1-p)≤h := by constructor <;> omega

end OddSampling

open OddSampling

theorem solution (h p k : ℕ) (hp : 0<p) (hp' : p<2*h+1) (hk : 0<k) (hk' : k<2*h+1) :
    payoff (2*h+1) h k ≤ payoff (2*h+1) h h ∧
    payoff (2*h+1) h h ≤ payoff (2*h+1) p h := by
  have P := OddSampling.foldRange hp hp'
  have K := OddSampling.foldRange hk hk'
  have cen : min h (2*h+1-h)=h := by omega
  simp only [payoff,cen]
  exact ⟨(OddSampling.response K.1 K.2).1,(OddSampling.response P.1 P.2).2⟩
