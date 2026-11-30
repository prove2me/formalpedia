-- Prove2me | solution 1 for GRH.uniform_moebius_progressions_at_every_logarithmic_order
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T08:00:09.581869+00:00
-- url     : https://prove2.me/submissions/9bc209b3-3da6-4af8-828a-77d03bbda5cc

import Theorems.hex_88.hex_69.Thm_GRH_coprime_reciprocal_transfer_preserves_every_logarithmic_order
import Theorems.hex_9c.hex_09.Thm_GRH_split_moebius_prime_convolution_in_reduced_progressions
import Theorems.hex_53.hex_ba.Thm_GRH_all_moduli_siegel_walfisz_logarithmic_envelopes_and_divisor_quotients
import Theorems.hex_f8.hex_dc.Thm_GRH_uniform_logarithmic_moebius_bounds_over_all_residue_classes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology GRH.LogarithmicMoebius GRH.LogMoments
open scoped Classical

private theorem scaleOne (n : ℕ) : 1 ≤ scale n := by
  unfold scale
  linarith [Real.log_nonneg (by simp : (1:ℝ) ≤ (n:ℝ)+1)]

private theorem radiusOne (n : ℕ) : 1 ≤ radius n := by
  simpa [radius] using Real.sqrt_le_sqrt (scaleOne n)

private theorem rpos (n : ℕ) : 0 < radius n := lt_of_lt_of_le zero_lt_one (radiusOne n)

private theorem rsq (n : ℕ) : radius n ^ 2 = scale n := Real.sq_sqrt (zero_le_one.trans (scaleOne n))

private theorem powerRoot (k : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 0 < n →
    radius n ^ k ≤ A * Real.sqrt n := by
  refine ⟨Real.sqrt (2 * Real.exp 1 * (k.factorial:ℝ)), Real.sqrt_nonneg _, ?_⟩
  intro n hn
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have e := Real.pow_div_factorial_le_exp (scale n) (zero_le_one.trans (scaleOne n)) k
  have fpos : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
  have e' := (div_le_iff₀ fpos).mp e
  have ep : Real.exp (scale n) = Real.exp 1 * ((n:ℝ)+1) := by
    rw [scale,Real.exp_add,Real.exp_log (by positivity)]
  rw [ep] at e'
  have upper : (radius n ^ k)^2 ≤ (2 * Real.exp 1 * (k.factorial:ℝ)) * n := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul, rsq]
    exact e'.trans (by nlinarith only [mul_nonneg (mul_nonneg (Real.exp_pos 1).le fpos.le) (sub_nonneg.mpr n1)])
  have h := Real.sqrt_le_sqrt upper
  rw [Real.sqrt_sq (pow_nonneg (rpos n).le _),Real.sqrt_mul (by positivity)] at h
  exact h

private theorem radiusCmp {n m : ℕ} (h : (n:ℝ)+1 ≤ 2*((m:ℝ)+1)^2) :
    radius n ≤ 2*radius m := by
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Nat.cast_ofNat] at l
  have sc : scale n ≤ 2 * scale m := by
    unfold scale
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith only [rsq n,rsq m,sc,rpos n,rpos m,scaleOne m]

private theorem radiusMono {m n : ℕ} (h : m ≤ n) : radius m ≤ radius n := by
  apply Real.sqrt_le_sqrt
  exact add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)) 1

private def evenFactor (q : ℕ) := if 2 ∣ q then 2 else 1

private theorem evenFactor_le (p q : ℕ) : evenFactor q ≤ evenFactor (p*q) := by
  by_cases h : 2 ∣ q
  · simp [evenFactor,h,dvd_mul_of_dvd_right h p]
  · simp only [evenFactor,if_neg h]
    split <;> decide

private theorem totientSquare (q : ℕ) : q ≤ evenFactor q*q.totient^2 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hz : q=0
    · subst q; simp
    by_cases h1 : q=1
    · subst q; decide
    obtain ⟨p,hp,d,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hd : 0<d := Nat.pos_of_ne_zero (by rintro rfl; simp at hz)
    have lt : d<p*d := by simpa only [one_mul] using (Nat.mul_lt_mul_right hd).mpr hp.one_lt
    have h := ih d lt
    by_cases hpdiv : p ∣ d
    · rw [Nat.totient_mul_of_prime_of_dvd hp hpdiv,mul_pow]
      calc
        _ ≤ p*(evenFactor d*d.totient^2) := Nat.mul_le_mul_left p h
        _ ≤ p^2*(evenFactor (p*d)*d.totient^2) := Nat.mul_le_mul
          (by simpa only [pow_two] using Nat.le_mul_of_pos_right p hp.pos)
          (Nat.mul_le_mul_right _ (evenFactor_le p d))
        _ = _ := by ring
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hpdiv,mul_pow]
      by_cases h2 : p=2
      · subst p
        simpa [evenFactor,hpdiv] using Nat.mul_le_mul_left 2 h
      · have hp3 : 3≤p := by have := hp.two_le; omega
        have hh : p ≤ (p-1)^2 := by
          calc p ≤ 2*(p-1) := by omega
               _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
        calc
          _ ≤ p*(evenFactor d*d.totient^2) := Nat.mul_le_mul_left p h
          _ ≤ (p-1)^2*(evenFactor (p*d)*d.totient^2) := Nat.mul_le_mul hh
            (Nat.mul_le_mul_right _ (evenFactor_le p d))
          _ = _ := by ring

private theorem phiLower (q : ℕ) : (q:ℝ) ≤ 2*(q.totient:ℝ)^2 := by
  have h : evenFactor q ≤ 2 := by unfold evenFactor; split <;> decide
  exact_mod_cast (totientSquare q).trans (Nat.mul_le_mul_right _ h)

private theorem scaleMono {m n : ℕ} (h : m ≤ n) : scale m ≤ scale n := by
  exact add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)) 1

private theorem harmonicTotal (m : ℕ) : ∑ d ∈ Ioc 0 m, 1/(d:ℝ) ≤ 2*Real.log ((m:ℝ)+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let j := (m:ℝ)+1
    have j1 : 1 ≤ j := by dsimp [j];linarith [Nat.cast_nonneg (α:=ℝ) m]
    have jp : 0 < j := zero_lt_one.trans_le j1
    have jpp : 0 < j+1 := by linarith
    have l := Real.log_le_sub_one_of_pos (div_pos jp jpp)
    rw [Real.log_div jp.ne' jpp.ne'] at l
    have b : 1/(j+1) ≤ Real.log (j+1)-Real.log j := by
      have e : j/(j+1)-1 = -(1/(j+1)) := by field_simp;ring
      linarith only [e,l]
    have e : 1/j ≤ 2*(1/(j+1)) := by field_simp;linarith
    have hi : Ioc 0 (m+1)=insert (m+1) (Ioc 0 m) := by ext n;simp;omega
    rw [hi,sum_insert (by simp),Nat.cast_add,Nat.cast_one]
    change 1/j + _ ≤ 2*Real.log (j+1)
    change _ ≤ 2*Real.log j at ih
    linarith only [ih,b,e]

private theorem selection (N : ℕ) (big : 64 ≤ scale N) :
    ∃ Y : ℕ, 0<Y ∧ Y*Y≤N ∧ radius N ≤ (scale Y)^2 ∧ (scale Y)^2 ≤ 9*radius N := by
  let z := Real.sqrt (radius N)
  have z0 : 0 ≤ z := Real.sqrt_nonneg _
  have z2 : z^2=radius N := Real.sq_sqrt (rpos N).le
  have sc := rsq N
  have z1 : 1 ≤ z := by nlinarith only [radiusOne N,z0,z2]
  have r8 : 8 ≤ radius N := by nlinarith only [big,sc,rpos N]
  have z2' : 2 ≤ z := by nlinarith only [r8,z2,z0]
  have hn : 0 < N := by
    by_contra! h
    have : N=0 := by omega
    subst N;norm_num [scale] at big
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have np : (0:ℝ)<N := by exact_mod_cast hn
  let Y := ⌊Real.exp z⌋₊
  have e1 : 1 ≤ Real.exp z := Real.one_le_exp z0
  have yp : 0<Y := Nat.floor_pos.mpr e1
  have yf : (Y:ℝ) ≤ Real.exp z := Nat.floor_le (Real.exp_pos _).le
  have yb := Nat.lt_floor_add_one (Real.exp z)
  change Real.exp z < (Y:ℝ)+1 at yb
  have zl : z ≤ Real.log ((Y:ℝ)+1) := by simpa using Real.log_le_log (Real.exp_pos _) yb.le
  have yl : Real.log ((Y:ℝ)+1) ≤ 1+z := by
    have hh := Real.log_le_log (by positivity : (0:ℝ)<(Y:ℝ)+1)
      (by linarith only [yf,e1] : (Y:ℝ)+1 ≤ 2*Real.exp z)
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at hh
    linarith only [hh,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have scN : scale N ≤ 2+Real.log (N:ℝ) := by
    have h := Real.log_le_log (by positivity : (0:ℝ)<(N:ℝ)+1) (by linarith only [n1] : (N:ℝ)+1≤2*N)
    rw [Real.log_mul (by norm_num) np.ne'] at h
    unfold scale
    linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have zle : 2*z ≤ Real.log (N:ℝ) := by
    have zz : 2*z ≤ z^2 := by nlinarith only [mul_nonneg z0 (sub_nonneg.mpr z2')]
    nlinarith only [zz,z2,sc,scN,mul_nonneg (sub_nonneg.mpr r8) (rpos N).le,r8]
  have upp := Real.exp_le_exp.mpr zle
  rw [two_mul,Real.exp_add,Real.exp_log np] at upp
  have yy : (Y:ℝ)*(Y:ℝ) ≤ (N:ℝ) := (mul_le_mul yf yf (Nat.cast_nonneg _) (Real.exp_pos _).le).trans upp
  have ls : z ≤ scale Y := by unfold scale;linarith only [zl]
  have us : scale Y ≤ 3*z := by unfold scale;linarith only [yl,z1]
  exact ⟨Y,yp,by exact_mod_cast yy,by rw [← z2];exact pow_le_pow_left₀ z0 ls 2,
    by have h := pow_le_pow_left₀ (zero_le_one.trans (scaleOne Y)) us 2;nlinarith only [h,z2]⟩

private theorem cutCmp (N Y : ℕ) (hy : 0<Y) (yy : Y*Y≤N) :
    radius N ≤ 2*radius (N/Y) := by
  have yd : Y ≤ N/Y := (Nat.le_div_iff_mul_le hy).mpr yy
  have h := (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self (N/Y))
  have n : N+1 ≤ (N/Y+1)^2 := (Nat.succ_le_of_lt h).trans
    (by rw [pow_two];exact Nat.mul_le_mul_left _ (Nat.le_succ_of_le yd))
  apply radiusCmp
  have hc : (N:ℝ)+1 ≤ (((N/Y:ℕ):ℝ)+1)^2 := by exact_mod_cast n
  nlinarith only [hc,sq_nonneg (((N/Y:ℕ):ℝ)+1)]

private theorem primeRow (A : ℕ) : ∃ E : ℝ, 0≤E ∧
    ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (N d : ℕ), 0<d → d≤N →
      |psi (a:ZMod q) (N/d)-(N:ℝ)/d/q.totient| * scale (N/d)^A ≤ E*((N:ℝ)/d) := by
  obtain ⟨C,hC,h⟩ := GRH.all_moduli_siegel_walfisz_logarithmic_envelopes_and_divisor_quotients.1 A
  obtain ⟨B,hB,b⟩ := powerRoot (2*A)
  refine ⟨2*C+B,by positivity,?_⟩
  intro q _ a N d dp dn
  let m := N/d
  let x : ℝ := (N:ℝ)/d
  have mp : 0 < m := Nat.div_pos dn dp
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast mp
  have pp : (0:ℝ)<d := by exact_mod_cast dp
  have mx : (m:ℝ) ≤ x := Nat.cast_div_le
  have xm : x ≤ (m:ℝ)+1 := by
    apply (div_le_iff₀ pp).mpr
    exact_mod_cast ((Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self (N/d))).le
  have ph : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have roundBound : |((m:ℝ)+1)/q.totient-x/q.totient| ≤ 1 := by
    rw [← sub_div,abs_div,abs_of_nonneg (by linarith : 0≤(m:ℝ)+1-x),abs_of_nonneg (Nat.cast_nonneg _)]
    apply (div_le_one₀ (by linarith)).mpr
    linarith
  have poly : scale m ^ A ≤ B*x := by
    have bb := b m mp
    rw [pow_mul,rsq] at bb
    have r : Real.sqrt m ≤ (m:ℝ) := by
      nlinarith only [Real.sqrt_nonneg (m:ℝ),Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) m),m1,sq_nonneg ((m:ℝ)-1)]
    exact bb.trans (mul_le_mul_of_nonneg_left (r.trans mx) hB)
  have tri := abs_sub_le (psi (a:ZMod q) m) (((m:ℝ)+1)/q.totient) (x/q.totient)
  have s := pow_nonneg (zero_le_one.trans (scaleOne m)) A
  change |psi (a:ZMod q) m-x/q.totient| *scale m^A ≤ (2*C+B)*x
  apply (mul_le_mul_of_nonneg_right tri s).trans
  have v := mul_le_mul_of_nonneg_right roundBound s
  nlinarith only [h q a m,v,poly,mul_le_mul_of_nonneg_left (by linarith only [m1,mx] : (m:ℝ)+1≤2*x) hC]

private theorem primeTotal (k : ℕ) : ∃ E : ℝ, 0≤E ∧
    ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (N Y : ℕ), 0<Y →
      radius N ≤ (scale Y)^2 →
      (∑ d ∈ Ioc 0 (N/Y), |psi (divided a d : ZMod q) (N/d)-(N:ℝ)/d/q.totient|) * radius N ^ k ≤ E*N := by
  obtain ⟨B,hB,prime⟩ := primeRow (2*(k+2))
  refine ⟨2*B,by positivity,?_⟩
  intro q _ a N Y yp comp
  let D := N/Y
  let err := fun d : ℕ => |psi (divided a d : ZMod q) (N/d)-(N:ℝ)/d/q.totient|
  have bound (d : ℕ) (hd : d ∈ Ioc 0 D) :
      err d * (radius N^k*scale N) ≤ (B*(N:ℝ))*(1/(d:ℝ)) := by
    have dd := mem_Ioc.mp hd
    have dy := (Nat.le_div_iff_mul_le yp).mp dd.2
    have ym : Y ≤ N/d := (Nat.le_div_iff_mul_le dd.1).mpr (by simpa only [Nat.mul_comm] using dy)
    have cmp : radius N^k * scale N ≤ scale (N/d)^(2*(k+2)) := by
      rw [← rsq N,← pow_add,pow_mul]
      exact pow_le_pow_left₀ (rpos N).le (comp.trans
        (pow_le_pow_left₀ (zero_le_one.trans (scaleOne Y)) (scaleMono ym) 2)) _
    exact (mul_le_mul_of_nonneg_left cmp (abs_nonneg _)).trans
      ((prime q (divided a d) N d dd.1 (dd.2.trans (Nat.div_le_self ..))).trans_eq (by ring))
  have h := sum_le_sum bound
  rw [← sum_mul,← mul_sum] at h
  have hn : (∑ d ∈ Ioc 0 D, 1/(d:ℝ)) ≤ 2*scale N := (harmonicTotal D).trans (by
    have sc := scaleMono (Nat.div_le_self N Y);change scale D ≤ scale N at sc;unfold scale at *;linarith)
  change (∑ d ∈ Ioc 0 D, err d)*radius N^k ≤ 2*B*(N:ℝ)
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (scaleOne N))
  nlinarith only [h,mul_le_mul_of_nonneg_left hn (mul_nonneg hB (Nat.cast_nonneg (α:=ℝ) N))]
private theorem weightedSaving (k : ℕ) (red : reduced (k+1)) :
    ∃ F : ℝ, 0≤F ∧ ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (N : ℕ),
      |residueLog (a:ZMod q) N| * radius N^k ≤ F*N := by
  obtain ⟨K,hK,harm⟩ := GRH.coprime_reciprocal_transfer_preserves_every_logarithmic_order (k+1) red
  obtain ⟨C,hC,hs⟩ := red
  obtain ⟨E,hE,prime⟩ := primeTotal k
  obtain ⟨B,hB,old,_⟩ := GRH.uniform_logarithmic_moebius_bounds_over_all_residue_classes
  let T := 2^(k+1)*C
  have hT : 0≤T := by dsimp [T];positivity
  refine ⟨2*2^k*K+E+36*T+B*8^k,by positivity,?_⟩
  intro q _ a N
  by_cases big : 64 ≤ scale N
  · obtain ⟨Y,yp,yy,rYL,Yr⟩ := selection N big
    let D := N/Y
    let R := radius N
    have rp : 0<R := rpos N
    have cmp : R ≤ 2*radius D := cutCmp N Y yp yy
    have M := GRH.split_moebius_prime_convolution_in_reduced_progressions q a N Y yp
    have H := harm q D
    have main : ((N:ℝ)/q.totient)*|GRH.reducedMoebiusHarmonic q D| * R^k ≤ 2*2^k*K*N := by
      have pow1 : radius D^k ≤ radius D^(k+1) := by
        rw [pow_succ];exact le_mul_of_one_le_right (pow_nonneg (rpos D).le _) (radiusOne D)
      have low := (mul_le_mul_of_nonneg_left pow1 (abs_nonneg (GRH.reducedMoebiusHarmonic q D))).trans H
      have ratio := pow_le_pow_left₀ rp.le cmp k
      rw [mul_pow] at ratio
      have cap : |GRH.reducedMoebiusHarmonic q D| * R^k ≤ 2^k*(K*Real.sqrt q) :=
        (mul_le_mul_of_nonneg_left ratio (abs_nonneg _)).trans
          (by nlinarith only [mul_le_mul_of_nonneg_left low (by positivity : (0:ℝ)≤2^k)])
      have sq : Real.sqrt q ≤ 2*(q.totient:ℝ) := by
        nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) q),phiLower q,Real.sqrt_nonneg (q:ℝ),Nat.cast_nonneg (α:=ℝ) q.totient]
      have ph : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
      have cap' := cap.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sq hK) (by positivity))
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
      apply (div_le_iff₀ ph).mpr
      nlinarith only [mul_le_mul_of_nonneg_left cap' (Nat.cast_nonneg (α:=ℝ) N)]
    have row (e : ℕ) (_he : e ∈ Ioc 0 Y) (j : ℕ) (dj : D≤j) (jm : j≤N/e) :
        |residue (divided a e : ZMod q) j| * R^(k+1) ≤ T*((N:ℝ)/e) := by
      have cmp' : R≤2*radius j := cmp.trans (mul_le_mul_of_nonneg_left (radiusMono dj) (by norm_num))
      have p := pow_le_pow_left₀ rp.le cmp' (k+1)
      rw [mul_pow] at p
      have v := hs q (divided a e) j
      have jx : (j:ℝ)≤(N:ℝ)/e := (by exact_mod_cast jm : (j:ℝ)≤((N/e:ℕ):ℝ)).trans Nat.cast_div_le
      have b := v.trans (mul_le_mul_of_nonneg_left jx hC)
      dsimp [T]
      exact (mul_le_mul_of_nonneg_left p (abs_nonneg _)).trans
        (by nlinarith only [mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ)≤2^(k+1))])
    let tail := fun e : ℕ => ArithmeticFunction.vonMangoldt e*
        (|residue (divided a e : ZMod q) (N/e)| + |residue (divided a e : ZMod q) D|)
    have tailTerm (e : ℕ) (he : e ∈ Ioc 0 Y) :
        tail e * R^(k+1) ≤ (2*T*N*scale Y)*(1/(e:ℝ)) := by
      have h := mem_Ioc.mp he
      have dm : D≤N/e := Nat.div_le_div_left h.2 h.1
      have v := add_le_add (row e he (N/e) dm le_rfl) (row e he D le_rfl dm)
      have ep : (0:ℝ)<e := by exact_mod_cast h.1
      have l : ArithmeticFunction.vonMangoldt e ≤ scale Y := ArithmeticFunction.vonMangoldt_le_log.trans (by
        have lg := Real.log_le_log ep (by exact_mod_cast (Nat.le_succ_of_le h.2) : (e:ℝ)≤(Y:ℝ)+1)
        unfold scale;linarith)
      have hm := mul_le_mul l v (by positivity) (zero_le_one.trans (scaleOne Y))
      calc
        _ = ArithmeticFunction.vonMangoldt e *
            (|residue (divided a e : ZMod q) (N/e)| * R^(k+1) + |residue (divided a e : ZMod q) D| * R^(k+1)) := by
          dsimp only [tail];ring
        _ ≤ scale Y * (T*((N:ℝ)/e) + T*((N:ℝ)/e)) := hm
        _ = _ := by ring
    have ts := sum_le_sum tailTerm
    rw [← sum_mul,← mul_sum] at ts
    have sumInv : (∑ e ∈ Ioc 0 Y, 1/(e:ℝ)) ≤ 2*scale Y := (harmonicTotal Y).trans (by unfold scale;linarith)
    have tailCap : (∑ e ∈ Ioc 0 Y, tail e)*R^k ≤ 36*T*N := by
      apply le_of_mul_le_mul_right _ rp
      have st := ts.trans (mul_le_mul_of_nonneg_left sumInv
        (mul_nonneg (by positivity) (zero_le_one.trans (scaleOne Y))))
      have rr := mul_le_mul_of_nonneg_left Yr (show 0 ≤ 4*T*(N:ℝ) by positivity)
      rw [pow_succ] at st
      dsimp only [R] at *
      nlinarith only [st,rr]
    have p := prime q a N Y yp rYL
    have z := mul_le_mul_of_nonneg_right M (pow_nonneg rp.le k)
    change _ ≤ ((N:ℝ)/q.totient * |GRH.reducedMoebiusHarmonic q D| + _ + ∑ e ∈ Ioc 0 Y, tail e)*R^k at z
    nlinarith only [z,main,p,tailCap,mul_nonneg (mul_nonneg hB (by positivity : (0:ℝ)≤8^k)) (Nat.cast_nonneg (α:=ℝ) N)]
  · have r8 : radius N ≤ 8 := by nlinarith only [rsq N,rpos N,lt_of_not_ge big]
    have cap := mul_le_mul (old q a N) (pow_le_pow_left₀ (rpos N).le r8 k) (pow_nonneg (rpos N).le k) (mul_nonneg hB (Nat.cast_nonneg _))
    nlinarith only [cap,mul_nonneg (by positivity : 0≤2*2^k*K+E+36*T) (Nat.cast_nonneg (α:=ℝ) N)]

private noncomputable def delta (j : ℕ) : ℝ := Real.log ((j:ℝ)+1)-Real.log (j:ℝ)

private theorem deltaBounds {j : ℕ} (hj : 0<j) : 0≤delta j ∧ (j:ℝ)*delta j≤1 := by
  have p : (0:ℝ)<j := by exact_mod_cast hj
  constructor
  · unfold delta
    exact sub_nonneg.mpr (Real.log_le_log p (by linarith))
  · unfold delta
    rw [← Real.log_div (by positivity) p.ne']
    calc
      _ ≤ (j:ℝ)*(((j:ℝ)+1)/j-1) := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) p.le
      _ = 1 := by field_simp;ring

private theorem byParts {q : ℕ} (a : ZMod q) (N : ℕ) :
    residue a N * scale N = residueLog a N + residue a N + ∑ j ∈ Ioc 0 N, residue a j*delta j := by
  induction N with
  | zero => simp [residue,residueLog]
  | succ N ih =>
    have hi : Ioc 0 (N+1)=insert (N+1) (Ioc 0 N) := by ext n;simp;omega
    let f : ℝ := if ((N+1:ℕ):ZMod q)=a then (ArithmeticFunction.moebius (N+1):ℝ) else 0
    have m : residue a (N+1)=residue a N+f := by
      unfold residue f;rw [hi,sum_insert (by simp),add_comm]
    have ml : residueLog a (N+1)=residueLog a N+f*Real.log ((N:ℝ)+1) := by
      unfold residueLog f
      rw [hi,sum_insert (by simp),add_comm]
      split_ifs <;> simp
    rw [hi,sum_insert (by simp),m,ml]
    dsimp [scale,delta] at *
    push_cast
    linarith only [ih]

private theorem unweight (k : ℕ) (red : reduced (k+1)) : reduced (k+2) := by
  obtain ⟨F,hF,logCap⟩ := weightedSaving k red
  obtain ⟨C,hC,cap⟩ := red
  obtain ⟨A,hA,pa⟩ := powerRoot k
  let E := 2^k*C
  have hE : 0≤E := by dsimp [E];positivity
  refine ⟨F+C+C*A+E,by positivity,?_⟩
  intro q _ a N
  by_cases zero : N=0
  · subst N;simp [residue]
  have np := Nat.pos_of_ne_zero zero
  let R := radius N
  have rp : 0<R := rpos N
  have seed (j : ℕ) : |residue (a:ZMod q) j| * radius j^k ≤ C*j := by
    have h : radius j^k ≤ radius j^(k+1) := by
      rw [pow_succ];exact le_mul_of_one_le_right (pow_nonneg (rpos j).le _) (radiusOne j)
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (cap q a j)
  have coarse (j : ℕ) : |residue (a:ZMod q) j| ≤ C*j :=
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (radiusOne j))).trans (seed j)
  have rootBound : (N.sqrt:ℝ) ≤ Real.sqrt (N:ℝ) := by
    have h : (N.sqrt:ℝ)*(N.sqrt:ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.sqrt_le N
    nlinarith only [h,Real.sqrt_nonneg (N:ℝ),Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),Nat.cast_nonneg (α:=ℝ) N.sqrt]
  let v := fun j : ℕ => |residue (a:ZMod q) j * delta j| * R^k
  have term (j : ℕ) (hj : j ∈ Ioc 0 N) :
      v j ≤ (if j≤N.sqrt then C*R^k else 0)+E := by
    obtain ⟨dp,db⟩ := deltaBounds (mem_Ioc.mp hj).1
    dsimp [v]
    rw [abs_mul,abs_of_nonneg dp]
    by_cases small : j≤N.sqrt
    · rw [if_pos small]
      have hh := mul_le_mul_of_nonneg_right (coarse j) dp
      have cc : |residue (a:ZMod q) j| *delta j ≤ C := by nlinarith only [hh,mul_le_mul_of_nonneg_left db hC]
      exact (mul_le_mul_of_nonneg_right cc (pow_nonneg rp.le _)).trans (le_add_of_nonneg_right hE)
    · rw [if_neg small,zero_add]
      have inc : N+1 ≤ (j+1)^2 := (Nat.succ_le_of_lt (Nat.lt_succ_sqrt' N)).trans
        (Nat.pow_le_pow_left (by omega : N.sqrt+1≤j+1) 2)
      have cmp : R ≤ 2*radius j := radiusCmp (by
        have h : (N:ℝ)+1 ≤ ((j:ℝ)+1)^2 := by exact_mod_cast inc
        nlinarith only [h,sq_nonneg ((j:ℝ)+1)])
      have pp := pow_le_pow_left₀ rp.le cmp k
      rw [mul_pow] at pp
      have mj := mul_le_mul_of_nonneg_left pp (abs_nonneg (residue (a:ZMod q) j))
      have hi : |residue (a:ZMod q) j| *R^k ≤ E*j := by
        dsimp [E];nlinarith only [mj,mul_le_mul_of_nonneg_left (seed j) (by positivity : (0:ℝ)≤2^k)]
      nlinarith only [mul_le_mul_of_nonneg_right hi dp,mul_le_mul_of_nonneg_left db hE]
  have sums := sum_le_sum term
  rw [sum_add_distrib,← sum_filter] at sums
  have filt : (Ioc 0 N).filter (fun j => j≤N.sqrt)=Ioc 0 N.sqrt := by
    ext j;simp only [mem_filter,mem_Ioc];have := Nat.sqrt_le_self N;omega
  rw [filt] at sums
  simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at sums
  have smallTot : (N.sqrt:ℝ)*(C*R^k) ≤ C*A*(N:ℝ) := by
    have hh := mul_le_mul rootBound (pa N np) (pow_nonneg rp.le k) (Real.sqrt_nonneg (N:ℝ))
    change (N.sqrt:ℝ)*R^k ≤ Real.sqrt N*(A*Real.sqrt N) at hh
    have g : (N.sqrt:ℝ)*R^k ≤ A*(N:ℝ) := by
      nlinarith only [hh,congrArg (A*·) (Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N))]
    nlinarith only [mul_le_mul_of_nonneg_left g hC]
  have tri : |residue (a:ZMod q) N| * scale N ≤ |residueLog (a:ZMod q) N| + |residue (a:ZMod q) N| +
      ∑ j ∈ Ioc 0 N, |residue (a:ZMod q) j*delta j| := by
    rw [← abs_of_nonneg (zero_le_one.trans (scaleOne N)),← abs_mul,byParts]
    exact (abs_add_le ..).trans (add_le_add (abs_add_le ..) (abs_sum_le_sum_abs ..))
  have z := mul_le_mul_of_nonneg_right tri (pow_nonneg rp.le k)
  dsimp [v] at sums
  rw [←sum_mul] at sums
  rw [pow_add,rsq]
  change _ * (R^k*scale N) ≤ _
  nlinarith only [z,sums,smallTot,seed N,logCap q a N]

private theorem sumMultiples {R : Type*} [AddCommMonoid R] (p N : ℕ) (hp : 0 < p) (f : ℕ → R) :
    (∑ k ∈ (range (N+1)).filter (fun k => p ∣ k), f k) =
      ∑ k ∈ range (N/p+1), f (p*k) := by
  refine sum_nbij' (i:=fun k => k/p) (j:=fun k => p*k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1))))
  · intro k hk
    have h := (Nat.le_div_iff_mul_le hp).mp (Nat.lt_succ_iff.mp (mem_range.mp hk))
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (by simpa only [mul_comm] using h)),
      dvd_mul_right ..⟩
  · intro k hk
    exact Nat.mul_div_cancel' (mem_filter.mp hk).2
  · intro k _
    exact Nat.mul_div_cancel_left k hp
  · intro k hk
    rw [Nat.mul_div_cancel' (mem_filter.mp hk).2]

private theorem countBound {q : ℕ} (a : ZMod q) (N : ℕ) :
    ((range (N+1)).filter (fun n : ℕ => (n : ZMod q) = a)).card ≤ N / q + 1 := by
  let S := (range (N+1)).filter fun n : ℕ => (n : ZMod q) = a
  have h := card_le_card_of_injOn (s:=S) (t:=range (N/q+1)) (fun n => n/q) (by
    intro n hn
    have hn' := mem_range.mp (mem_filter.mp hn).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : n ≤ N)))) (by
    intro i hi j hj he
    have hij : (i : ZMod q) = (j : ZMod q) :=
      (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have hm : i % q = j % q := by simpa only [ZMod.val_natCast] using congrArg ZMod.val hij
    change i / q = j / q at he
    calc i = i % q + q * (i / q) := (Nat.mod_add_div i q).symm
         _ = j % q + q * (j / q) := by rw [hm,he]
         _ = j := Nat.mod_add_div j q)
  simpa only [card_range] using h

private theorem asRange {q : ℕ} (a : ZMod q) (N : ℕ) : residue a N =
    ∑ n ∈ range (N+1), if (n:ZMod q)=a then (ArithmeticFunction.moebius n:ℝ) else 0 := by
  unfold residue
  rw [show range (N+1)=insert 0 (Ioc 0 N) by ext n;simp,sum_insert (by simp)]
  simp

private theorem residueCountBound {q : ℕ} [NeZero q] (a : ZMod q) (N : ℕ) : |residue a N| ≤ (N:ℝ)/q+1 := by
  classical
  rw [asRange,← sum_filter]
  let S := (range (N+1)).filter (fun n : ℕ => (n:ZMod q)=a)
  calc
    _ ≤ ∑ n ∈ S, |(ArithmeticFunction.moebius n:ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ S, (1:ℝ) := sum_le_sum (fun n _ => by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n)))
    _ = (S.card:ℝ) := by simp
    _ ≤ ((N/q:ℕ):ℝ)+1 := by exact_mod_cast countBound a N
    _ ≤ _ := add_le_add Nat.cast_div_le le_rfl

private def classSet {q : ℕ} [NeZero q] (a : ZMod q) (g : ℕ) : Finset (ZMod q) :=
  univ.filter (fun b => IsUnit b ∧ (g:ZMod q)*b=a)

private theorem classCard {q : ℕ} [NeZero q] (a : ZMod q) (g : ℕ) (hg : 0<g) (hdiv : g ∣ q) :
    (classSet a g).card ≤ g := by
  classical
  let d := q/g
  have back : g*d=q := Nat.mul_div_cancel' hdiv
  have hd : 0<d := Nat.pos_of_ne_zero (by rintro (z : d=0);rw [z,mul_zero] at back;exact NeZero.ne q back.symm)
  have embed := card_le_card_of_injOn (s:=classSet a g) (t:=range g) (fun b : ZMod q => b.val/d)
    (fun b _ => mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [back];exact ZMod.val_lt b))) (by
      intro b hb c hc same
      have eb := (mem_filter.mp hb).2.2
      have ec := (mem_filter.mp hc).2.2
      have e : (g*b.val:ℕ) ≡ (g*c.val:ℕ) [MOD q] := (ZMod.natCast_eq_natCast_iff ..).mp
        (by simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using eb.trans ec.symm)
      have lift : g*b.val ≡ g*c.val [MOD g*d] := by rw [back]; exact e
      have he : b.val%d=c.val%d := Nat.ModEq.mul_left_cancel' hg.ne' lift
      apply ZMod.val_injective
      change b.val/d=c.val/d at same
      calc b.val = b.val%d+d*(b.val/d) := (Nat.mod_add_div ..).symm
           _ = c.val%d+d*(c.val/d) := by rw [he,same]
           _ = _ := Nat.mod_add_div ..)
  simpa only [card_range] using embed

private theorem decompose {q : ℕ} [NeZero q] (a : ZMod q) (N : ℕ) :
    let g := a.val.gcd q
    residue a N=(ArithmeticFunction.moebius g:ℝ)*∑ b ∈ classSet a g, residue b (N/g) := by
  classical
  let g := a.val.gcd q
  let F := fun n : ℕ => if (n:ZMod q)=a then (ArithmeticFunction.moebius n:ℝ) else 0
  have gg : g ∣ q := Nat.gcd_dvd_right .. 
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  have gval {n : ℕ} (e : (n:ZMod q)=a) : n.gcd q=g := by
    have val : n%q=a.val := by simpa only [ZMod.val_natCast] using congrArg ZMod.val e
    exact (Nat.gcd_comm n q).trans ((Nat.gcd_rec q n).trans (by rw [val]))
  have restr : ∑ n ∈ range (N+1), F n = ∑ k ∈ range (N/g+1), F (g*k) := by
    rw [← sumMultiples g N gp F,sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : g ∣ n
    · rw [if_pos h]
    · have no : (n:ZMod q)≠a := fun e => h (gval e ▸ Nat.gcd_dvd_left n q)
      simp [F,h,no]
  have row (k : ℕ) : F (g*k) = (ArithmeticFunction.moebius g:ℝ)*
      (if (k:ZMod q) ∈ classSet a g then (ArithmeticFunction.moebius k:ℝ) else 0) := by
    dsimp only [F]
    by_cases h : ((g*k:ℕ):ZMod q)=a
    · rw [if_pos h]
      have hprod : (g:ZMod q)*(k:ZMod q)=a := by simpa only [Nat.cast_mul] using h
      by_cases unit : IsUnit (k:ZMod q)
      · have mem : (k:ZMod q) ∈ classSet a g := mem_filter.mpr ⟨mem_univ _,unit,hprod⟩
        have cop := ((ZMod.isUnit_iff_coprime k q).mp unit).coprime_dvd_right gg
        rw [if_pos mem,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime cop.symm,Int.cast_mul]
      · have no : (k:ZMod q) ∉ classSet a g := fun mem => unit (mem_filter.mp mem).2.1
        have ns : ¬Squarefree (g*k) := by
          intro hs
          have hk := Nat.coprime_div_gcd_of_squarefree hs (NeZero.ne q)
          rw [gval h,Nat.mul_div_cancel_left k gp] at hk
          exact unit ((ZMod.isUnit_iff_coprime k q).mpr hk)
        rw [if_neg no,ArithmeticFunction.moebius_eq_zero_of_not_squarefree ns,Int.cast_zero,mul_zero]
    · have no : (k:ZMod q) ∉ classSet a g := fun mem => h (by simpa only [Nat.cast_mul] using (mem_filter.mp mem).2.2)
      rw [if_neg h,if_neg no,mul_zero]
  change residue a N=(ArithmeticFunction.moebius g:ℝ)*∑ b ∈ classSet a g, residue b (N/g)
  rw [asRange]
  change (∑ n ∈ range (N+1), F n)=_
  rw [restr]
  simp_rw [row]
  rw [← mul_sum]
  congr 1
  simp_rw [asRange]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp

private theorem extend (k : ℕ) (red : reduced k) : allClasses k := by
  obtain ⟨C,hC,saved⟩ := red
  obtain ⟨A,hA,pa⟩ := powerRoot k
  refine ⟨2*A+2^k*C,by positivity,?_⟩
  intro q _ a N
  by_cases z : N=0
  · subst N;simp [residue]
  have np := Nat.pos_of_ne_zero z
  have n1 : (1:ℝ)≤N := by exact_mod_cast np
  have qp : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  let g := a.val.gcd q
  have hd : g ∣ q := Nat.gcd_dvd_right ..
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  by_cases large : N.sqrt < q
  · have r : Real.sqrt (N:ℝ) ≤ q := by
      have n := Nat.lt_succ_sqrt' N
      have m : N ≤ q^2 := n.le.trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt large) 2)
      have mr : (N:ℝ) ≤ (q:ℝ)^2 := by exact_mod_cast m
      nlinarith only [mr,qp,Real.sqrt_nonneg (N:ℝ),Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)]
    have rn : Real.sqrt N ≤ (N:ℝ) := by
      nlinarith only [n1,Real.sqrt_nonneg (N:ℝ),Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N),sq_nonneg ((N:ℝ)-1)]
    have nr : (N:ℝ)/q*Real.sqrt N ≤ N := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ qp).mpr (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _))
    have v := mul_le_mul (residueCountBound a N) (pa N np) (pow_nonneg (rpos N).le k) (by positivity : 0≤(N:ℝ)/q+1)
    nlinarith only [v,mul_le_mul_of_nonneg_left rn hA,mul_le_mul_of_nonneg_left nr hA,
      mul_nonneg (by positivity : 0≤2^k*C) (Nat.cast_nonneg (α:=ℝ) N)]
  · let y := N/g
    have gs : g≤N.sqrt := (Nat.le_of_dvd (NeZero.pos q) hd).trans (le_of_not_gt large)
    have gy : g≤y := (Nat.le_div_iff_mul_le gp).mpr ((Nat.mul_le_mul gs gs).trans (Nat.sqrt_le N))
    have hi := (Nat.div_lt_iff_lt_mul gp).mp (Nat.lt_succ_self (N/g))
    have bound : N+1 ≤ (y+1)^2 := (Nat.succ_le_of_lt hi).trans (by rw [pow_two];exact Nat.mul_le_mul_left _ (Nat.le_succ_of_le gy))
    have rc : radius N ≤ 2*radius y := radiusCmp (by
      have b : (N:ℝ)+1 ≤ ((y:ℝ)+1)^2 := by exact_mod_cast bound
      nlinarith only [b,sq_nonneg ((y:ℝ)+1)])
    have terms : (∑ b ∈ classSet a g, |residue b y|)*radius y^k ≤ (g:ℝ)*(C*(y:ℝ)) := by
      rw [sum_mul]
      calc
        _ ≤ ∑ _b ∈ classSet a g, C*(y:ℝ) := sum_le_sum (fun b hb => by
          have hu : IsUnit b := (mem_filter.mp hb).2.1
          simpa only [hu.unit_spec] using saved q hu.unit y)
        _ = ((classSet a g).card:ℝ)*(C*(y:ℝ)) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast classCard a g gp hd) (by positivity)
    have ab : |residue a N| ≤ ∑ b ∈ classSet a g, |residue b y| := by
      have split := decompose a N
      change residue a N=(ArithmeticFunction.moebius g:ℝ)*∑ b ∈ classSet a g, residue b y at split
      rw [split,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=g))).trans
        (abs_sum_le_sum_abs _ _)
    have yd : (g:ℝ)*(y:ℝ) ≤ N := by exact_mod_cast (by rw [mul_comm];exact Nat.div_mul_le_self N g : g*y ≤ N)
    have pp := pow_le_pow_left₀ (rpos N).le rc k
    rw [mul_pow] at pp
    have h := mul_le_mul ab pp (pow_nonneg (rpos N).le _) (sum_nonneg (fun _ _ => abs_nonneg _))
    have b : (∑ b ∈ classSet a g, |residue b y|)*radius y^k ≤ C*(N:ℝ) := terms.trans
      (by nlinarith only [mul_le_mul_of_nonneg_left yd hC])
    nlinarith only [h,mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ)≤2^k),
      mul_nonneg hA (Nat.cast_nonneg (α:=ℝ) N)]

theorem solution : (∀ k : ℕ, reduced k) ∧ (∀ k : ℕ, allClasses k) ∧ (∀ k : ℕ, harmonic k) := by
  obtain ⟨C,hC,_,old⟩ := GRH.uniform_logarithmic_moebius_bounds_over_all_residue_classes
  have base' (k : ℕ) (hk : k ≤ 2) : reduced k := by
    refine ⟨C,hC,?_⟩
    intro q _ a N
    have cmp := pow_le_pow_right₀ (radiusOne N) hk
    rw [rsq] at cmp
    exact (mul_le_mul_of_nonneg_left cmp (abs_nonneg _)).trans (old q a N)
  have red : ∀ k : ℕ, reduced k := by
    intro k
    cases k with
    | zero => exact base' 0 (by decide)
    | succ n =>
      induction n with
      | zero => exact base' 1 (by decide)
      | succ n ih => exact unweight n ih
  exact ⟨red,fun k => extend k (red k),fun k => GRH.coprime_reciprocal_transfer_preserves_every_logarithmic_order k (red k)⟩
