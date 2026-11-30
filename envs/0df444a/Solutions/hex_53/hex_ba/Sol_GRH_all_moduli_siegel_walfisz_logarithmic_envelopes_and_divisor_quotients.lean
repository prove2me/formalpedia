-- Prove2me | solution 1 for GRH.all_moduli_siegel_walfisz_logarithmic_envelopes_and_divisor_quotients
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T07:17:54.905657+00:00
-- url     : https://prove2.me/submissions/d405988c-be4b-483c-878b-b7db9bad692e

import Definitions.hex_5e.hex_71.Def_GRH_LogarithmicMoebius
import Theorems.hex_49.hex_f1.Thm_SWPort_Davenport_siegel_walfisz_ap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter Topology GRH.LogarithmicMoebius

/- The divisor-quotient grouping is adapted from the accepted fixed-modulus proof.
https://prove2.me/submissions/900dfb38-3b64-471e-808d-d48f2a0c0cfe
The residue-count injection is from https://prove2.me/submissions/dc0048dc-5648-4712-8b8c-07d527bc5d09 . -/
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

private theorem polyExp (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    x^k ≤ (k.factorial:ℝ)*Real.exp x := by
  have h := (div_le_iff₀ (by positivity : (0:ℝ)<k.factorial)).mp (Real.pow_div_factorial_le_exp x hx k)
  linarith only [h]

private theorem absorb (k : ℕ) (c : ℝ) (hc : 0<c) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ t : ℝ, 0≤t → Real.exp (-c*Real.sqrt t)*(1+t)^k ≤ E := by
  let B := 1+1/c
  let E := B^(2*k)*((2*k).factorial:ℝ)*Real.exp 1
  have b : 0≤B := by dsimp [B]; positivity
  refine ⟨E,by dsimp [E]; positivity,fun t ht => ?_⟩
  let y := Real.sqrt t
  have hy : 0≤y := Real.sqrt_nonneg _
  have h2 : y^2=t := Real.sq_sqrt ht
  have z : 0≤1+c*y := by positivity
  have by' : 1+y ≤ B*(1+c*y) := by
    have h : 1/c*(c*y)=y := by field_simp
    dsimp [B]
    nlinarith only [h,(div_nonneg zero_le_one hc.le),mul_nonneg hc.le hy]
  have h1 : (1+t)^k ≤ B^(2*k)*(1+c*y)^(2*k) := by
    calc
      _ ≤ ((1+y)^2)^k := pow_le_pow_left₀ (by linarith) (by nlinarith only [h2,hy]) _
      _ = (1+y)^(2*k) := (pow_mul ..).symm
      _ ≤ (B*(1+c*y))^(2*k) := pow_le_pow_left₀ (by linarith) by' _
      _ = _ := mul_pow .. 
  change Real.exp (-c*y)*(1+t)^k ≤ E
  rw [neg_mul,Real.exp_neg,inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have fact := polyExp (2*k) (1+c*y) z
  rw [Real.exp_add] at fact
  exact h1.trans ((mul_le_mul_of_nonneg_left fact (pow_nonneg b _)).trans_eq (by dsimp [E]; ring))

private noncomputable def err {q : ℕ} (a : (ZMod q)ˣ) (m : ℕ) : ℝ :=
  |psi (a : ZMod q) m-((m:ℝ)+1)/q.totient|

private theorem psiTrivial {q : ℕ} [NeZero q] (a : ZMod q) (m : ℕ) :
    0 ≤ psi a m ∧ psi a m ≤ (((m:ℝ)+1)/q+1)*Real.log ((m:ℝ)+1) := by
  classical
  let S := (Ioc 0 m).filter fun n : ℕ => (n : ZMod q)=a
  have eq : psi a m = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by simp [psi,S,sum_filter]
  have H : S ⊆ (range (m+1)).filter (fun n : ℕ => (n : ZMod q)=a) := by
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2),he⟩
  have hs : (S.card:ℝ) ≤ ((m:ℝ)+1)/q+1 := by
    have ee : S.card ≤ m/q+1 := (card_le_card H).trans (countBound a m)
    have card : (S.card:ℝ) ≤ ((m/q:ℕ):ℝ)+1 := by exact_mod_cast ee
    have quo : ((m/q:ℕ):ℝ) ≤ ((m:ℝ)+1)/(q:ℝ) := Nat.cast_div_le.trans
      (div_le_div_of_nonneg_right (show (m:ℝ)≤(m:ℝ)+1 by linarith) (Nat.cast_nonneg _))
    linarith only [card,quo]
  have hl : 0 ≤ Real.log ((m:ℝ)+1) := Real.log_nonneg (by simp)
  rw [eq]
  refine ⟨sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg),?_⟩
  calc
    _ ≤ ∑ _n ∈ S, Real.log ((m:ℝ)+1) := sum_le_sum (fun n hn => by
      have h := mem_Ioc.mp (mem_filter.mp hn).1
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast h.1)
        (by exact_mod_cast Nat.le_succ_of_le h.2)))
    _ = (S.card:ℝ)*Real.log ((m:ℝ)+1) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hl

private theorem envelope (k : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (m : ℕ),
      err a m*(scale m)^k ≤ C*((m:ℝ)+1) := by
  let A := 2*(k+1)
  have hA : (0:ℝ)<(A:ℕ) := by dsimp [A]; positivity
  obtain ⟨c,B,hc,hB,sw⟩ := SWPort.Davenport.siegel_walfisz_ap (A:ℝ) hA
  obtain ⟨E,hE,ha⟩ := absorb k c hc
  let P := (2:ℝ)^k
  let F := ((k+1).factorial:ℝ)*Real.exp 1
  have hP : 0 ≤ P := by positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  refine ⟨B*E+3*P+F,by positivity,fun q _ a m => ?_⟩
  let x := (m:ℝ)+1
  let t := Real.log x
  have hx : 1 ≤ x := by dsimp [x]; simp
  have htt : 0 ≤ t := Real.log_nonneg hx
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hphi : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have ht : 0<x := zero_lt_one.trans_le hx
  have main : 0 ≤ x/(q.totient:ℝ) := by positivity
  have tr := psiTrivial (a:ZMod q) m
  change 0≤psi (a:ZMod q) m ∧ psi (a:ZMod q) m ≤ (x/q+1)*t at tr
  have he : err a m ≤ (x/q+1)*t+x/(q.totient:ℝ) := by
    unfold err
    exact (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg tr.1]; exact tr.2) (by rw [abs_of_nonneg main]))
  change err a m*(1+t)^k ≤ (B*E+3*P+F)*x
  have ww : 0≤(1+t)^k := by positivity
  by_cases ht1 : 1≤t
  · by_cases small : (q:ℝ) ≤ t^A
    · have hm : 2 ≤ m+1 := by
        by_contra bad
        have h0 : m=0 := by omega
        norm_num [t,x,h0] at ht1
      have hu := (ZMod.isUnit_iff_coprime (a:ZMod q).val q).mp
        (by simpa only [ZMod.natCast_zmod_val] using a.isUnit)
      have h := sw (m+1) q (a:ZMod q).val hm (NeZero.pos q)
        (by simpa only [Real.rpow_natCast,Nat.cast_add,Nat.cast_one] using small) hu
      have eq : SWPort.Davenport.psiAP (m+1) q (a:ZMod q).val = psi (a:ZMod q) m := by
        unfold SWPort.Davenport.psiAP psi
        rw [show range (m+1)=insert 0 (Ioc 0 m) by ext n; simp,sum_insert (by simp)]
        simp
      rw [eq,Nat.cast_add,Nat.cast_one] at h
      change err a m ≤ B*x*Real.exp (-c*Real.sqrt t) at h
      calc
        _ ≤ B*x*(Real.exp (-c*Real.sqrt t)*(1+t)^k) := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h ww
        _ ≤ B*x*E := mul_le_mul_of_nonneg_left (ha t htt) (by positivity)
        _ ≤ _ := by nlinarith only [mul_nonneg hP ht.le,mul_nonneg hF ht.le]
    · have te : (1+t)^k ≤ P*t^k := by
        simpa only [mul_pow] using pow_le_pow_left₀ (show 0≤1+t by linarith) (show 1+t ≤ 2*t by linarith) k
      have tq : t^(k+1) ≤ (q:ℝ) := (pow_le_pow_right₀ ht1 (by dsimp [A]; omega : k+1≤A)).trans (le_of_not_ge small)
      have tt : (t^k)^2 ≤ (q:ℝ) := by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ ht1 (by dsimp [A];omega : k*2≤A)).trans (le_of_not_ge small)
      have ph : t^k ≤ 2*(q.totient:ℝ) := by nlinarith only [tt,phiLower q,hphi,pow_nonneg htt k,sq_nonneg (q.totient:ℝ)]
      have sc : t*(1+t)^k ≤ P*(q:ℝ) := by
        calc
          _ ≤ t*(P*t^k) := mul_le_mul_of_nonneg_left te htt
          _ = P*t^(k+1) := by rw [pow_succ];ring
          _ ≤ _ := mul_le_mul_of_nonneg_left tq hP
      have pc : (1+t)^k ≤ (2*P)*(q.totient:ℝ) := te.trans
        ((mul_le_mul_of_nonneg_left ph hP).trans_eq (by ring))
      have singleton : t*(1+t)^k ≤ F*x := by
        have fact := polyExp (k+1) (1+t) (by positivity)
        rw [Real.exp_add,Real.exp_log ht] at fact
        exact (mul_le_mul_of_nonneg_right (show t ≤ 1+t by linarith) ww).trans
          ((by rw [pow_succ];ring : (1+t)*(1+t)^k = (1+t)^(k+1)).trans_le (fact.trans_eq (by dsimp [F];ring)))
      have sd : (x/q)*(t*(1+t)^k) ≤ x*P := by
        calc _ ≤ (x/q)*(P*(q:ℝ)) := mul_le_mul_of_nonneg_left sc (by positivity)
             _ = _ := by field_simp
      have pd : (x/(q.totient:ℝ))*(1+t)^k ≤ x*(2*P) := by
        calc _ ≤ (x/(q.totient:ℝ))*((2*P)*(q.totient:ℝ)) := mul_le_mul_of_nonneg_left pc main
             _ = _ := by field_simp [ne_of_gt (zero_lt_one.trans_le hphi)]
      exact (mul_le_mul_of_nonneg_right he ww).trans (by nlinarith only [sd,pd,singleton,mul_nonneg (mul_nonneg hB.le hE) ht.le])
  · have tw : (1+t)^k ≤ P := pow_le_pow_left₀ (by positivity) (by linarith) _
    have basic : err a m ≤ 3*x := he.trans (by
      have v := mul_le_mul_of_nonneg_left (show t≤1 by linarith) (show 0≤x/q+1 by positivity)
      linarith [div_le_self ht.le hq,div_le_self ht.le hphi])
    exact (mul_le_mul basic tw ww (by positivity)).trans (by nlinarith only [mul_nonneg (mul_nonneg hB.le hE) ht.le,mul_nonneg hF ht.le])

private theorem dyadic : ∃ K : ℝ, 0≤K ∧ ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (j m : ℕ),
    2^j ≤ m → m<2^(j+1) → err a m ≤ K*(2:ℝ)^j/((j:ℝ)+1)^2 := by
  obtain ⟨C,hC,h⟩ := envelope 2
  let l := Real.log 2
  have hl : 0<l := Real.log_pos (by norm_num)
  have hl1 : l≤1 := by dsimp [l]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine ⟨2*C/l^2,by positivity,fun q _ a j m lo hi => ?_⟩
  have h1 : ((j:ℝ)+1)*l ≤ scale m := by
    have a1 : (2:ℝ)^j ≤ (m:ℝ)+1 := (by exact_mod_cast lo : (2:ℝ)^j ≤ m).trans (by linarith)
    have e := Real.log_le_log (by positivity) a1
    rw [Real.log_pow] at e
    unfold scale
    linarith only [e,hl1]
  have h2 : (m:ℝ)+1 ≤ 2*(2:ℝ)^j := by
    have h' := Nat.succ_le_of_lt hi
    rw [pow_succ,mul_comm] at h'
    exact_mod_cast h'
  have v := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 2)
    (show 0≤err a m from abs_nonneg _)).trans ((h q a m).trans (mul_le_mul_of_nonneg_left h2 hC))
  apply (le_div_iff₀ (by positivity)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
  nlinarith only [v]

private theorem grouped (N : ℕ) (v : ℕ → ℝ) (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (hs : Summable b) (h : ∀ d ∈ Ioc 0 N, let j := Nat.log 2 (N/d); v d ≤ (2:ℝ)^j*b j) :
    ∑ d ∈ Ioc 0 N, v d ≤ (N:ℝ)*∑' j, b j := by
  classical
  let g := fun d : ℕ => Nat.log 2 (N/d)
  have hg (d : ℕ) (_ : d ∈ Ioc 0 N) : g d ∈ range (N+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((Nat.log_le_self _ _).trans (Nat.div_le_self ..)))
  rw [← sum_fiberwise_of_maps_to hg]
  calc
    _ ≤ ∑ j ∈ range (N+1), (N:ℝ)*b j := by
      apply sum_le_sum
      intro j _
      let S := (Ioc 0 N).filter fun d => g d=j
      have hsub : S ⊆ Ioc 0 (N/2^j) := by
        intro d hd
        obtain ⟨hm,he⟩ := mem_filter.mp hd
        have ⟨hd0,hdN⟩ := mem_Ioc.mp hm
        have hdiv := Nat.pow_log_le_self 2 (Nat.div_pos hdN hd0).ne'
        change 2^(g d) ≤ N/d at hdiv
        rw [he] at hdiv
        exact mem_Ioc.mpr ⟨hd0,(Nat.le_div_iff_mul_le (by positivity)).mpr
          (by simpa only [mul_comm] using (Nat.le_div_iff_mul_le hd0).mp hdiv)⟩
      have hcard : S.card * 2^j ≤ N :=
        (Nat.le_div_iff_mul_le (by positivity)).mp (by simpa only [Nat.card_Ioc,Nat.sub_zero] using card_le_card hsub)
      calc
        _ ≤ ∑ _d ∈ S, (2:ℝ)^j*b j := sum_le_sum (fun d hd => by
          have h' := h d (mem_filter.mp hd).1
          change v d ≤ (2:ℝ)^(g d)*b (g d) at h'
          rwa [(mem_filter.mp hd).2] at h')
        _ = ((S.card : ℝ)*(2:ℝ)^j)*b j := by simp [mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hb j)
    _ = (N:ℝ)*∑ j ∈ range (N+1), b j := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun j _ => hb j)) (Nat.cast_nonneg _)

private theorem quotientTotal :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (N : ℕ) (b : ℕ → (ZMod q)ˣ),
      (∑ d ∈ Ioc 0 N, |psi (b d : ZMod q) (N/d) - (N:ℝ)/(d:ℝ)/(q.totient:ℝ)|) ≤ C*(N:ℝ) := by
  classical
  obtain ⟨K,hK,h⟩ := dyadic
  let w := fun j : ℕ => (((j:ℝ)+1)^2)⁻¹
  have hw : Summable w := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1<2)))
  have hwn (j : ℕ) : 0 ≤ w j := by dsimp [w]; positivity
  refine ⟨(∑' j, K*w j)+1,add_nonneg (tsum_nonneg (fun j => mul_nonneg hK (hwn j))) zero_le_one,fun q _ N b => ?_⟩
  have htot : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hb (d : ℕ) (hd : d ∈ Ioc 0 N) := h q (b d) (Nat.log 2 (N/d)) (N/d)
    (Nat.pow_log_le_self 2 (Nat.div_pos (mem_Ioc.mp hd).2 (mem_Ioc.mp hd).1).ne')
    (Nat.lt_pow_succ_log_self (by decide : 1<2) _)
  have hs := grouped N (fun d => err (b d) (N/d)) (fun j => K*w j)
    (fun j => mul_nonneg hK (hwn j)) (hw.mul_left K) (fun d hd => (hb d hd).trans_eq (by dsimp [w];ring))
  have ha (d : ℕ) (hd : d ∈ Ioc 0 N) :
      |psi (b d : ZMod q) (N/d) - (N:ℝ)/d/q.totient| ≤ err (b d) (N/d)+1 := by
    have hd0 := (mem_Ioc.mp hd).1
    have hdp : (0:ℝ) < d := by exact_mod_cast hd0
    have lo : ((N/d : ℕ):ℝ) ≤ (N:ℝ)/d := Nat.cast_div_le
    have hi : (N:ℝ)/d ≤ ((N/d : ℕ):ℝ)+1 := (div_le_iff₀ hdp).mpr (by
      have hh' := (Nat.div_lt_iff_lt_mul hd0).mp (Nat.lt_succ_self (N/d))
      exact_mod_cast hh'.le)
    let m := ((N/d : ℕ):ℝ)+1
    have hdiff : |m/(q.totient:ℝ)-((N:ℝ)/d)/(q.totient:ℝ)| ≤ 1 := by
      rw [← sub_div,abs_div,abs_of_nonneg (by dsimp [m]; linarith only [hi]),abs_of_nonneg (Nat.cast_nonneg _)]
      exact (div_le_one₀ (by linarith : (0:ℝ)<q.totient)).mpr (by dsimp [m];linarith only [lo,htot])
    exact (abs_sub_le _ (m/(q.totient:ℝ)) _).trans (add_le_add le_rfl hdiff)
  calc
    _ ≤ ∑ d ∈ Ioc 0 N, (err (b d) (N/d)+1) := sum_le_sum ha
    _ = (∑ d ∈ Ioc 0 N, err (b d) (N/d))+(N:ℝ) := by simp [sum_add_distrib]
    _ ≤ _ := by linarith only [hs]


theorem solution :
    (∀ k : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) (m : ℕ),
      |psi (a:ZMod q) m-((m:ℝ)+1)/q.totient| * (scale m)^k ≤ C*((m:ℝ)+1)) ∧
    (∃ C : ℝ, 0≤C ∧ ∀ (q : ℕ) [NeZero q] (N : ℕ) (b : ℕ → (ZMod q)ˣ),
      (∑ d ∈ Ioc 0 N, |psi (b d : ZMod q) (N/d) - (N:ℝ)/d/q.totient|) ≤ C*(N:ℝ)) := by
  exact ⟨envelope,quotientTotal⟩
