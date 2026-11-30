-- Prove2me | solution 1 for RationalEllipsoid.canonical_update_realizer
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T15:29:36.92279+00:00
-- url     : https://prove2.me/submissions/1136d06b-09ea-439b-8a3f-e15ae75e03e6

import Mathlib
import Definitions.hex_f4.hex_9b.Def_EdgeSublinearMWIS_Main_BinaryOracleImplementation

/-! The finite arithmetic implementation and proof are extracted from the accepted
Prove2Me proof of EdgeSublinearMWIS.Main.exact_binary_oracle_feasibility
(Apache-2.0), for reuse independently of its binary-hull application. -/


noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem increment_value (L : List Bool) : value (increment L)=value L+1 := by
  induction L with
  | nil => rfl
  | cons b L ih => cases b <;> simp [increment,value,ih] <;> omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open RawStack

theorem word_length (A B : List Bool) : (word A B).length=A.length+B.length+1 := by
   have hh := (iter_lists (A,(B,(false,[]))) (A.length+B.length+1)).2.2
   simpa only [word,List.length_reverse,List.length_nil,Nat.zero_add] using hh

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem trim_length (L : List Bool) : (trim L).length≤ L.length := by
   induction L with
   | nil => simp [trim]
   | cons b L ih =>
     by_cases hT : trim L=[]
     · cases b <;> simp [trim,hT]
     · simp [trim,hT]; omega

 theorem value_lt (L : List Bool) : value L<2^L.length := by
   induction L with
   | nil => simp [value]
   | cons b L ih => cases b <;> simp [value,pow_succ] <;> omega

theorem trim_length_of_lt (L : List Bool) (B : ℕ) (hB : value L<2^B) : (trim L).length≤ B := by
   by_cases hL : trim L=[]
   · simp [hL]
   · have hp := trim_lower L hL
     rw [trim_value] at hp
     have hh : (trim L).length-1< B := by
       by_contra hn
       have hpow := Nat.pow_le_pow_right (by omega : 1≤2) (by omega : B≤(trim L).length-1)
       omega
     omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinarySubtract
open RawStack

theorem bit_balance (a b c : Bool) :
     a.toNat+2*((!a && (b || c)) || (b && c)).toNat=b.toNat+c.toNat+(xor (xor a b) c).toNat := by
   cases a <;> cases b <;> cases c <;> decide

theorem step_potential (s : State) : potential (step s)=potential s := by
   rcases s with ⟨A,B,c,R⟩
   have ha := BinaryAdder.value_head_tail A
   have hb := BinaryAdder.value_head_tail B
   have hf := bit_balance (A.headD false) (B.headD false) c
   have haZ : (value A:ℤ)=(A.headD false).toNat+2*(value A.tail:ℤ) := by exact_mod_cast ha
   have hbZ : (value B:ℤ)=(B.headD false).toNat+2*(value B.tail:ℤ) := by exact_mod_cast hb
   have hfZ : ((A.headD false).toNat:ℤ)+2*((!A.headD false && (B.headD false || c)) || (B.headD false && c)).toNat=
       (B.headD false).toNat+c.toNat+(xor (xor (A.headD false) (B.headD false)) c).toNat := by exact_mod_cast hf
   simp only [potential,step,List.reverse_cons,BinaryAdder.value_append,List.length_reverse,List.length_cons,pow_succ,value,Nat.mul_zero,Nat.add_zero]
   push_cast
   rw [haZ,hbZ]
   have hh := congrArg (fun z : ℤ => (2:ℤ)^R.length*z) hfZ
   nlinarith only [hh]

 theorem iter_potential (s : State) (t : ℕ) : potential (step^[t] s)=potential s := by
   induction t with
   | zero => rfl
   | succ t ih => rw [Function.iterate_succ_apply']; exact (step_potential _).trans ih

 theorem iter_lists (s : State) (t : ℕ) :
     (step^[t] s).1=s.1.drop t ∧ (step^[t] s).2.1=s.2.1.drop t ∧
       (step^[t] s).2.2.2.length=s.2.2.2.length+t := by
   induction t with
   | zero => simp
   | succ t ih =>
     rw [Function.iterate_succ_apply']
     simp only [step,ih.1,ih.2.1,ih.2.2,List.length_cons]
     exact ⟨List.tail_drop,List.tail_drop,by omega⟩

 theorem raw_balance (A B : List Bool) : value A+2^(A.length+B.length+1)*(raw A B).1.toNat=value B+value (raw A B).2 := by
   let n := A.length+B.length+1
   let s : State := (A,(B,(false,[])))
   let t := step^[n] s
   have hh := iter_potential s n
   have hl := iter_lists s n
   have hA : t.1=[] := by rw [hl.1]; exact List.drop_eq_nil_of_le (by dsimp [n,s]; omega)
   have hB : t.2.1=[] := by rw [hl.2.1]; exact List.drop_eq_nil_of_le (by dsimp [n,s]; omega)
   have hlen : t.2.2.2.length=n := by simpa only [s,List.length_nil,Nat.zero_add] using hl.2.2
   change potential t=potential s at hh
   dsimp only [potential] at hh
   rw [hA,hB,hlen] at hh
   dsimp only [s] at hh
   simp only [value,List.reverse_nil,List.length_nil,pow_zero,Bool.toNat_false,Int.ofNat_zero,zero_sub,mul_one] at hh
   have heq : (value A:ℤ)+(2:ℤ)^n*(t.2.2.1.toNat:ℤ)=(value B:ℤ)+(value t.2.2.2.reverse:ℤ) := by linarith only [hh]
   exact_mod_cast heq

 theorem raw_length (A B : List Bool) : (raw A B).2.length=A.length+B.length+1 := by
   have hh := (iter_lists (A,(B,(false,[]))) (A.length+B.length+1)).2.2
   simpa only [raw,List.length_reverse,List.length_nil,Nat.zero_add] using hh

 theorem less_iff (A B : List Bool) : less A B=true ↔ value A< value B := by
   have hb := raw_balance A B
   have hl := value_lt (raw A B).2
   rw [raw_length] at hl
   unfold less
   cases h : (raw A B).1 <;> simp only [h,Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.mul_one,Nat.add_zero] at hb ⊢ <;> simp only [Bool.false_eq_true,false_iff,true_iff] <;> omega

 theorem difference_value (A B : List Bool) : value (difference A B)=value A-value B := by
   unfold difference
   by_cases h : (raw A B).1=true
   · rw [if_pos h]
     have hh := (less_iff A B).mp h
     simp [value,Nat.sub_eq_zero_of_le hh.le]
   · have hb := raw_balance A B
     have hf : (raw A B).1=false := Bool.eq_false_iff.mpr h
     rw [hf,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at hb
     rw [if_neg h,trim_value]
     omega

 theorem difference_canonical (A B : List Bool) : trim (difference A B)=difference A B := by
   unfold difference
   split_ifs
   · rfl
   · exact trim_idem _

 theorem difference_length (A B : List Bool) : (difference A B).length≤ A.length := by
   rw [← difference_canonical A B]
   apply trim_length_of_lt
   rw [difference_value]
   exact (Nat.sub_le _ _).trans_lt (value_lt A)

end EdgeSublinearMWIS.Main.BinarySubtract
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem multiply_fold_value (A B S : List Bool) :
     value (B.foldl (fun s b => multiplyStep (b,s)) (A,S)).2=value S+value A*value B := by
   induction B generalizing A S with
   | nil => simp [value]
   | cons b B ih =>
     rw [List.foldl_cons]
     change value (B.foldl _ (false::A,if b then trim (BinaryAdder.word S A) else S)).2=_
     rw [ih]
     cases b <;> simp only [Bool.false_eq_true,if_false,if_true,trim_value,BinaryAdder.word_value,value,Bool.toNat_false,Bool.toNat_true] <;> ring

 theorem multiply_value (A B : List Bool) : value (multiply A B)=value A*value B := by
   rw [multiply,trim_value,multiply_fold_value]
   simp [value]

 theorem product_lt (A B : List Bool) : value A*value B<2^(A.length+B.length) := by
   calc
     _ ≤ value A*2^B.length := Nat.mul_le_mul_left _ (value_lt B).le
     _ < 2^A.length*2^B.length := Nat.mul_lt_mul_of_pos_right (value_lt A) (by positivity)
     _ = _ := (pow_add _ _ _).symm

 theorem multiply_length (A B : List Bool) : (multiply A B).length≤ A.length+B.length := by
   apply trim_length_of_lt
   rw [multiply_fold_value]
   simpa only [value,Nat.zero_add] using product_lt A B

 theorem multiply_first_length (A B S : List Bool) :
     (B.foldl (fun s b => multiplyStep (b,s)) (A,S)).1.length=A.length+B.length := by
   induction B generalizing A S with
   | nil => simp
   | cons b B ih =>
     rw [List.foldl_cons]
     change (B.foldl _ (false::A,if b then trim (BinaryAdder.word S A) else S)).1.length=_
     rw [ih]
     simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

 theorem multiply_canonical (A B S : List Bool) (hS : trim S=S) :
     trim (B.foldl (fun s b => multiplyStep (b,s)) (A,S)).2=(B.foldl (fun s b => multiplyStep (b,s)) (A,S)).2 := by
   induction B generalizing A S with
   | nil => exact hS
   | cons b B ih =>
     rw [List.foldl_cons]
     apply ih
     cases b
     · exact hS
     · exact trim_idem _

 theorem multiply_prefix_length (A B : List Bool) (j : ℕ) :
     ((B.take j).foldl (fun s b => multiplyStep (b,s)) (A,[])).2.length≤ A.length+B.length := by
   let P := (B.take j).foldl (fun s b => multiplyStep (b,s)) (A,[])
   have hc : trim P.2=P.2 := multiply_canonical A (B.take j) [] rfl
   rw [← hc]
   apply trim_length_of_lt
   have hfull := multiply_fold_value A B []
   rw [← List.take_append_drop j B,List.foldl_append] at hfull
   have hpartial := multiply_fold_value P.1 (B.drop j) P.2
   change value ((B.drop j).foldl _ P).2=_ at hfull
   rw [hpartial,List.take_append_drop] at hfull
   have hle : value P.2≤ value A*value B := by simpa only [value,Nat.zero_add] using (show value P.2≤ value []+value A*value B by omega)
   exact hle.trans_lt (product_lt A B)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem divideStep_base (b : Bool) (B R Q : List Bool) : (divideStep (b,(B,(R,Q)))).1=B := by
   dsimp only [divideStep]
   split_ifs <;> rfl

 theorem divideStep_balance (b : Bool) (B R Q : List Bool) :
     value (divideStep (b,(B,(R,Q)))).2.1+value B*value (divideStep (b,(B,(R,Q)))).2.2=
       b.toNat+2*(value R+value B*value Q) := by
   unfold divideStep
   by_cases h : BinarySubtract.less (b::R) B=true
   · rw [if_pos h]
     rw [trim_value]
     have hb := (BinarySubtract.less_iff _ _).mp h
     simp only [value,Bool.toNat_false]
     ring
   · rw [if_neg h]
     rw [BinarySubtract.difference_value]
     have hb : value B≤ value (b::R) := by
       exact Nat.le_of_not_gt (fun hh => h ((BinarySubtract.less_iff _ _).mpr hh))
     have he := Nat.sub_add_cancel hb
     simp only [value,Bool.toNat_true] at he ⊢
     nlinarith only [he]

 theorem divideStep_remainder (b : Bool) (B R Q : List Bool) (hB : 0< value B) (hR : value R< value B) :
     value (divideStep (b,(B,(R,Q)))).2.1< value B := by
   unfold divideStep
   by_cases h : BinarySubtract.less (b::R) B=true
   · rw [if_pos h]
     rw [trim_value]
     exact (BinarySubtract.less_iff _ _).mp h
   · rw [if_neg h,BinarySubtract.difference_value]
     have hb : value B≤ value (b::R) := Nat.le_of_not_gt (fun hh => h ((BinarySubtract.less_iff _ _).mpr hh))
     have hbit : b.toNat≤1 := by cases b <;> decide
     simp only [value] at hb ⊢
     omega

 theorem divide_fold_base (L B R Q : List Bool) :
     (L.foldl (fun s b => divideStep (b,s)) (B,(R,Q))).1=B := by
   induction L generalizing R Q with
   | nil => rfl
   | cons b L ih =>
     rw [List.foldl_cons]
     have hs := divideStep_base b B R Q
     generalize he : divideStep (b,(B,(R,Q)))=s at *
     rcases s with ⟨B',R',Q'⟩
     dsimp only at hs
     subst B'
     exact ih R' Q'

 theorem divide_fold_balance (L B R Q : List Bool) :
     let s := L.foldl (fun s b => divideStep (b,s)) (B,(R,Q))
     value s.2.1+value B*value s.2.2=value L.reverse+2^L.length*(value R+value B*value Q) := by
   induction L generalizing R Q with
   | nil => simp [value]
   | cons b L ih =>
     dsimp only
     rw [List.foldl_cons]
     have hbase := divideStep_base b B R Q
     have hstep := divideStep_balance b B R Q
     generalize he : divideStep (b,(B,(R,Q)))=s at *
     rcases s with ⟨B',R',Q'⟩
     dsimp only at hbase hstep
     subst B'
     have hh := ih R' Q'
     dsimp only at hh
     rw [hh,List.reverse_cons,BinaryAdder.value_append]
     simp only [value,List.length_reverse,List.length_cons,pow_succ,Nat.mul_zero,Nat.add_zero]
     rw [hstep]
     ring

 theorem divide_fold_remainder (L B R Q : List Bool) (hB : 0< value B) (hR : value R< value B) :
     value (L.foldl (fun s b => divideStep (b,s)) (B,(R,Q))).2.1< value B := by
   induction L generalizing R Q with
   | nil => exact hR
   | cons b L ih =>
     rw [List.foldl_cons]
     have hbase := divideStep_base b B R Q
     have hstep := divideStep_remainder b B R Q hB hR
     generalize he : divideStep (b,(B,(R,Q)))=s at *
     rcases s with ⟨B',R',Q'⟩
     dsimp only at hbase hstep
     subst B'
     exact ih R' Q' hstep

 theorem divide_value (A B : List Bool) (hB : 0< value B) :
     value (divide A B).1=value A/value B ∧ value (divide A B).2=value A%value B := by
   have hb := divide_fold_balance A.reverse B [] []
   have hr := divide_fold_remainder A.reverse B [] [] hB (by simpa only [value] using hB)
   dsimp only at hb
   simp only [List.reverse_reverse,value,Nat.mul_zero,Nat.add_zero] at hb
   have he := (Nat.div_mod_unique hB).mpr ⟨hb,hr⟩
   dsimp only [divide]
   simp only [trim_value]
   exact ⟨he.1.symm,he.2.symm⟩

 theorem divideStep_qlength (b : Bool) (B R Q : List Bool) :
     (divideStep (b,(B,(R,Q)))).2.2.length=Q.length+1 := by
   dsimp only [divideStep]
   split_ifs <;> simp

theorem divide_fold_qlength (L B R Q : List Bool) :
     (L.foldl (fun s b => divideStep (b,s)) (B,(R,Q))).2.2.length=Q.length+L.length := by
   induction L generalizing R Q with
   | nil => simp
   | cons b L ih =>
     rw [List.foldl_cons]
     have hbase := divideStep_base b B R Q
     have hlen := divideStep_qlength b B R Q
     generalize he : divideStep (b,(B,(R,Q)))=s at *
     rcases s with ⟨B',R',Q'⟩
     dsimp only at hbase hlen
     subst B'
     rw [ih,hlen]
     simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem divideStep_rlength (b : Bool) (B R Q : List Bool) :
     (divideStep (b,(B,(R,Q)))).2.1.length≤ R.length+1 := by
   dsimp only [divideStep]
   split_ifs
   · exact (trim_length _).trans (by simp)
   · exact (BinarySubtract.difference_length _ _).trans (by simp)

 theorem divide_fold_rlength (L B R Q : List Bool) :
     (L.foldl (fun s b => divideStep (b,s)) (B,(R,Q))).2.1.length≤ R.length+L.length := by
   induction L generalizing R Q with
   | nil => simp
   | cons b L ih =>
     rw [List.foldl_cons]
     have hbase := divideStep_base b B R Q
     have hlen := divideStep_rlength b B R Q
     generalize he : divideStep (b,(B,(R,Q)))=s at *
     rcases s with ⟨B',R',Q'⟩
     dsimp only at hbase hlen
     subst B'
     have hh := ih R' Q'
     simp only [List.length_cons]
     omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryEuclid

theorem mod_mod_half (b r : ℕ) (hr : 0< r) (hrb : r< b) : 2*(b%r)< b := by
   by_cases h : 2*r≤ b
   · have hm := Nat.mod_lt b hr
     omega
   · have hb : r≤ b := by omega
     have hsmall : b-r< r := by omega
     have he : b%r=b-r := by rw [Nat.mod_eq_sub_mod hb,Nat.mod_eq_of_lt hsmall]
     rw [he]
     omega

 theorem two_step (a b L : ℕ) (hb : b<2^(L+1)) : (step^[2] (a,b)).2<2^L := by
   by_cases hb0 : b=0
   · simp [step,hb0]
   · have hbpos : 0< b := by omega
     by_cases hr0 : a%b=0
     · simp [Function.iterate_succ_apply,step,hb0,hr0]
     · have hr : 0< a%b := by omega
       have hrb := Nat.mod_lt a hbpos
       have hh := mod_mod_half b (a%b) hr hrb
       simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,step,hb0,if_false,hr0]
       rw [pow_succ] at hb
       omega

 theorem terminates (a b L : ℕ) (hb : b<2^L) : (step^[2*L] (a,b)).2=0 := by
   induction L generalizing a b with
   | zero =>
     simp only [pow_zero] at hb
     have hb0 : b=0 := by omega
     simpa using hb0
   | succ L ih =>
     have hh := two_step a b L hb
     have ht := ih (step^[2] (a,b)).1 (step^[2] (a,b)).2 hh
     rw [Nat.mul_succ,Function.iterate_add_apply]
     exact ht

 theorem gcd_step (s : ℕ×ℕ) : (step s).1.gcd (step s).2=s.1.gcd s.2 := by
   rcases s with ⟨a,b⟩
   by_cases hb : b=0
   · simp [step,hb]
   · simp only [step,hb,if_false]
     rw [Nat.gcd_comm b (a%b),← Nat.gcd_rec b a,Nat.gcd_comm]

 theorem gcd_iter (s : ℕ×ℕ) (t : ℕ) : (step^[t] s).1.gcd (step^[t] s).2=s.1.gcd s.2 := by
   induction t with
   | zero => rfl
   | succ t ih => rw [Function.iterate_succ_apply']; exact (gcd_step _).trans ih

end EdgeSublinearMWIS.Main.BinaryEuclid
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack
namespace BinaryGcd

theorem divide_lengths (A B : List Bool) :
     (divide A B).1.length≤ A.length ∧ (divide A B).2.length≤ A.length := by
   have hr := divide_fold_rlength A.reverse B [] []
   have hq := divide_fold_qlength A.reverse B [] []
   simp only [List.length_nil,Nat.zero_add,List.length_reverse] at hr hq
   constructor
   · exact (trim_length _).trans hq.le
   · exact (trim_length _).trans hr

 theorem divide_canonical (A B : List Bool) : trim (divide A B).1=(divide A B).1 ∧
     trim (divide A B).2=(divide A B).2 := ⟨trim_idem _,trim_idem _⟩

 theorem canonical_step (s : List Bool×List Bool) (hA : trim s.1=s.1) (hB : trim s.2=s.2) :
     trim (step s).1=(step s).1 ∧ trim (step s).2=(step s).2 := by
   unfold step
   split_ifs
   · exact ⟨hA,hB⟩
   · exact ⟨hB,(divide_canonical _ _).2⟩

 theorem canonical_iter (s : List Bool×List Bool) (hA : trim s.1=s.1) (hB : trim s.2=s.2) (t : ℕ) :
     trim (step^[t] s).1=(step^[t] s).1 ∧ trim (step^[t] s).2=(step^[t] s).2 := by
   induction t with
   | zero => exact ⟨hA,hB⟩
   | succ t ih => rw [Function.iterate_succ_apply']; exact canonical_step _ ih.1 ih.2

theorem values_step (s : List Bool×List Bool) (hB : trim s.2=s.2) :
     (value (step s).1,value (step s).2)=BinaryEuclid.step (value s.1,value s.2) := by
   by_cases hb : s.2=[]
   · simp [step,hb,value,BinaryEuclid.step]
   · have hp := value_positive s.2 hB hb
     have he := (divide_value s.1 s.2 hp).2
     simp only [step,hb,if_false,BinaryEuclid.step,ne_of_gt hp,he]

 theorem values_iter (s : List Bool×List Bool) (hA : trim s.1=s.1) (hB : trim s.2=s.2) (t : ℕ) :
     (value (step^[t] s).1,value (step^[t] s).2)=BinaryEuclid.step^[t] (value s.1,value s.2) := by
   induction t with
   | zero => rfl
   | succ t ih =>
     rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
     rw [values_step _ (canonical_iter s hA hB t).2,ih]

 theorem run_second (A B : List Bool) : (run A B).2=[] := by
   have hc := (canonical_iter (trim A,trim B) (trim_idem A) (trim_idem B) (2*B.length)).2
   have hv := values_iter (trim A,trim B) (trim_idem A) (trim_idem B) (2*B.length)
   have ht := BinaryEuclid.terminates (value (trim A)) (value (trim B)) B.length (by rw [trim_value]; exact value_lt B)
   have hz : value (run A B).2=0 := by
     exact (congrArg Prod.snd hv).trans ht
   by_contra hn
   exact (ne_of_gt (value_positive _ hc hn)) hz

 theorem gcd_value (A B : List Bool) : value (gcd A B)=(value A).gcd (value B) := by
   have hv := values_iter (trim A,trim B) (trim_idem A) (trim_idem B) (2*B.length)
   have hg := BinaryEuclid.gcd_iter (value (trim A),value (trim B)) (2*B.length)
   have hv1 := congrArg Prod.fst hv
   have hv2 := congrArg Prod.snd hv
   change value (run A B).1=_ at hv1
   change value (run A B).2=_ at hv2
   rw [← hv1,← hv2,run_second,value,Nat.gcd_zero_right,trim_value,trim_value] at hg
   exact hg

 theorem length_step (s : List Bool×List Bool) : (step s).1.length+(step s).2.length≤ s.1.length+s.2.length := by
   unfold step
   split_ifs
   · rfl
   · have hh := (divide_lengths s.1 s.2).2
     dsimp only
     omega

 theorem length_iter (s : List Bool×List Bool) (t : ℕ) :
     (step^[t] s).1.length+(step^[t] s).2.length≤ s.1.length+s.2.length := by
   induction t with
   | zero => rfl
   | succ t ih => rw [Function.iterate_succ_apply']; exact (length_step _).trans ih

end BinaryGcd
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem canonical_value_injective (A B : List Bool) (hA : trim A=A) (hB : trim B=B) (h : value A=value B) : A=B := by
   rw [canonical_eq_natBits A hA,canonical_eq_natBits B hB,h]

 theorem value_natBits (n : ℕ) : value (natBits n)=n := by
   rw [natBits_eq_bits]
   induction n using Nat.binaryRecFromOne with
   | zero => simp [Nat.zero_bits,value]
   | one => simp [Nat.one_bits,value]
   | bit b n hn ih =>
     rw [Nat.bits_append_bit n b (fun h => False.elim (hn h))]
     cases b <;> simp [value,ih,Nat.bit] <;> omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

theorem linear_of {f : α → β} (R : Realizer f) (C : ℕ) (hC : 0< C)
    (ht : ∀x,R.time x≤ C*(volume x+1)) (hv : ∀x,volume (f x)≤ C*(volume x+1)) : Linear R :=
   ⟨C,hC,fun x => ⟨ht x,hv x⟩⟩

 theorem linear_comp {f : α → β} {g : β → γ} {R : Realizer f} {S : Realizer g}
    (hR : Linear R) (hS : Linear S) : Linear (R.comp S) := by
   obtain ⟨C,hC,hR⟩ := hR
   obtain ⟨D,hD,hS⟩ := hS
   refine ⟨C+(D+10)*(C+1),by positivity,?_⟩
   intro x
   have h1 := hR x
   have h2 := hS (f x)
   have hV : volume (f x)+1 ≤ (C+1)*(volume x+1) := by nlinarith
   have htime := (h2.1).trans (Nat.mul_le_mul_left D hV)
   have hout := (h2.2).trans (Nat.mul_le_mul_left D hV)
   have hcopy := Nat.mul_le_mul_left 10 hV
   constructor
   · rw [Realizer.time_comp]
     nlinarith
   · change volume (g (f x))≤ _
     nlinarith

 theorem linear_pair {f : α → β} {g : α → γ} {R : Realizer f} {S : Realizer g}
    (hR : Linear R) (hS : Linear S) : Linear (R.pair S) := by
   obtain ⟨C,hC,hR⟩ := hR
   obtain ⟨D,hD,hS⟩ := hS
   refine ⟨100*(C+D+1),by positivity,?_⟩
   intro x
   have h1 := hR x
   have h2 := hS x
   constructor
   · rw [Realizer.time_pair]
     nlinarith
   · simp only [volume_pair]
     nlinarith

 theorem linear_fst : Linear (Realizer.fst : Realizer (Prod.fst : α×β → α)) := by
   refine linear_of _ 3 (by omega) (fun x => by simp; omega) ?_
   rintro ⟨a,b⟩
   simp only [volume_pair]
   omega

 theorem linear_snd : Linear (Realizer.snd : Realizer (Prod.snd : α×β → β)) := by
   refine linear_of _ 3 (by omega) (fun x => by simp; omega) ?_
   rintro ⟨a,b⟩
   simp only [volume_pair]
   omega

 theorem linear_bool {f : α → Bool} (R : Realizer f) (C : ℕ) (ht : ∀x,R.time x≤ C*(volume x+1)) : Linear R := by
   refine linear_of R (C+3) (by omega) ?_ ?_
   · intro x; have hh := ht x; nlinarith
   · intro x; have hh := volume_bool (f x); nlinarith

 theorem linear_and : Linear Realizer.and := linear_bool _ 10000 (fun x =>
   (Realizer.time_and_le x).trans (by nlinarith))
 theorem linear_or : Linear Realizer.or := linear_bool _ 10000 (fun x =>
   (Realizer.time_or_le x).trans (by nlinarith))
 theorem linear_not : Linear Realizer.not := linear_bool _ 10000 (fun x =>
   (Realizer.time_not_le x).trans (by nlinarith))

theorem linear_finite [Fintype α] {f : α → β} (R : Realizer f) : Linear R := by
   let C := (∑ x : α, (R.time x+volume (f x)))+1
   refine ⟨C,by dsimp [C]; omega,?_⟩
   intro x
   have hx := Finset.single_le_sum (fun z (_ : z∈(Finset.univ : Finset α)) => Nat.zero_le (R.time z+volume (f z))) (Finset.mem_univ x)
   have hC : C≤ C*(volume x+1) := by nlinarith
   constructor <;> dsimp [C] at * <;> omega

 theorem linear_cons : Linear (Realizer.cons : Realizer (fun x : α×List α => x.1::x.2)) := by
   refine linear_of _ 3 (by omega) ?_ ?_
   · intro x
     change volume x+2≤3*(volume x+1)
     omega
   · rintro ⟨a,L⟩
     simp only [volume_cons,volume_pair]
     omega

 theorem linear_id : Linear (Realizer.id : Realizer (id : α → α)) :=
   linear_of _ 3 (by omega) (fun x => by change volume x+2≤ _; omega) (fun x => by change volume x≤3*(volume x+1); omega)

 theorem linear_choose {f g : α → β} {R : Realizer f} {S : Realizer g}
    (hR : Linear R) (hS : Linear S) : Linear (R.choose S) := by
   obtain ⟨C,hC,hR⟩ := hR
   obtain ⟨D,hD,hS⟩ := hS
   refine ⟨200*(C+D+1),by positivity,?_⟩
   rintro ⟨b,x⟩
   have hp : volume x+1≤ volume (b,x)+1 := by simp only [volume_pair]; omega
   have h1 := hR x
   have h2 := hS x
   have hc := Nat.mul_le_mul_left C hp
   have hd := Nat.mul_le_mul_left D hp
   constructor
   · simp only [Realizer.time_choose,Realizer.time_comp,Realizer.time_snd,Function.comp_apply]
     nlinarith
   · change volume (if b then f x else g x)≤ _
     split_ifs <;> nlinarith

 theorem linear_congr {f f' : α → β} (R : Realizer f) (hf : ∀x,f x=f' x) (hR : Linear R) : Linear (R.congr hf) := by
   obtain ⟨C,hC,hR⟩ := hR
   refine ⟨C,hC,?_⟩
   intro x
   have hh := hR x
   refine ⟨?_,?_⟩
   · simpa only [Realizer.time_congr] using hh.1
   · rw [← hf x]
     exact hh.2

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem headBit_linear : Linear headBit := by
   apply linear_bool headBit 3
   intro A
   change volume A+2≤3*(volume A+1)
   omega

 theorem tailBits_linear : Linear tailBits := by
   refine linear_of tailBits 3 (by omega) ?_ ?_
   · intro A
     change volume A+2≤3*(volume A+1)
     omega
   · intro A
     cases A with
     | nil => simp
     | cons a A => simp only [List.tail_cons,volume_cons]; omega

 theorem bitA_linear : Linear bitA := linear_comp linear_fst headBit_linear
 theorem bitB_linear : Linear bitB := linear_comp (linear_comp linear_snd linear_fst) headBit_linear
 theorem bitC_linear : Linear bitC := linear_comp (linear_comp linear_snd linear_snd) linear_fst
 theorem revOutput_linear : Linear revOutput := linear_comp (linear_comp linear_snd linear_snd) linear_snd
 theorem sumBit_linear : Linear sumBit :=
   linear_comp (linear_pair (linear_comp (linear_pair bitA_linear bitB_linear) (linear_finite xorBits)) bitC_linear) (linear_finite xorBits)
 theorem carryBit_linear : Linear carryBit :=
   linear_comp (linear_pair (linear_comp (linear_pair (linear_comp (linear_pair bitA_linear bitB_linear) linear_and)
     (linear_comp (linear_pair bitA_linear bitC_linear) linear_and)) linear_or)
     (linear_comp (linear_pair bitB_linear bitC_linear) linear_and)) linear_or
 theorem step_linear : Linear stepRealizer := by
   have hh := linear_pair (linear_comp (linear_fst : Linear (Realizer.fst : Realizer (Prod.fst : State → List Bool))) tailBits_linear)
     (linear_pair (linear_comp (linear_comp linear_snd linear_fst) tailBits_linear)
       (linear_pair carryBit_linear (linear_comp (linear_pair sumBit_linear revOutput_linear) linear_cons)))
   exact hh

 theorem step_volume (s : State) : volume (step s)≤ volume s+6 := by
   rcases s with ⟨A,B,c,R⟩
   have hA : volume A.tail≤ volume A := by cases A <;> simp [volume_cons] <;> omega
   have hB : volume B.tail≤ volume B := by cases B <;> simp [volume_cons] <;> omega
   have hsum := volume_bool (xor (xor (A.headD false) (B.headD false)) c)
   have hcarry := volume_bool ((A.headD false && B.headD false)||(A.headD false && c)||(B.headD false && c))
   have hc : 1≤ volume c := volume_pos c
   simp only [step,volume_pair,volume_cons]
   omega

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler

 theorem volume_bits (A : List Bool) : volume A≤4*A.length+1 :=
   (volume_list_le A 3 (fun b _ => volume_bool b)).trans (by omega)

 theorem length_step_time (a : Bool) (b : ℕ) :
     ((Realizer.snd : Realizer (Prod.snd : Bool×ℕ → ℕ)).comp Realizer.succ).time (a,b)≤1000*(b+1) := by
   rw [Realizer.time_comp,Realizer.time_snd]
   have ht := Realizer.time_succ_le b
   simp only [volume_pair,volume_nat]
   have hb := volume_bool a
   nlinarith

 theorem length_fold_time (A : List Bool) (b : ℕ) :
     Realizer.foldTime ((Realizer.snd : Realizer (Prod.snd : Bool×ℕ → ℕ)).comp Realizer.succ) b A ≤
       10000*(A.length+1)*(volume A+2*b+2*A.length+1) := by
   induction A generalizing b with
   | nil => simp [Realizer.foldTime,volume_nil]; omega
   | cons a A ih =>
     have hh := ih (b+1)
     have ht := length_step_time a b
     have ha := volume_bool a
     have hp := volume_pos A
     change _+Realizer.foldTime _ (b+1) A+20*(volume (a::A)+volume b+volume (b+1)+1) ≤ _
     simp only [volume_cons,volume_nat,List.length_cons] at hh ⊢
     nlinarith

 theorem wordLength_time (A : List Bool) : wordLength.time A≤1000000*(A.length+1)^2 := by
   have hf := length_fold_time A 0
   have hv := volume_bits A
   change (Uniform.length (I:=Unit) (α:=fun _ => Bool)).time () A≤ _
   rw [Uniform.length,Uniform.time_congr,Uniform.time_comp,Uniform.time_pair,Uniform.time_id,Uniform.time_zero,Uniform.time_fold]
   simp only [Uniform.time_uniform,Function.comp_apply,volume_pair,volume_nat,Nat.mul_zero,Nat.add_zero] at hf ⊢
   have hfold : Realizer.foldTime
       (((Uniform.snd (I:=Unit) (α:=fun _ => Bool) (β:=fun _ => ℕ)).comp (Realizer.succ.uniform Unit)).specialize ()) 0 A≤
       10000*(A.length+1)*(volume A+2*A.length+1) := hf
   have hf' : Realizer.foldTime
       (((Uniform.snd (I:=Unit) (α:=fun _ => Bool) (β:=fun _ => ℕ)).comp (Realizer.succ.uniform Unit)).specialize ()) 0 A≤100000*(A.length+1)^2 := by
     calc
       _ ≤ 10000*(A.length+1)*(volume A+2*A.length+1) := hfold
       _ ≤ 10000*(A.length+1)*(6*A.length+2) := Nat.mul_le_mul_left _ (by omega)
       _ ≤ _ := by nlinarith
   nlinarith

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem iter_volume (s : State) (t : ℕ) : volume ((step^[t]) s)≤ volume s+6*t := by
   induction t with
   | zero => simp
   | succ t ih => rw [Function.iterate_succ_apply']; have hh := step_volume ((step^[t]) s); omega

 theorem initial_volume (A B : List Bool) : volume (A,(B,(false,([] : List Bool))))≤4*(A.length+B.length)+7 := by
   have hA := volume_bits A
   have hB := volume_bits B
   simp only [volume_pair,volume_bool_false,volume_nil]
   omega

 theorem iterate_time : ∃ C : ℕ,0< C ∧ ∀ A B : List Bool,
     stepRealizer.iterate.time (A.length+B.length+1,(A,(B,(false,([] : List Bool)))))≤ C*(A.length+B.length+1)^2 := by
   obtain ⟨C,hC,hlinear⟩ := step_linear
   refine ⟨1000000*(C+1),by positivity,?_⟩
   intro A B
   let z := A.length+B.length+1
   let s : State := (A,(B,(false,[])))
   have hz : 1≤ z := by dsimp [z]; omega
   have hvol (j : ℕ) (hj : j≤ z) : volume ((step^[j]) s)≤14*z := by
     have hi := initial_volume A B
     have hv := iter_volume s j
     dsimp [s,z] at *
     omega
   have htime (j : ℕ) (hj : j< z) : stepRealizer.time ((step^[j]) s)≤ C*(14*z+1) :=
     ((hlinear _).1).trans (Nat.mul_le_mul_left C (by have hh := hvol j hj.le; omega))
   have hh := Realizer.time_iterate_le stepRealizer z s (C*(14*z+1)) (14*z) htime hvol
   calc
     _ ≤ 10000*(z+1)*(C*(14*z+1)+14*z+z+1) := hh
     _ ≤ 10000*(2*z)*((15*C+16)*z) := by
       apply Nat.mul_le_mul
       · exact Nat.mul_le_mul_left _ (by omega)
       · have hc := Nat.mul_le_mul_left C (show 14*z+1≤15*z by omega)
         nlinarith
     _ = (20000*(15*C+16))*z^2 := by ring
     _ ≤ (1000000*(C+1))*z^2 := Nat.mul_le_mul_right _ (by omega)

 theorem lengthBound_time (A B : List Bool) :
     lengthBound.time (A,B)≤1000000000*(A.length+B.length+1)^2 := by
   have hA := wordLength_time A
   have hB := wordLength_time B
   have hvA := volume_bits A
   have hvB := volume_bits B
   have ha := Realizer.time_add_le A.length B.length
   have hs := Realizer.time_succ_le (A.length+B.length)
   simp only [lengthBound,Realizer.time_comp,Realizer.time_pair,Realizer.time_fst,Realizer.time_snd,Function.comp_apply,volume_pair,volume_nat]
   have hLA : (A.length+1)^2≤(A.length+B.length+1)^2 := Nat.pow_le_pow_left (by omega) 2
   have hLB : (B.length+1)^2≤(A.length+B.length+1)^2 := Nat.pow_le_pow_left (by omega) 2
   have hA' := hA.trans (Nat.mul_le_mul_left 1000000 hLA)
   have hB' := hB.trans (Nat.mul_le_mul_left 1000000 hLB)
   nlinarith

 theorem initial_linear : Linear initialState := by
   have hfalse : Linear (Realizer.false : Realizer (fun _ : List Bool×List Bool => false)) := by
     refine linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   have hnil : Linear (Realizer.nil : Realizer (fun _ : List Bool×List Bool => ([] : List Bool))) := by
     refine linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   exact linear_pair linear_fst (linear_pair linear_snd (linear_pair hfalse hnil))

 theorem reverse_time (A : List Bool) : (Realizer.reverse : Realizer (fun A : List Bool => A.reverse)).time A≤200*(A.length+1)*(volume A+1) :=
   Uniform.time_reverse (I:=Unit) (α:=fun _ => Bool) () A

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem word_time : ∃ C : ℕ,0< C ∧ ∀ A B : List Bool,
     wordRealizer.time (A,B)≤ C*(A.length+B.length+1)^2 := by
   obtain ⟨C,hC,hiter⟩ := iterate_time
   obtain ⟨I,hI,hinit⟩ := initial_linear
   obtain ⟨O,hO,hout⟩ := revOutput_linear
   refine ⟨1000000000+C+5*I+15*O+20000,by positivity,?_⟩
   intro A B
   let z := A.length+B.length+1
   let s : State := (A,(B,(false,[])))
   let t : State := (step^[z]) s
   have hz : 1≤ z := by dsimp [z]; omega
   have hzsq : z≤ z^2 := by nlinarith
   have hvA := volume_bits A
   have hvB := volume_bits B
   have hvx : volume (A,B)≤4*z := by simp only [volume_pair]; dsimp [z]; omega
   have hvs : volume s≤7*z := by have hh := initial_volume A B; dsimp [s,z] at *; omega
   have hvt : volume t≤14*z := by have hh := iter_volume s z; dsimp [t]; omega
   have hvr : volume t.2.2.2≤ volume t := by
     rcases t with ⟨T,U,c,R⟩
     simp only [volume_pair]
     omega
   have hlen : t.2.2.2.length=z := by
     have hh := (iter_lists s z).2.2
     simpa [s] using hh
   have hinit0 := (hinit (A,B)).1
   have hinit1 : initialState.time (A,B)≤5*I*z^2 := by
     calc
       _ ≤ I*(volume (A,B)+1) := hinit0
       _ ≤ I*(5*z) := Nat.mul_le_mul_left _ (by omega)
       _ ≤ 5*I*z^2 := by nlinarith [Nat.mul_le_mul_left (5*I) hzsq]
   have hout0 := (hout t).1
   have hout1 : revOutput.time t≤15*O*z^2 := by
     calc
       _ ≤ O*(volume t+1) := hout0
       _ ≤ O*(15*z) := Nat.mul_le_mul_left _ (by omega)
       _ ≤ 15*O*z^2 := by nlinarith [Nat.mul_le_mul_left (15*O) hzsq]
   have hr := reverse_time t.2.2.2
   have hr1 : (Realizer.reverse : Realizer (fun A : List Bool => A.reverse)).time t.2.2.2≤6000*z^2 := by
     calc
       _ ≤ 200*(z+1)*(volume t.2.2.2+1) := by simpa only [hlen] using hr
       _ ≤ 200*(2*z)*(15*z) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
       _ = 6000*z^2 := by ring
   have hiter1 : stepRealizer.iterate.time (z,s)≤ C*z^2 := hiter A B
   have hlen1 : lengthBound.time (A,B)≤1000000000*z^2 := lengthBound_time A B
   have hvolZ : volume z=2*z+1 := volume_nat z
   have hcopy0 : 20*(volume (A,B)+volume z+volume s+1)+10*(volume (z,s)+1)+10*(volume t+1)+10*(volume t.2.2.2+1)≤10000*z^2 := by
     simp only [volume_pair,hvolZ]
     omega
   have hrealtime : wordRealizer.time (A,B)=lengthBound.time (A,B)+initialState.time (A,B)+
       20*(volume (A,B)+volume z+volume s+1)+stepRealizer.iterate.time (z,s)+10*(volume (z,s)+1)+
       revOutput.time t+10*(volume t+1)+
       (Realizer.reverse : Realizer (fun A : List Bool => A.reverse)).time t.2.2.2+10*(volume t.2.2.2+1) := by
     dsimp only [wordRealizer,word]
     simp only [Realizer.time_comp,Realizer.time_pair,Function.comp_apply,volume_reverse]
     rfl
   rw [hrealtime]
   change _≤(1000000000+C+5*I+15*O+20000)*z^2
   nlinarith only [hinit1,hout1,hr1,hiter1,hlen1,hcopy0]

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem nonempty_linear : Linear nonemptyBits := by
   apply linear_bool nonemptyBits 10000
   intro L
   exact Realizer.time_test_le (fun L : List Bool => !L.isEmpty) (by intro L; cases L <;> rfl) L

 theorem trimStep_linear : Linear trimStepRealizer := by
   have hkeep : Linear keepBit := linear_comp (linear_pair linear_fst (linear_comp linear_snd nonempty_linear)) linear_or
   have hcons : Linear (Realizer.cons : Realizer (fun x : Bool×List Bool => x.1::x.2)) := linear_cons
   have hnil : Linear (Realizer.nil : Realizer (fun _ : Bool×List Bool => ([] : List Bool))) :=
     linear_of _ 3 (by omega) (fun x => by change 2≤ _; omega) (fun x => by simp; omega)
   unfold trimStepRealizer
   apply linear_congr
   exact linear_comp (linear_pair hkeep linear_id) (linear_choose hcons hnil)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem trimStep_volume (b : Bool) (T : List Bool) : volume (trimStep (b,T))≤ volume T+4 := by
   cases T with
   | nil => cases b <;> decide
   | cons a T => simp only [trimStep,List.cons_ne_nil,if_false,volume_cons]; have hb := volume_bool b; omega

 theorem trim_fold_time : ∃ C : ℕ,0< C ∧ ∀ (L T : List Bool),
     Realizer.foldTime trimStepRealizer T L≤ C*(L.length+1)*(volume L+volume T+4*L.length+1) := by
   obtain ⟨C,hC,hlin⟩ := trimStep_linear
   let K := 100*(C+1)
   refine ⟨K,by dsimp [K]; positivity,?_⟩
   intro L
   induction L with
   | nil =>
     intro T
     simp only [Realizer.foldTime,List.length_nil,volume_nil,Nat.zero_mul,Nat.zero_add,Nat.mul_one]
     dsimp [K]
     nlinarith
   | cons b L ih =>
     intro T
     let V := volume (b::L)+volume T+4*(b::L).length+1
     have hVpos : 1≤ V := by dsimp [V]; omega
     have hL := volume_pos L
     have hT := volume_pos T
     have hb := volume_bool b
     have hstep := trimStep_volume b T
     have hrec := ih (trimStep (b,T))
     have hsub : volume L+volume (trimStep (b,T))+4*L.length+1≤ V := by
       dsimp [V]
       simp only [volume_cons,List.length_cons]
       omega
     have hrec' : Realizer.foldTime trimStepRealizer (trimStep (b,T)) L≤ K*(L.length+1)*V :=
       hrec.trans (Nat.mul_le_mul_left _ hsub)
     have harg : volume (b,T)+1≤ V := by dsimp [V]; simp only [volume_cons,volume_pair,List.length_cons]; omega
     have htime : trimStepRealizer.time (b,T)≤ C*V :=
       ((hlin (b,T)).1).trans (Nat.mul_le_mul_left _ harg)
     have hcopy : 20*(volume (b::L)+volume T+volume (trimStep (b,T))+1)≤80*V := by
       have hh1 : volume (b::L)≤ V := by dsimp [V]; omega
       have hh2 : volume T≤ V := by dsimp [V]; omega
       have hh3 : volume (trimStep (b,T))≤ V := by dsimp [V]; omega
       omega
     have hcoeff : (C+80)*V≤ K*V := Nat.mul_le_mul_right _ (by dsimp [K]; omega)
     change trimStepRealizer.time (b,T)+Realizer.foldTime trimStepRealizer (trimStep (b,T)) L+
       20*(volume (b::L)+volume T+volume (trimStep (b,T))+1)≤ K*((b::L).length+1)*V
     simp only [List.length_cons]
     nlinarith only [htime,hrec',hcopy,hcoeff]

 theorem trim_time : ∃ C : ℕ,0< C ∧ ∀ L : List Bool,trimRealizer.time L≤ C*(L.length+1)^2 := by
   obtain ⟨C,hC,hfold⟩ := trim_fold_time
   refine ⟨10000*(C+1),by positivity,?_⟩
   intro L
   have hv := BinaryAdder.volume_bits L
   have hr := BinaryAdder.reverse_time L
   have hf := hfold L.reverse []
   simp only [List.length_reverse,volume_reverse,volume_nil] at hf
   have hf' : Realizer.foldTime trimStepRealizer [] L.reverse≤8*C*(L.length+1)^2 := by
     calc
       _ ≤ C*(L.length+1)*(volume L+1+4*L.length+1) := hf
       _ ≤ C*(L.length+1)*(8*(L.length+1)) := Nat.mul_le_mul_left _ (by omega)
       _ = _ := by ring
   have hr' : (Realizer.reverse : Realizer (fun L : List Bool => L.reverse)).time L≤1000*(L.length+1)^2 := by
     calc
       _ ≤ 200*(L.length+1)*(volume L+1) := hr
       _ ≤ 200*(L.length+1)*(5*(L.length+1)) := Nat.mul_le_mul_left _ (by omega)
       _ = _ := by ring
   have hnil : (Realizer.nil : Realizer (fun _ : List Bool => ([] : List Bool))).time L=2 := rfl
   have he : trimRealizer.time L=(Realizer.reverse : Realizer (fun L : List Bool => L.reverse)).time L+2+
       20*(volume L+volume L+1+1)+(2*volume (L.reverse,([] : List Bool))+6+Realizer.foldTime trimStepRealizer [] L.reverse)+
       10*(volume (L.reverse,([] : List Bool))+1) := by
     simp only [trimRealizer,Realizer.time_congr,Realizer.time_comp,Realizer.time_pair,hnil,volume_nil,Realizer.time_fold,Function.comp_apply,volume_reverse]
   rw [he]
   simp only [volume_pair,volume_reverse,volume_nil]
   nlinarith only [hr',hf',hv]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

theorem linear_polynomial {f : α → β} {R : Realizer f} (hR : Linear R) : PolyBound R := by
   obtain ⟨C,hC,hR⟩ := hR
   exact ⟨C,1,hC,by simpa only [pow_one] using hR⟩

 theorem polynomial_comp {f : α → β} {g : β → γ} {R : Realizer f} {S : Realizer g}
    (hR : PolyBound R) (hS : PolyBound S) : PolyBound (R.comp S) := by
   obtain ⟨C,q,hC,hR⟩ := hR
   obtain ⟨D,r,hD,hS⟩ := hS
   refine ⟨C+D*(C+1)^r+10*(C+1),q+q*r,by positivity,?_⟩
   intro x
   let z := volume x+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hq : 1≤ z^q := one_le_pow₀ hz
   have h1 := hR x
   change R.time x≤ C*z^q ∧ volume (f x)≤ C*z^q at h1
   have h2 := hS (f x)
   have hV : volume (f x)+1≤(C+1)*z^q := by change volume (f x)+1≤ _; nlinarith
   have hVp := Nat.pow_le_pow_left hV r
   have hPow : ((C+1)*z^q)^r=(C+1)^r*z^(q*r) := by rw [mul_pow,pow_mul]
   rw [hPow] at hVp
   have hqr : z^q≤ z^(q+q*r) := Nat.pow_le_pow_right hz (by omega)
   have hrr : z^(q*r)≤ z^(q+q*r) := Nat.pow_le_pow_right hz (by omega)
   have htime1 := h1.1.trans (Nat.mul_le_mul_left C hqr)
   have htime2 := h2.1.trans (Nat.mul_le_mul_left D hVp)
   have htime2 := htime2.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+1)^r) hrr)
   have hcopy := (Nat.mul_le_mul_left 10 hV).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (10*(C+1)) hqr)
   have hout := h2.2.trans (Nat.mul_le_mul_left D hVp)
   have hout := hout.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+1)^r) hrr)
   constructor
   · rw [Realizer.time_comp]
     change _≤(C+D*(C+1)^r+10*(C+1))*z^(q+q*r)
     nlinarith only [htime1,htime2,hcopy]
   · change volume (g (f x))≤(C+D*(C+1)^r+10*(C+1))*z^(q+q*r)
     exact hout.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (z^(q+q*r)) (show D*(C+1)^r≤ C+D*(C+1)^r+10*(C+1) by omega))

 theorem polynomial_pair {f : α → β} {g : α → γ} {R : Realizer f} {S : Realizer g}
    (hR : PolyBound R) (hS : PolyBound S) : PolyBound (R.pair S) := by
   obtain ⟨C,q,hC,hR⟩ := hR
   obtain ⟨D,r,hD,hS⟩ := hS
   refine ⟨100*(C+D+1),q+r+1,by positivity,?_⟩
   intro x
   let z := volume x+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hp : z≤ z^(q+r+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+r+1)
   have hq : z^q≤ z^(q+r+1) := Nat.pow_le_pow_right hz (by omega)
   have hr : z^r≤ z^(q+r+1) := Nat.pow_le_pow_right hz (by omega)
   have h1 := hR x
   have h2 := hS x
   have ht1 := h1.1.trans (Nat.mul_le_mul_left C hq)
   have ht2 := h2.1.trans (Nat.mul_le_mul_left D hr)
   have hv1 := h1.2.trans (Nat.mul_le_mul_left C hq)
   have hv2 := h2.2.trans (Nat.mul_le_mul_left D hr)
   constructor
   · rw [Realizer.time_pair]
     change _≤100*(C+D+1)*z^(q+r+1)
     change z≤ z^(q+r+1) at hp
     have hsmall : R.time x+S.time x+20*(volume x+volume (f x)+volume (g x)+1)≤(21*C+21*D+20)*z^(q+r+1) := by
       have hp' : volume x+1≤ z^(q+r+1) := hp
       nlinarith only [ht1,ht2,hv1,hv2,hp']
     exact hsmall.trans (Nat.mul_le_mul_right _ (by omega))
   · simp only [volume_pair]
     change _≤100*(C+D+1)*z^(q+r+1)
     have hp1 : 1≤ z^(q+r+1) := one_le_pow₀ hz
     have hsmall : volume (f x)+volume (g x)+1≤(C+D+1)*z^(q+r+1) := by nlinarith only [hv1,hv2,hp1]
     exact hsmall.trans (Nat.mul_le_mul_right _ (by omega))

 theorem polynomial_congr {f f' : α → β} (R : Realizer f) (hf : ∀x,f x=f' x)
    (hR : PolyBound R) : PolyBound (R.congr hf) := by
   obtain ⟨C,q,hC,hR⟩ := hR
   refine ⟨C,q,hC,?_⟩
   intro x
   have hh := hR x
   refine ⟨?_,?_⟩
   · simpa only [Realizer.time_congr] using hh.1
   · rw [← hf x]
     exact hh.2

 theorem polynomial_choose {f g : α → β} {R : Realizer f} {S : Realizer g}
    (hR : PolyBound R) (hS : PolyBound S) : PolyBound (R.choose S) := by
   obtain ⟨C,q,hC,hR⟩ := hR
   obtain ⟨D,r,hD,hS⟩ := hS
   refine ⟨200*(C+D+1),q+r+1,by positivity,?_⟩
   rintro ⟨b,x⟩
   let z := volume (b,x)+1
   let p := z^(q+r+1)
   have hz : 1≤ z := by dsimp [z]; omega
   have hx : volume x+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hq : (volume x+1)^q≤ p := (Nat.pow_le_pow_left hx q).trans (Nat.pow_le_pow_right hz (by omega))
   have hr : (volume x+1)^r≤ p := (Nat.pow_le_pow_left hx r).trans (Nat.pow_le_pow_right hz (by omega))
   have hp : z≤ p := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+r+1)
   have h1 := hR x
   have h2 := hS x
   have ht1 := h1.1.trans (Nat.mul_le_mul_left C hq)
   have ht2 := h2.1.trans (Nat.mul_le_mul_left D hr)
   have hv1 := h1.2.trans (Nat.mul_le_mul_left C hq)
   have hv2 := h2.2.trans (Nat.mul_le_mul_left D hr)
   constructor
   · simp only [Realizer.time_choose,Realizer.time_comp,Realizer.time_snd]
     change _≤200*(C+D+1)*p
     have hsmall : volume (b,x)+2+R.time x+10*(volume x+1)+(volume (b,x)+2+S.time x+10*(volume x+1))+
         30*(volume (b,x)+volume (f x)+volume (g x)+1)≤(31*C+31*D+100)*p := by
       dsimp [z] at hx hp
       nlinarith only [ht1,ht2,hv1,hv2,hx,hp]
     exact hsmall.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume (if b then f x else g x)≤200*(C+D+1)*p
     split_ifs
     · exact hv1.trans (Nat.mul_le_mul_right _ (by omega))
     · exact hv2.trans (Nat.mul_le_mul_right _ (by omega))

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem bits_length_volume (L : List Bool) : L.length≤ volume L := by
   induction L with
   | nil => simp
   | cons b L ih => simp only [List.length_cons,volume_cons]; omega

 theorem word_polynomial : PolyBound BinaryAdder.wordRealizer := by
   obtain ⟨C,hC,hT⟩ := BinaryAdder.word_time
   refine ⟨C+5,2,by omega,?_⟩
   rintro ⟨A,B⟩
   have ha := bits_length_volume A
   have hb := bits_length_volume B
   have hV : A.length+B.length+1≤ volume (A,B)+1 := by simp only [volume_pair]; omega
   have hp := Nat.pow_le_pow_left hV 2
   have ht := (hT A B).trans (Nat.mul_le_mul_left C hp)
   have hv := BinaryAdder.volume_bits (BinaryAdder.word A B)
   rw [BinaryAdder.word_length] at hv
   have hz : 1≤ volume (A,B)+1 := by omega
   have hsq : volume (A,B)+1≤(volume (A,B)+1)^2 := by nlinarith
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume (BinaryAdder.word A B)≤ _
     have hv' : volume (BinaryAdder.word A B)≤5*(volume (A,B)+1)^2 := by nlinarith
     exact hv'.trans (Nat.mul_le_mul_right _ (by omega))

 theorem trim_polynomial : PolyBound trimRealizer := by
   obtain ⟨C,hC,hT⟩ := trim_time
   refine ⟨C+5,2,by omega,?_⟩
   intro L
   have hlen := bits_length_volume L
   have hp := Nat.pow_le_pow_left (show L.length+1≤ volume L+1 by omega) 2
   have ht := (hT L).trans (Nat.mul_le_mul_left C hp)
   have hv := BinaryAdder.volume_bits (trim L)
   have htrim := trim_length L
   have hz : 1≤ volume L+1 := by omega
   have hsq : volume L+1≤(volume L+1)^2 := by nlinarith
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · have hv' : volume (trim L)≤5*(volume L+1)^2 := by nlinarith
     exact hv'.trans (Nat.mul_le_mul_right _ (by omega))

 theorem addThenTrim_polynomial : PolyBound addThenTrim :=
   polynomial_comp (polynomial_comp (polynomial_pair (linear_polynomial linear_snd) (linear_polynomial linear_fst)) word_polynomial) trim_polynomial
 theorem selectedSum_polynomial : PolyBound selectedSum :=
   polynomial_choose addThenTrim_polynomial (linear_polynomial linear_snd)
 theorem shiftedWord_polynomial : PolyBound shiftedWord := by
   have hf : Linear (Realizer.false : Realizer (fun _ : Bool×(List Bool×List Bool) => false)) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   exact linear_polynomial (linear_comp (linear_pair hf (linear_comp linear_snd linear_fst)) linear_cons)
 theorem multiplyStep_polynomial : PolyBound multiplyStepRealizer := by
   unfold multiplyStepRealizer
   apply polynomial_congr
   exact polynomial_pair shiftedWord_polynomial selectedSum_polynomial

 theorem reverse_polynomial : PolyBound (Realizer.reverse : Realizer (fun L : List Bool => L.reverse)) := by
   refine ⟨201,2,by omega,?_⟩
   intro L
   have hlen := bits_length_volume L
   have hT := BinaryAdder.reverse_time L
   have hmul := Nat.mul_le_mul_right (200*(volume L+1)) (show L.length+1≤ volume L+1 by omega)
   have hv : volume L≤(volume L+1)^2 := by nlinarith
   constructor
   · have hh : 200*(L.length+1)*(volume L+1)≤200*(volume L+1)^2 := by nlinarith only [hmul]
     exact (hT.trans hh).trans (Nat.mul_le_mul_right _ (by omega))
   · rw [volume_reverse]
     exact hv.trans (Nat.le_mul_of_pos_left _ (by omega))

 theorem lengthBound_polynomial : PolyBound BinaryAdder.lengthBound := by
   refine ⟨1000000001,2,by omega,?_⟩
   rintro ⟨A,B⟩
   have hA := bits_length_volume A
   have hB := bits_length_volume B
   have hbase : A.length+B.length+1≤ volume (A,B)+1 := by simp only [volume_pair]; omega
   have hp := Nat.pow_le_pow_left hbase 2
   have ht := (BinaryAdder.lengthBound_time A B).trans (Nat.mul_le_mul_left 1000000000 hp)
   have hz : volume (A,B)+1≤(volume (A,B)+1)^2 := by nlinarith
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume (A.length+B.length+1)≤ _
     rw [volume_nat]
     nlinarith

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

 theorem iterate_coefficient (F D : ℕ) : 10000*F+10000*(D+3)≤100000*(F+D+10) := by omega
 theorem iterate_output_coefficient (F D : ℕ) : D+1≤100000*(F+D+10) := by omega

 theorem polynomial_iterate {f : α → α} {R : Realizer f} (hR : PolyBound R) (D : ℕ)
    (hg : ∀x,volume (f x)≤ volume x+D) : PolyBound R.iterate := by
   obtain ⟨C,q,hC,hR⟩ := hR
   let F := C*(D+2)^q
   refine ⟨100000*(F+D+10),q+2,by dsimp [F]; positivity,?_⟩
   rintro ⟨n,a⟩
   let z := volume (n,a)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hn : n+1≤ z := by dsimp [z]; simp only [volume_pair,volume_nat]; omega
   have ha : volume a≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hiter (j : ℕ) : volume (f^[j] a)≤ volume a+D*j := by
     induction j with
     | zero => simp
     | succ j ih => rw [Function.iterate_succ_apply']; have hh := hg (f^[j] a); nlinarith
   have hV (j : ℕ) (hj : j≤ n) : volume (f^[j] a)≤(D+1)*z := by
     have hh := hiter j
     have hd := Nat.mul_le_mul_left D (show j≤ z by omega)
     nlinarith
   have hT (j : ℕ) (hj : j< n) : R.time (f^[j] a)≤ F*z^q := by
     have hh := (hR (f^[j] a)).1
     have hv := hV j hj.le
     have hbase : volume (f^[j] a)+1≤(D+2)*z := by nlinarith
     have ht := hh.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q))
     simpa only [F,mul_pow,Nat.mul_assoc] using ht
   have ht := Realizer.time_iterate_le R n a (F*z^q) ((D+1)*z) hT hV
   have hq : z^(q+1)≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hq2 : z^2≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hze : z≤ z^(q+2) := by exact (show z≤ z^2 by nlinarith).trans hq2
   constructor
   · change _≤100000*(F+D+10)*z^(q+2)
     have hmul : (n+1)*(F*z^q+(D+1)*z+n+1)≤ z*(F*z^q+(D+3)*z) :=
       Nat.mul_le_mul hn (by nlinarith)
     have hmul' := Nat.mul_le_mul_left 10000 hmul
     have hp1 := Nat.mul_le_mul_left (10000*F) hq
     have hp2 := Nat.mul_le_mul_left (10000*(D+3)) hq2
     have hsmall : R.iterate.time (n,a)≤(10000*F+10000*(D+3))*z^(q+2) := by
       rw [pow_succ] at hp1
       nlinarith only [ht,hmul',hp1,hp2]
     have hcoef := iterate_coefficient F D
     exact hsmall.trans (Nat.mul_le_mul_right (z^(q+2)) hcoef)
   · change volume (f^[n] a)≤100000*(F+D+10)*z^(q+2)
     have hcoef := iterate_output_coefficient F D
     exact (hV n le_rfl).trans ((Nat.mul_le_mul_left (D+1) hze).trans (Nat.mul_le_mul_right (z^(q+2)) hcoef))

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.BinarySubtract
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem step_linear : Linear stepRealizer := by
   have hnot : Linear notA := linear_comp BinaryAdder.bitA_linear linear_not
   have hborrow : Linear borrowBit := linear_comp
     (linear_pair (linear_comp (linear_pair hnot (linear_comp (linear_pair BinaryAdder.bitB_linear BinaryAdder.bitC_linear) linear_or)) linear_and)
       (linear_comp (linear_pair BinaryAdder.bitB_linear BinaryAdder.bitC_linear) linear_and)) linear_or
   unfold stepRealizer
   apply linear_congr
   exact linear_pair (linear_comp linear_fst BinaryAdder.tailBits_linear)
     (linear_pair (linear_comp (linear_comp linear_snd linear_fst) BinaryAdder.tailBits_linear)
       (linear_pair hborrow (linear_comp (linear_pair BinaryAdder.sumBit_linear BinaryAdder.revOutput_linear) linear_cons)))

 theorem step_volume (s : State) : volume (step s)≤ volume s+6 := by
   rcases s with ⟨A,B,c,R⟩
   have hA : volume A.tail≤ volume A := by cases A <;> simp [volume_cons] <;> omega
   have hB : volume B.tail≤ volume B := by cases B <;> simp [volume_cons] <;> omega
   have hsum := volume_bool (xor (xor (A.headD false) (B.headD false)) c)
   have hcarry := volume_bool ((!A.headD false && (B.headD false || c))||(B.headD false && c))
   have hc : 1≤ volume c := volume_pos c
   simp only [step,volume_pair,volume_cons]
   omega

end EdgeSublinearMWIS.Main.BinarySubtract
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.BinarySubtract
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem raw_polynomial : PolyBound rawRealizer := by
   have hpre := polynomial_pair RawStack.lengthBound_polynomial (linear_polynomial BinaryAdder.initial_linear)
   have hiter := polynomial_iterate (linear_polynomial step_linear) 6 step_volume
   have hpost := polynomial_pair (linear_polynomial BinaryAdder.bitC_linear)
     (polynomial_comp (linear_polynomial BinaryAdder.revOutput_linear) RawStack.reverse_polynomial)
   unfold rawRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_comp hpre hiter) hpost

 theorem less_polynomial : PolyBound lessRealizer :=
   polynomial_comp raw_polynomial (linear_polynomial linear_fst)

 theorem difference_polynomial : PolyBound differenceRealizer := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : List Bool => ([] : List Bool))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold differenceRealizer
   apply polynomial_congr
   exact polynomial_comp raw_polynomial (polynomial_choose (linear_polynomial hn) RawStack.trim_polynomial)

end EdgeSublinearMWIS.Main.BinarySubtract
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem divideStep_polynomial : PolyBound divideStepRealizer := by
   have hden : PolyBound divisionDen := linear_polynomial (linear_comp linear_snd linear_fst)
   have hr : PolyBound divisionOldR := linear_polynomial (linear_comp (linear_comp linear_snd linear_snd) linear_fst)
   have hq : PolyBound divisionOldQ := linear_polynomial (linear_comp (linear_comp linear_snd linear_snd) linear_snd)
   have hnew : PolyBound divisionNewR := polynomial_comp (polynomial_pair (linear_polynomial linear_fst) hr) (linear_polynomial linear_cons)
   have hp : PolyBound divisionPair := polynomial_pair hnew hden
   have ht : PolyBound divisionTest := polynomial_comp hp BinarySubtract.less_polynomial
   have hrem : PolyBound divisionRemainder := polynomial_comp (polynomial_pair ht hp)
     (polynomial_choose (polynomial_comp (linear_polynomial linear_fst) trim_polynomial) BinarySubtract.difference_polynomial)
   have hQ : PolyBound divisionQ := polynomial_comp (polynomial_pair (polynomial_comp ht (linear_polynomial linear_not)) hq) (linear_polynomial linear_cons)
   unfold divideStepRealizer
   apply polynomial_congr
   exact polynomial_pair hden (polynomial_pair hrem hQ)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

 theorem fold_prefix_bound {f : α×β → β} (R : Realizer f) (xs : List α) (b : β) (T V : ℕ)
    (hvol : ∀j,j≤ xs.length → volume ((xs.take j).foldl (fun b a => f (a,b)) b)≤ V)
    (htime : ∀j (hj : j< xs.length),R.time (xs[j],(xs.take j).foldl (fun b a => f (a,b)) b)≤ T) :
    Realizer.foldTime R b xs≤ xs.length*(T+20*(volume xs+2*V+1))+1 := by
   induction xs generalizing b with
   | nil => simp [Realizer.foldTime]
   | cons a xs ih =>
     have hb : volume b≤ V := by simpa using hvol 0 (by simp)
     have hb' : volume (f (a,b))≤ V := by simpa using hvol 1 (by simp)
     have ht : R.time (a,b)≤ T := by
       have ht0 := htime 0 (by simp)
       change R.time (a,b)≤ T at ht0
       exact ht0
     have hvol' : ∀j,j≤ xs.length → volume ((xs.take j).foldl (fun b a => f (a,b)) (f (a,b)))≤ V := by
       intro j hj
       have hh := hvol (j+1) (by simp only [List.length_cons]; omega)
       simpa only [List.take_succ_cons,List.foldl_cons] using hh
     have htime' : ∀j (hj : j< xs.length),R.time (xs[j],(xs.take j).foldl (fun b a => f (a,b)) (f (a,b)))≤ T := by
       intro j hj
       have hh := htime (j+1) (by simp only [List.length_cons]; omega)
       simpa only [List.take_succ_cons,List.foldl_cons,List.getElem_cons_succ] using hh
     have hh := ih (f (a,b)) hvol' htime'
     simp only [Realizer.foldTime,List.length_cons] at hh ⊢
     have hvolxs : volume xs≤ volume (a::xs) := by simp only [volume_cons]; omega
     have hbound : xs.length*(T+20*(volume xs+2*V+1))≤ xs.length*(T+20*(volume (a::xs)+2*V+1)) :=
       Nat.mul_le_mul_left _ (by omega)
     nlinarith only [hh,ht,hb,hb',hbound]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {β : Type} [Coding β]

 theorem bit_fold_envelope {f : Bool×β → β} (R : Realizer f) (C q : ℕ)
    (htime : ∀x,R.time x≤ C*(volume x+1)^q)
    (xs : List Bool) (acc : β) (z : ℕ) (hz : 1≤ z) (hlen : xs.length≤ z)
    (hxs : volume xs≤5*z)
    (hvol : ∀j,j≤ xs.length → volume ((xs.take j).foldl (fun b a => f (a,b)) acc)≤12*z) :
    R.fold.time (xs,acc)≤(C*17^q+2000)*z^(q+2) := by
   have hT (j : ℕ) (hj : j< xs.length) : R.time (xs[j],(xs.take j).foldl (fun b a => f (a,b)) acc)≤ C*17^q*z^q := by
     have hh := htime (xs[j],(xs.take j).foldl (fun b a => f (a,b)) acc)
     have hb := volume_bool xs[j]
     have hs := hvol j hj.le
     have hv : volume (xs[j],(xs.take j).foldl (fun b a => f (a,b)) acc)+1≤17*z := by simp only [volume_pair]; omega
     have ht := hh.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hv q))
     simpa only [mul_pow,Nat.mul_assoc] using ht
   have hf := fold_prefix_bound R xs acc (C*17^q*z^q) (12*z) hvol hT
   have hq1 : z^(q+1)≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hq2 : z^2≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hzgrow : z≤ z^2 := by nlinarith
   have hmul : xs.length*(C*17^q*z^q+20*(volume xs+2*(12*z)+1))≤ z*(C*17^q*z^q+600*z) := Nat.mul_le_mul hlen (by omega)
   have hqprod : z*(C*17^q*z^q)=C*17^q*z^(q+1) := by rw [pow_succ]; ring
   have hf' : Realizer.foldTime R acc xs≤(C*17^q+1000)*z^(q+2) := by
     have ht := Nat.mul_le_mul_left (C*17^q) hq1
     have hc := Nat.mul_le_mul_left 1000 hq2
     simp only [Nat.mul_add,hqprod] at hmul
     nlinarith only [hf,hmul,ht,hc,hzgrow,hz]
   have hacc : volume acc≤12*z := by simpa only [List.take_zero,List.foldl_nil] using hvol 0 (by omega)
   have hpow : z≤ z^(q+2) := hzgrow.trans hq2
   rw [Realizer.time_fold]
   simp only [volume_pair]
   nlinarith only [hf',hxs,hacc,hpow,hz]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem division_prefix_volume (A B : List Bool) (j : ℕ) (hj : j≤ A.length) :
     volume ((A.reverse.take j).foldl (fun s b => divideStep (b,s)) (B,([],[])))≤12*(A.length+B.length+1) := by
   let L := A.reverse.take j
   let s := L.foldl (fun s b => divideStep (b,s)) (B,([],[]))
   have hb := divide_fold_base L B [] []
   have hr := divide_fold_rlength L B [] []
   have hq := divide_fold_qlength L B [] []
   have hlen : L.length≤ A.length := by dsimp [L]; simp only [List.length_take,List.length_reverse]; omega
   change s.1=B at hb
   change s.2.1.length≤[].length+L.length at hr
   change s.2.2.length=[].length+L.length at hq
   simp only [List.length_nil,Nat.zero_add] at hr hq
   have hvB := BinaryAdder.volume_bits s.1
   have hvR := BinaryAdder.volume_bits s.2.1
   have hvQ := BinaryAdder.volume_bits s.2.2
   rw [hb] at hvB
   change volume (s.1,(s.2.1,s.2.2))≤ _
   simp only [volume_pair]
   rw [hb]
   omega

 theorem division_fold_time : ∃ C q : ℕ,0< C ∧ ∀ A B : List Bool,
     divideStepRealizer.fold.time (A.reverse,(B,([],[])))≤ C*(A.length+B.length+1)^q := by
   obtain ⟨C,q,hC,hR⟩ := divideStep_polynomial
   refine ⟨C*17^q+2000,q+2,by positivity,?_⟩
   intro A B
   apply bit_fold_envelope divideStepRealizer C q (fun x => (hR x).1)
   · omega
   · simp only [List.length_reverse]; omega
   · rw [volume_reverse]
     have hA := BinaryAdder.volume_bits A
     omega
   · intro j hj
     exact division_prefix_volume A B j (by simpa only [List.length_reverse] using hj)

 theorem divideInitial_polynomial : PolyBound divideInitial := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : List Bool×List Bool => ([] : List Bool))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   exact polynomial_pair (polynomial_comp (linear_polynomial linear_fst) reverse_polynomial)
     (polynomial_pair (linear_polynomial linear_snd) (polynomial_pair (linear_polynomial hn) (linear_polynomial hn)))

 theorem divisionFinish_polynomial : PolyBound divisionFinish :=
   polynomial_pair (polynomial_comp (linear_polynomial (linear_comp linear_snd linear_snd)) trim_polynomial)
     (polynomial_comp (linear_polynomial (linear_comp linear_snd linear_fst)) trim_polynomial)

 theorem divide_time : ∃ C q : ℕ,0< C ∧ ∀ A B : List Bool,
     divideRealizer.time (A,B)≤ C*(A.length+B.length+1)^q := by
   obtain ⟨C,q,hC,hfold⟩ := division_fold_time
   obtain ⟨I,p,hI,hinit⟩ := divideInitial_polynomial
   obtain ⟨D,r,hD,hpost⟩ := divisionFinish_polynomial
   let e := p+q+r+2
   refine ⟨I*5^p+C+D*13^r+1000,e,by positivity,?_⟩
   intro A B
   let z := A.length+B.length+1
   let initial : List Bool×DivisionState := (A.reverse,(B,([],[])))
   let final := A.reverse.foldl (fun s b => divideStep (b,s)) (B,([],[]))
   have hz : 1≤ z := by dsimp [z]; omega
   have hp : z^p≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hq : z^q≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hr : z^r≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hze : z≤ z^e := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by dsimp [e]; omega : 1≤ e)
   have hA := BinaryAdder.volume_bits A
   have hB := BinaryAdder.volume_bits B
   have hvx : volume (A,B)+1≤5*z := by simp only [volume_pair]; dsimp [z]; omega
   have hvi : volume initial≤7*z := by dsimp [initial]; simp only [volume_pair,volume_nil,volume_reverse]; dsimp [z]; omega
   have hvf : volume final≤12*z := by
     have hh := division_prefix_volume A B A.length le_rfl
     rw [← List.length_reverse (as := A), List.take_length] at hh
     simpa only [List.length_reverse] using hh
   have hi : divideInitial.time (A,B)≤ I*5^p*z^e := by
     have hh := ((hinit (A,B)).1).trans (Nat.mul_le_mul_left I (Nat.pow_le_pow_left hvx p))
     simp only [mul_pow] at hh
     exact hh.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (I*5^p) hp)
   have hf : divideStepRealizer.fold.time initial≤ C*z^e := (hfold A B).trans (Nat.mul_le_mul_left C hq)
   have ho : divisionFinish.time final≤ D*13^r*z^e := by
     have hh := ((hpost final).1).trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left (show volume final+1≤13*z by omega) r))
     simp only [mul_pow] at hh
     exact hh.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*13^r) hr)
   have hcopy : 10*(volume initial+1)+10*(volume final+1)≤1000*z^e := by omega
   have heq : divideRealizer.time (A,B)=divideInitial.time (A,B)+divideStepRealizer.fold.time initial+
       10*(volume initial+1)+divisionFinish.time final+10*(volume final+1) := by
     dsimp only [divideRealizer,divide]
     simp only [Realizer.time_congr,Realizer.time_comp,Function.comp_apply]
     rfl
   rw [heq]
   change _≤(I*5^p+C+D*13^r+1000)*z^e
   nlinarith only [hi,hf,ho,hcopy]

 theorem divide_lengths (A B : List Bool) :
     (divide A B).1.length≤ A.length ∧ (divide A B).2.length≤ A.length := by
   have hr := divide_fold_rlength A.reverse B [] []
   have hq := divide_fold_qlength A.reverse B [] []
   simp only [List.length_nil,Nat.zero_add,List.length_reverse] at hr hq
   exact ⟨(trim_length _).trans hq.le,(trim_length _).trans hr⟩

 theorem divide_polynomial : PolyBound divideRealizer := by
   obtain ⟨C,q,hC,hT⟩ := divide_time
   refine ⟨C+12,q+1,by omega,?_⟩
   rintro ⟨A,B⟩
   let z := volume (A,B)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hA := bits_length_volume A
   have hB := bits_length_volume B
   have hbase : A.length+B.length+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hp : (A.length+B.length+1)^q≤ z^(q+1) := (Nat.pow_le_pow_left hbase q).trans (Nat.pow_le_pow_right hz (by omega))
   have ht := (hT A B).trans (Nat.mul_le_mul_left C hp)
   have hvQ := BinaryAdder.volume_bits (divide A B).1
   have hvR := BinaryAdder.volume_bits (divide A B).2
   have hlen := divide_lengths A B
   have hpow : z≤ z^(q+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+1)
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume ((divide A B).1,(divide A B).2)≤ _
     simp only [volume_pair]
     have hv : volume (divide A B).1+volume (divide A B).2+1≤12*z^(q+1) := by omega
     simpa only [z,volume_pair] using hv.trans (Nat.mul_le_mul_right (z^(q+1)) (show 12≤ C+12 from Nat.le_add_left _ _))

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

 theorem polynomial_iterate_bounded {f : α → α} {R : Realizer f} (hR : PolyBound R) (E : ℕ)
    (hg : ∀x j,volume (f^[j] x)≤ E*(volume x+1)) : PolyBound R.iterate := by
   obtain ⟨C,q,hC,hR⟩ := hR
   let F := C*(E+1)^q
   refine ⟨100000*(F+E+10),q+2,by dsimp [F]; positivity,?_⟩
   rintro ⟨n,a⟩
   let z := volume (n,a)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hn : n+1≤ z := by dsimp [z]; simp only [volume_pair,volume_nat]; omega
   have ha : volume a+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hV (j : ℕ) (_hj : j≤ n) : volume (f^[j] a)≤ E*z :=
     (hg a j).trans (Nat.mul_le_mul_left E ha)
   have hT (j : ℕ) (hj : j< n) : R.time (f^[j] a)≤ F*z^q := by
     have hh := (hR (f^[j] a)).1
     have hv := hV j hj.le
     have hbase : volume (f^[j] a)+1≤(E+1)*z := by nlinarith
     have ht := hh.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q))
     simpa only [F,mul_pow,Nat.mul_assoc] using ht
   have ht := Realizer.time_iterate_le R n a (F*z^q) (E*z) hT hV
   have hq : z^(q+1)≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hq2 : z^2≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hze : z≤ z^(q+2) := (show z≤ z^2 by nlinarith).trans hq2
   constructor
   · change _≤100000*(F+E+10)*z^(q+2)
     have hmul : (n+1)*(F*z^q+E*z+n+1)≤ z*(F*z^q+(E+3)*z) := Nat.mul_le_mul hn (by nlinarith)
     have hmul' := Nat.mul_le_mul_left 10000 hmul
     have hp1 := Nat.mul_le_mul_left (10000*F) hq
     have hp2 := Nat.mul_le_mul_left (10000*(E+3)) hq2
     have hs : R.iterate.time (n,a)≤(10000*F+10000*(E+3))*z^(q+2) := by
       rw [pow_succ] at hp1
       nlinarith only [ht,hmul',hp1,hp2]
     exact hs.trans (Nat.mul_le_mul_right _ (iterate_coefficient F E))
   · change volume (f^[n] a)≤100000*(F+E+10)*z^(q+2)
     exact (hV n le_rfl).trans ((Nat.mul_le_mul_left E hze).trans
       (Nat.mul_le_mul_right _ (by have := iterate_output_coefficient F E; omega)))

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack.BinaryGcd
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem step_polynomial : PolyBound stepRealizer := by
   unfold stepRealizer
   apply polynomial_congr
   exact polynomial_comp
     (polynomial_pair (linear_polynomial (linear_comp linear_snd nonempty_linear)) (linear_polynomial linear_id))
     (polynomial_choose (polynomial_pair (linear_polynomial linear_snd)
       (polynomial_comp divide_polynomial (linear_polynomial linear_snd))) (linear_polynomial linear_id))

 theorem iterate_volume (s : List Bool×List Bool) (t : ℕ) : volume (step^[t] s)≤5*(volume s+1) := by
   rcases s with ⟨A,B⟩
   have hlen := length_iter (A,B) t
   dsimp only at hlen
   have hA := bits_length_volume A
   have hB := bits_length_volume B
   have hvA := BinaryAdder.volume_bits (step^[t] (A,B)).1
   have hvB := BinaryAdder.volume_bits (step^[t] (A,B)).2
   change volume ((step^[t] (A,B)).1,(step^[t] (A,B)).2)≤ _
   simp only [volume_pair]
   omega

 theorem iterate_polynomial : PolyBound stepRealizer.iterate :=
   polynomial_iterate_bounded step_polynomial 5 iterate_volume

theorem wordLength_polynomial : PolyBound BinaryAdder.wordLength := by
   refine ⟨1000002,2,by omega,?_⟩
   intro A
   have ht := BinaryAdder.wordLength_time A
   have hlen := bits_length_volume A
   have hp := Nat.pow_le_pow_left (show A.length+1≤ volume A+1 by omega) 2
   have hz : 1≤ volume A+1 := by omega
   have hpow : volume A+1≤(volume A+1)^2 := by nlinarith
   constructor
   · exact ht.trans ((Nat.mul_le_mul_left 1000000 hp).trans (Nat.mul_le_mul_right _ (by omega)))
   · simp only [volume_nat]
     omega

 theorem nat_add_polynomial : PolyBound Realizer.add := by
   refine ⟨10000001,2,by omega,?_⟩
   rintro ⟨a,b⟩
   have ht := Realizer.time_add_le a b
   have hbase : a+b+1≤ volume (a,b)+1 := by simp only [volume_pair,volume_nat]; omega
   have hp := Nat.pow_le_pow_left hbase 2
   have hv : volume (a+b)≤2*(volume (a,b)+1)^2 := by
     simp only [volume_nat,volume_pair]
     nlinarith
   constructor
   · exact ht.trans ((Nat.mul_le_mul_left 10000000 hp).trans (Nat.mul_le_mul_right _ (by omega)))
   · exact hv.trans (Nat.mul_le_mul_right _ (by omega))

 theorem iterationCount_polynomial : PolyBound iterationCount := by
   unfold iterationCount
   apply polynomial_congr
   exact polynomial_comp
     (polynomial_pair (polynomial_comp (linear_polynomial linear_snd) wordLength_polynomial)
       (polynomial_comp (linear_polynomial linear_snd) wordLength_polynomial))
     nat_add_polynomial

 theorem initial_polynomial : PolyBound initialRealizer :=
   polynomial_pair (polynomial_comp (linear_polynomial linear_fst) trim_polynomial)
     (polynomial_comp (linear_polynomial linear_snd) trim_polynomial)

 theorem gcd_polynomial : PolyBound gcdRealizer := by
   apply polynomial_comp _ (linear_polynomial linear_fst)
   unfold runRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair iterationCount_polynomial initial_polynomial) iterate_polynomial

end EdgeSublinearMWIS.Main.RawStack.BinaryGcd
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem normalizeWords_polynomial : PolyBound normalizeWordsRealizer := by
   have h1 : PolyBound normalizeFirst := polynomial_comp
     (polynomial_comp (polynomial_pair (linear_polynomial (linear_comp linear_fst linear_fst)) (linear_polynomial linear_snd)) divide_polynomial)
     (linear_polynomial linear_fst)
   have h2 : PolyBound normalizeSecond := polynomial_comp
     (polynomial_comp (polynomial_pair (linear_polynomial (linear_comp linear_fst linear_snd)) (linear_polynomial linear_snd)) divide_polynomial)
     (linear_polynomial linear_fst)
   unfold normalizeWordsRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (linear_polynomial linear_id) BinaryGcd.gcd_polynomial) (polynomial_pair h1 h2)

 theorem normalizeWords_values (A B : List Bool) (hB : 0< value B) :
     value (normalizeWords A B).1=value A/(value A).gcd (value B) ∧
     value (normalizeWords A B).2=value B/(value A).gcd (value B) := by
   have hD : 0< value (BinaryGcd.gcd A B) := by rw [BinaryGcd.gcd_value]; exact Nat.gcd_pos_of_pos_right _ hB
   exact ⟨(divide_value A _ hD).1.trans (by rw [BinaryGcd.gcd_value]),
     (divide_value B _ hD).1.trans (by rw [BinaryGcd.gcd_value])⟩

 theorem normalizeWords_canonical (A B : List Bool) :
     trim (normalizeWords A B).1=(normalizeWords A B).1 ∧ trim (normalizeWords A B).2=(normalizeWords A B).2 :=
   ⟨trim_idem _,trim_idem _⟩

theorem signedValue_natAbs (b : Bool) (A : List Bool) : (signedValue b A).natAbs=value A := by
   cases b <;> simp [signedValue]

 theorem normalized_rat_num_den (z : ℤ) (d : ℕ) (hd : 0< d) :
     ((z : ℚ)/d).num.natAbs=z.natAbs/(z.natAbs.gcd d) ∧
     ((z : ℚ)/d).den=d/(z.natAbs.gcd d) := by
   have he : (z : ℚ)/(d : ℚ)=Rat.normalize z d (by omega) := by
     rw [Rat.normalize_eq_mkRat,Rat.mkRat_eq_divInt,Rat.divInt_eq_div]
     norm_cast
   rw [he,Rat.num_normalize,Rat.den_normalize]
   constructor
   · rw [Int.natAbs_ediv_of_dvd]
     · simp
     · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
   · rfl

 theorem normalizeWords_rat (b : Bool) (A B : List Bool) (hB : 0< value B) :
     (normalizeWords A B).1=natBits (((signedValue b A : ℚ)/value B).num.natAbs) ∧
     (normalizeWords A B).2=natBits (((signedValue b A : ℚ)/value B).den) := by
   have hv := normalizeWords_values A B hB
   have hr := normalized_rat_num_den (signedValue b A) (value B) hB
   rw [signedValue_natAbs] at hr
   have hc := normalizeWords_canonical A B
   constructor
   · rw [canonical_eq_natBits _ hc.1,hv.1,← hr.1]
   · rw [canonical_eq_natBits _ hc.2,hv.2,← hr.2]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem cons_fold_polynomial : PolyBound (Realizer.cons : Realizer (fun x : Bool×List Bool => x.1::x.2)).fold := by
   refine ⟨100000,3,by omega,?_⟩
   rintro ⟨A,B⟩
   let z := A.length+B.length+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hvol : ∀j,j≤ A.length → volume ((A.take j).foldl (fun s b => b::s) B)≤12*z := by
     intro j hj
     rw [Realizer.fold_cons_eq]
     have hv := BinaryAdder.volume_bits ((A.take j).reverse++B)
     simp only [List.length_append,List.length_reverse,List.length_take] at hv
     dsimp [z]
     omega
   have ht := bit_fold_envelope (Realizer.cons : Realizer (fun x : Bool×List Bool => x.1::x.2)) 3 1
     (fun x => by change volume x+2≤3*(volume x+1)^1; simp only [pow_one]; omega) A B z hz (by dsimp [z]; omega)
     (by have hh := BinaryAdder.volume_bits A; dsimp [z]; omega) hvol
   have hbase : z≤ volume (A,B)+1 := by
     have hA := bits_length_volume A
     have hB := bits_length_volume B
     dsimp [z]; simp only [volume_pair]; omega
   have hp := Nat.pow_le_pow_left hbase 3
   constructor
   · have he : 3*17^1+2000≤100000 := by norm_num
     exact ht.trans ((Nat.mul_le_mul_left _ hp).trans (Nat.mul_le_mul_right _ he))
   · change volume (A.foldl (fun s b => b::s) B)≤ _
     have hv := hvol A.length le_rfl
     rw [List.take_length] at hv
     have hh : z≤(volume (A,B)+1)^3 := hbase.trans (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1≤ volume (A,B)+1) (by omega : 1≤3))
     have hs : volume (A.foldl (fun s b => b::s) B)≤12*(volume (A,B)+1)^3 := by omega
     exact hs.trans (Nat.mul_le_mul_right _ (by omega))

 theorem appendBits_polynomial : PolyBound appendBits := by
   unfold appendBits
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (polynomial_comp (linear_polynomial linear_fst) reverse_polynomial)
     (linear_polynomial linear_snd)) cons_fold_polynomial

theorem prependTrue_linear : Linear prependTrue := by
   have ht : Linear (Realizer.constant true : Realizer (fun _ : List Bool => true)) := linear_bool _ 2000 (fun L => by change (2*3+1)*(20*volume L+50*3+50)≤ _; omega)
   exact linear_comp (linear_pair ht linear_id) linear_cons
 
 theorem replicateTrue_polynomial : PolyBound replicateTrue := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : ℕ => ([] : List Bool))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold replicateTrue
   apply polynomial_congr
   apply polynomial_comp (polynomial_pair (linear_polynomial linear_id) (linear_polynomial hn))
   exact polynomial_iterate (linear_polynomial prependTrue_linear) 4 (fun L => by simp only [volume_cons,volume_bool_true]; omega)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem rational_sign (b : Bool) (A B : List Bool) (hB : 0< value B) :
     rationalSign (b,(A,B))=decide ((((signedValue b A : ℚ)/value B).num)<0) := by
   have hv : (trim A).isEmpty=false ↔ 0< value A := by
     constructor
     · intro h
       have hn : trim A≠[] := by intro he; simp [he] at h
       have hh := BinaryGcd.value_positive (trim A) (trim_idem A) hn
       rwa [trim_value] at hh
     · intro h
       cases he : trim A with
       | nil => have hh := trim_value A; rw [he] at hh; simp [value] at hh; omega
       | cons a L => rfl
   have hneg : (((signedValue b A : ℚ)/value B).num<0) ↔ b=true ∧ 0< value A := by
     have hp : (0 : ℚ)< value B := by exact_mod_cast hB
     rw [Rat.num_neg,div_neg_iff]
     cases b <;> simp [signedValue,hp,not_lt_of_gt hp]
   cases b <;> cases he : (trim A).isEmpty <;> simp_all [rationalSign]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

 theorem linear_constant (b : β) : Linear (Realizer.constant b : Realizer (fun _ : α => b)) := by
   let C := (2*volume b+1)*(50*volume b+70)+volume b+1
   refine linear_of _ C (by dsimp [C]; positivity) ?_ ?_
   · intro x
     change (2*volume b+1)*(20*volume x+50*volume b+50)≤ C*(volume x+1)
     have hb : 20*volume x+50*volume b+50≤(50*volume b+70)*(volume x+1) := by
       nlinarith [Nat.zero_le (volume b*volume x)]
     have hh := Nat.mul_le_mul_left (2*volume b+1) hb
     have hc : (2*volume b+1)*(50*volume b+70)≤ C := by dsimp [C]; omega
     exact hh.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (volume x+1) hc)
   · intro x
     change volume b≤ C*(volume x+1)
     have hc : volume b≤ C := by dsimp [C]; omega
     exact hc.trans (Nat.le_mul_of_pos_right _ (by omega))

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem succ_linear : Linear Realizer.succ := by
   refine linear_of _ 300 (by omega) (fun n => (Realizer.time_succ_le n).trans (by simp only [volume_nat]; omega)) ?_
   intro n
   simp only [volume_nat]
   omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem signedValue_encode (z : ℤ) : signedValue (decide (z<0)) (natBits z.natAbs)=z := by
   cases z <;> simp [signedValue,value_natBits] <;> omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem trim_volume (A : List Bool) : volume (trim A)≤ volume A := by
   induction A with
   | nil => rfl
   | cons b A ih =>
     by_cases ht : trim A=[]
     · cases b <;> simp [trim,ht,volume_cons] <;> have hh := volume_pos A <;> omega
     · simp only [trim,ht,if_false,volume_cons]
       omega
 theorem increment_volume (A : List Bool) : volume (increment A)≤ volume A+4 := by
   induction A with
   | nil => decide
   | cons b A ih => cases b <;> simp [increment,volume_cons] at * <;> omega

theorem nextWord_polynomial : PolyBound nextWordRealizer :=
   polynomial_comp (polynomial_comp (polynomial_pair (linear_polynomial linear_id)
     (linear_polynomial (linear_constant [true]))) word_polynomial) trim_polynomial

theorem nextWord_eq (A : List Bool) : nextWord A=trim (increment A) := by
   apply canonical_value_injective _ _ (nextWord_canonical A) (trim_idem _)
   rw [nextWord_value,trim_value,increment_value]
 theorem nextWord_volume (A : List Bool) : volume (nextWord A)≤ volume A+4 := by
   rw [nextWord_eq]
   exact (trim_volume _).trans (increment_volume A)

theorem naturalWord_polynomial : PolyBound naturalWordRealizer := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : ℕ => ([] : List Bool))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold naturalWordRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (linear_polynomial linear_id) (linear_polynomial hn))
     (polynomial_iterate nextWord_polynomial 4 nextWord_volume)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

 theorem growth_coefficient (F E : ℕ) : 10000*F+10000*E+10000≤100000*(F+E+10) := by omega
 theorem growth_output_coefficient (F E : ℕ) : E≤100000*(F+E+10) := by omega

 theorem polynomial_iterate_growth {f : α → α} {R : Realizer f} (hR : PolyBound R) (E r : ℕ)
    (hg : ∀x j,volume (f^[j] x)≤ E*(volume x+j+1)^r) : PolyBound R.iterate := by
   obtain ⟨C,q,hC,hR⟩ := hR
   let F := C*(E+1)^q
   let e := r*q+r+2
   refine ⟨100000*(F+E+10),e,by dsimp [F]; positivity,?_⟩
   rintro ⟨n,a⟩
   let z := volume (n,a)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hn : n+1≤ z := by dsimp [z]; simp only [volume_pair,volume_nat]; omega
   have ha : volume a+n+1≤ z := by dsimp [z]; simp only [volume_pair,volume_nat]; omega
   have hV (j : ℕ) (hj : j≤ n) : volume (f^[j] a)≤ E*z^r :=
     (hg a j).trans (Nat.mul_le_mul_left E (Nat.pow_le_pow_left (by omega) r))
   have hT (j : ℕ) (hj : j< n) : R.time (f^[j] a)≤ F*z^(r*q) := by
     have hh := (hR (f^[j] a)).1
     have hv := hV j hj.le
     have hp : 1≤ z^r := one_le_pow₀ hz
     have hbase : volume (f^[j] a)+1≤(E+1)*z^r := by nlinarith
     have ht := hh.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q))
     simpa only [F,mul_pow,pow_mul,Nat.mul_assoc] using ht
   have ht := Realizer.time_iterate_le R n a (F*z^(r*q)) (E*z^r) hT hV
   have hq : z^(r*q+1)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hr : z^(r+1)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have h2 : z^2≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   constructor
   · change _≤100000*(F+E+10)*z^e
     have hm := Nat.mul_le_mul hn (show F*z^(r*q)+E*z^r+n+1≤ F*z^(r*q)+E*z^r+z by omega)
     have hm' := Nat.mul_le_mul_left 10000 hm
     have hpq := Nat.mul_le_mul_left (10000*F) hq
     have hpr := Nat.mul_le_mul_left (10000*E) hr
     have hp2 := Nat.mul_le_mul_left 10000 h2
     have hs : R.iterate.time (n,a)≤(10000*F+10000*E+10000)*z^e := by
       rw [pow_succ] at hpq hpr
       nlinarith only [ht,hm',hpq,hpr,hp2]
     exact hs.trans (Nat.mul_le_mul_right _ (growth_coefficient F E))
   · change volume (f^[n] a)≤100000*(F+E+10)*z^e
     have hp := Nat.pow_le_pow_right hz (by dsimp [e]; omega : r≤ e)
     have hh := (hV n le_rfl).trans (Nat.mul_le_mul_left E hp)
     exact hh.trans (Nat.mul_le_mul_right _ (growth_output_coefficient F E))

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

 theorem length_volume (L : List α) : L.length≤ volume L := by
   induction L with
   | nil => simp
   | cons a L ih => simp only [List.length_cons,volume_cons]; omega
 
 theorem mapEnvironment_time {f : α×γ → β} (R : Realizer f) (x : List α×γ) :
     (mapEnvironment R).time x=(R.uniform Unit).map.time () x := rfl

 theorem polynomial_mapEnvironment {f : α×γ → β} {R : Realizer f} (hR : PolyBound R) : PolyBound (mapEnvironment R) := by
   obtain ⟨C,q,hC,hR⟩ := hR
   refine ⟨100000*(C+10),q+2,by positivity,?_⟩
   rintro ⟨xs,e⟩
   let z := volume (xs,e)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hlen := length_volume xs
   have hlenz : xs.length+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hvolz : volume xs+volume e+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hq : z^q≤ z^(q+1) := Nat.pow_le_pow_right hz (by omega)
   have hze : z≤ z^(q+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+1)
   have hp1 : 1≤ z^(q+1) := one_le_pow₀ hz
   have hbounds (a : α) (ha : a∈xs) : R.time (a,e)≤ C*z^q ∧ volume (f (a,e))≤ C*z^q := by
     have hv := volume_mem_le ha
     have hbase : volume (a,e)+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
     have hh := hR (a,e)
     exact ⟨hh.1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q)),
       hh.2.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q))⟩
   have hout : volume (xs.map (fun a => f (a,e)))≤(C+2)*z^(q+1) := by
     have hh := volume_list_le (xs.map (fun a => f (a,e))) (C*z^q) (by
       intro b hb
       obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
       exact (hbounds a ha).2)
     rw [List.length_map] at hh
     have hm := Nat.mul_le_mul (show xs.length≤ z by omega) (show C*z^q+1≤ C*z^q+1 by rfl)
     have he : z*(C*z^q+1)=C*z^(q+1)+z := by rw [pow_succ]; ring
     rw [he] at hm
     nlinarith only [hh,hm,hze,hp1]
   have ht := Uniform.time_map (R.uniform Unit) () xs e (C*z^q) (fun a ha => (hbounds a ha).1)
   rw [Nat.mul_assoc] at ht
   have hinner : C*z^q+volume xs+volume e+volume (xs.map (fun a => f (a,e)))+1≤(2*C+6)*z^(q+1) := by
     have htime := Nat.mul_le_mul_left C hq
     nlinarith only [htime,hout,hvolz,hze,hp1]
   have hmul := Nat.mul_le_mul_left 30000 (Nat.mul_le_mul hlenz hinner)
   have he : 30000*(z*((2*C+6)*z^(q+1)))=30000*(2*C+6)*z^(q+2) := by rw [pow_succ]; ring
   rw [he] at hmul
   have hcoef : 30000*(2*C+6)≤100000*(C+10) := by omega
   constructor
   · rw [mapEnvironment_time]
     change (R.uniform Unit).map.time () (xs,e)≤100000*(C+10)*z^(q+2)
     have hh : (R.uniform Unit).map.time () (xs,e)≤30000*(2*C+6)*z^(q+2) := ht.trans hmul
     exact hh.trans (Nat.mul_le_mul_right (z^(q+2)) hcoef)
   · change volume (xs.map (fun a => f (a,e)))≤ _
     have hp := Nat.pow_le_pow_right hz (by omega : q+1≤ q+2)
     exact hout.trans ((Nat.mul_le_mul_left (C+2) hp).trans (Nat.mul_le_mul_right _ (by omega)))

theorem polynomial_mapList {f : α → β} {R : Realizer f} (hR : PolyBound R) : PolyBound (mapList R) := by
   have hu : Linear (Realizer.unit : Realizer (fun _ : List α => ())) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold mapList
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (linear_polynomial linear_id) (linear_polynomial hu))
     (polynomial_mapEnvironment (polynomial_comp (linear_polynomial linear_fst) hR))

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem multiply_prefix_volume (A B : List Bool) (j : ℕ) (hj : j≤ B.length) :
     volume ((B.take j).foldl (fun s b => multiplyStep (b,s)) (A,[]))≤12*(A.length+B.length+1) := by
   let s := (B.take j).foldl (fun s b => multiplyStep (b,s)) (A,[])
   have hfirst := multiply_first_length A (B.take j) []
   have hsecond := multiply_prefix_length A B j
   have htake : (B.take j).length≤ B.length := by simpa only [List.length_take] using Nat.min_le_right j B.length
   have hvA := BinaryAdder.volume_bits s.1
   have hvB := BinaryAdder.volume_bits s.2
   change s.1.length=A.length+(B.take j).length at hfirst
   change s.2.length≤ A.length+B.length at hsecond
   change volume (s.1,s.2)≤ _
   simp only [volume_pair]
   omega

 theorem multiply_fold_time : ∃ C q : ℕ,0< C ∧ ∀ A B : List Bool,
     multiplyStepRealizer.fold.time (B,(A,[]))≤ C*(A.length+B.length+1)^q := by
   obtain ⟨C,q,hC,hpoly⟩ := multiplyStep_polynomial
   refine ⟨C*17^q+2000,q+2,by positivity,?_⟩
   intro A B
   let z := A.length+B.length+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hvB : volume B≤5*z := by have hh := BinaryAdder.volume_bits B; dsimp [z]; omega
   have hvA : volume A≤5*z := by have hh := BinaryAdder.volume_bits A; dsimp [z]; omega
   have hvol := multiply_prefix_volume A B
   have htime (j : ℕ) (hj : j< B.length) :
       multiplyStepRealizer.time (B[j],(B.take j).foldl (fun s b => multiplyStep (b,s)) (A,[]))≤ C*17^q*z^q := by
     have hh := (hpoly (B[j],(B.take j).foldl (fun s b => multiplyStep (b,s)) (A,[]))).1
     have hb := volume_bool B[j]
     have hs := hvol j hj.le
     have hv : volume (B[j],(B.take j).foldl (fun s b => multiplyStep (b,s)) (A,[]))+1≤17*z := by
       simp only [volume_pair]
       change _≤17*z
       change _≤12*z at hs
       omega
     have hp := Nat.pow_le_pow_left hv q
     have ht := hh.trans (Nat.mul_le_mul_left C hp)
     simpa only [mul_pow,Nat.mul_assoc] using ht
   have hf := fold_prefix_bound multiplyStepRealizer B (A,[]) (C*17^q*z^q) (12*z) hvol htime
   have hBL : B.length≤ z := by dsimp [z]; omega
   have hq1 : z^(q+1)≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hq2 : z^2≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hzgrow : z≤ z^2 := by nlinarith
   have hmul : B.length*(C*17^q*z^q+20*(volume B+2*(12*z)+1))≤ z*(C*17^q*z^q+600*z) := by
     apply Nat.mul_le_mul hBL
     omega
   have hqprod : z*(C*17^q*z^q)=C*17^q*z^(q+1) := by rw [pow_succ]; ring
   have hf' : Realizer.foldTime multiplyStepRealizer (A,[]) B≤(C*17^q+1000)*z^(q+2) := by
     have ht := Nat.mul_le_mul_left (C*17^q) hq1
     have hc := Nat.mul_le_mul_left 1000 hq2
     simp only [Nat.mul_add,hqprod] at hmul
     nlinarith only [hf,hmul,ht,hc,hzgrow,hz]
   rw [Realizer.time_fold]
   simp only [volume_pair,volume_nil]
   change _≤(C*17^q+2000)*z^(q+2)
   have hpow : z≤ z^(q+2) := hzgrow.trans hq2
   nlinarith only [hf',hvA,hvB,hpow,hz]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem multiplyInitial_linear : Linear multiplyInitial := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : List Bool×List Bool => ([] : List Bool))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   exact linear_pair linear_snd (linear_pair linear_fst hn)

 theorem multiply_time : ∃ C q : ℕ,0< C ∧ ∀ A B : List Bool,
     multiplyRealizer.time (A,B)≤ C*(A.length+B.length+1)^q := by
   obtain ⟨C,q,hC,hfold⟩ := multiply_fold_time
   obtain ⟨I,hI,hinit⟩ := multiplyInitial_linear
   let post := (Realizer.snd : Realizer (Prod.snd : List Bool×List Bool → List Bool)).comp trimRealizer
   have hp : PolyBound post := polynomial_comp (linear_polynomial linear_snd) trim_polynomial
   obtain ⟨D,r,hD,hpost⟩ := hp
   let e := q+r+2
   refine ⟨5*I+C+D*13^r+1000,e,by positivity,?_⟩
   intro A B
   let z := A.length+B.length+1
   let initial : List Bool×(List Bool×List Bool) := (B,(A,[]))
   let final := B.foldl (fun s b => multiplyStep (b,s)) (A,[])
   have hz : 1≤ z := by dsimp [z]; omega
   have he1 : 1≤ e := by dsimp [e]; omega
   have hq : z^q≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hr : z^r≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hze : z≤ z^e := by simpa only [pow_one] using Nat.pow_le_pow_right hz he1
   have hA := BinaryAdder.volume_bits A
   have hB := BinaryAdder.volume_bits B
   have hvx : volume (A,B)≤4*z := by simp only [volume_pair]; dsimp [z]; omega
   have hvi : volume initial≤6*z := by dsimp [initial]; simp only [volume_pair,volume_nil]; dsimp [z]; omega
   have hvf : volume final≤12*z := by
     have hh := multiply_prefix_volume A B B.length le_rfl
     simpa only [List.take_length] using hh
   have hi : multiplyInitial.time (A,B)≤5*I*z^e := by
     have hh := (hinit (A,B)).1
     have hh' := hh.trans (Nat.mul_le_mul_left I (show volume (A,B)+1≤5*z by omega))
     exact hh'.trans (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left (5*I) hze)
   have hf : multiplyStepRealizer.fold.time initial≤ C*z^e := (hfold A B).trans (Nat.mul_le_mul_left C hq)
   have ho : post.time final≤ D*13^r*z^e := by
     have hh := (hpost final).1
     have hbase : volume final+1≤13*z := by omega
     have hh' := hh.trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left hbase r))
     simp only [mul_pow] at hh'
     exact hh'.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*13^r) hr)
   have hcopy : 10*(volume initial+1)+10*(volume final+1)≤1000*z^e := by omega
   have heq : multiplyRealizer.time (A,B)=multiplyInitial.time (A,B)+multiplyStepRealizer.fold.time initial+
       10*(volume initial+1)+post.time final+10*(volume final+1) := by
     dsimp only [multiplyRealizer,multiply]
     simp only [Realizer.time_congr,Realizer.time_comp,Function.comp_apply]
     dsimp only [post,initial,final]
     rw [Realizer.time_comp]
     ring
   rw [heq]
   change _≤(5*I+C+D*13^r+1000)*z^e
   nlinarith only [hi,hf,ho,hcopy]

 theorem multiply_polynomial : PolyBound multiplyRealizer := by
   obtain ⟨C,q,hC,hT⟩ := multiply_time
   refine ⟨C+5,q+1,by omega,?_⟩
   rintro ⟨A,B⟩
   let z := volume (A,B)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hA := bits_length_volume A
   have hB := bits_length_volume B
   have hbase : A.length+B.length+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hp : (A.length+B.length+1)^q≤ z^(q+1) := (Nat.pow_le_pow_left hbase q).trans (Nat.pow_le_pow_right hz (by omega))
   have ht := (hT A B).trans (Nat.mul_le_mul_left C hp)
   have hv := BinaryAdder.volume_bits (multiply A B)
   have hlen := multiply_length A B
   have hpow : z≤ z^(q+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+1)
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume (multiply A B)≤ _
     have hv' : volume (multiply A B)≤5*z^(q+1) := by omega
     exact hv'.trans (Nat.mul_le_mul_right _ (by omega))

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

 theorem fold_select_mem (f : α×α → α) (h : ∀a b,f (a,b)=a ∨ f (a,b)=b) (xs : List α) (b : α) :
     xs.foldl (fun b a => f (a,b)) b=b ∨ xs.foldl (fun b a => f (a,b)) b∈xs := by
   induction xs generalizing b with
   | nil => exact Or.inl rfl
   | cons a xs ih =>
     rw [List.foldl_cons]
     rcases ih (f (a,b)) with he|hm
     · rw [he]
       rcases h a b with ha|hb
       · exact Or.inr (by simp [ha])
       · exact Or.inl hb
     · exact Or.inr (List.mem_cons_of_mem a hm)

 theorem polynomial_fold_select {f : α×α → α} {R : Realizer f} (hR : PolyBound R)
     (hf : ∀a b,f (a,b)=a ∨ f (a,b)=b) : PolyBound R.fold := by
   obtain ⟨C,q,hC,hR⟩ := hR
   refine ⟨C*3^q+1000,q+2,by positivity,?_⟩
   rintro ⟨xs,b⟩
   let z := volume (xs,b)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hlen : xs.length≤ z := by have hh := length_volume xs; dsimp [z]; simp only [volume_pair]; omega
   have hbase : volume xs+volume b+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hv (j : ℕ) (_hj : j≤ xs.length) : volume ((xs.take j).foldl (fun b a => f (a,b)) b)≤ z := by
     rcases fold_select_mem f hf (xs.take j) b with he|hm
     · rw [he]; omega
     · have hm' : (xs.take j).foldl (fun b a => f (a,b)) b∈xs := List.mem_of_mem_take hm
       exact (volume_mem_le hm').trans (by omega)
   have ht (j : ℕ) (hj : j< xs.length) :
       R.time (xs[j],(xs.take j).foldl (fun b a => f (a,b)) b)≤ C*3^q*z^q := by
     have ha := volume_mem_le (List.getElem_mem hj)
     have hb := hv j hj.le
     have he : volume (xs[j],(xs.take j).foldl (fun b a => f (a,b)) b)+1≤3*z := by simp only [volume_pair]; omega
     have hh := ((hR _).1).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left he q))
     simpa only [mul_pow,Nat.mul_assoc] using hh
   have hh := fold_prefix_bound R xs b (C*3^q*z^q) z hv ht
   have hp1 : z^(q+1)≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hp2 : z^2≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hp : z≤ z^(q+2) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+2)
   change volume (xs,b)+1≤ z^(q+2) at hp
   have hm := Nat.mul_le_mul hlen (show C*3^q*z^q+20*(volume xs+2*z+1)≤ C*3^q*z^q+100*z by omega)
   have he : z*(C*3^q*z^q+100*z)=C*3^q*z^(q+1)+100*z^2 := by rw [pow_succ]; ring
   rw [he] at hm
   have htime := Nat.mul_le_mul_left (C*3^q) hp1
   have hcopy := Nat.mul_le_mul_left 100 hp2
   constructor
   · rw [Realizer.time_fold]
     change 2*volume (xs,b)+6+Realizer.foldTime R b xs≤(C*3^q+1000)*z^(q+2)
     nlinarith only [hh,hm,htime,hcopy,hp,hz]
   · change volume (xs.foldl (fun b a => f (a,b)) b)≤ _
     have hv' := hv xs.length le_rfl
     rw [List.take_length] at hv'
     exact hv'.trans (hp.trans (Nat.le_mul_of_pos_left _ (by positivity)))

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

 theorem reverse_polynomial_generic : PolyBound (Realizer.reverse : Realizer (fun L : List α => L.reverse)) := by
   refine ⟨201,2,by omega,?_⟩
   intro L
   have hlen := length_volume L
   have ht := Uniform.time_reverse (I:=Unit) (α:=fun _ => α) () L
   have hm := Nat.mul_le_mul_right (200*(volume L+1)) (show L.length+1≤ volume L+1 by omega)
   constructor
   · have he : 200*(L.length+1)*(volume L+1)≤200*(volume L+1)^2 := by nlinarith only [hm]
     exact ht.trans (he.trans (Nat.mul_le_mul_right _ (by omega)))
   · rw [volume_reverse]
     nlinarith
 theorem take_volume_le (L : List α) (j : ℕ) : volume (L.take j)≤ volume L := by
   have hh := volume_append (L.take j) (L.drop j)
   rw [List.take_append_drop] at hh
   have hp := volume_pos (L.drop j)
   omega
 theorem cons_fold_polynomial_generic : PolyBound (Realizer.cons : Realizer (fun x : α×List α => x.1::x.2)).fold := by
   refine ⟨200,2,by omega,?_⟩
   rintro ⟨A,B⟩
   let z := volume (A,B)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hlen : A.length≤ z := by have hh := length_volume A; dsimp [z]; simp only [volume_pair]; omega
   have hbase : volume A+volume B+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hv (j : ℕ) (_hj : j≤ A.length) : volume ((A.take j).foldl (fun s a => a::s) B)≤ z := by
     rw [Realizer.fold_cons_eq]
     have hh := volume_append (A.take j).reverse B
     rw [volume_reverse] at hh
     have ht := take_volume_le A j
     omega
   have ht (j : ℕ) (hj : j< A.length) :
       (Realizer.cons : Realizer (fun x : α×List α => x.1::x.2)).time (A[j],(A.take j).foldl (fun s a => a::s) B)≤5*z := by
     have ha := volume_mem_le (List.getElem_mem hj)
     have hb := hv j hj.le
     change volume (A[j],(A.take j).foldl (fun s a => a::s) B)+2≤ _
     simp only [volume_pair]
     omega
   have hh := fold_prefix_bound (Realizer.cons : Realizer (fun x : α×List α => x.1::x.2)) A B (5*z) z hv ht
   have hm := Nat.mul_le_mul hlen (show 5*z+20*(volume A+2*z+1)≤100*z by omega)
   have hp : z≤ z^2 := by nlinarith
   constructor
   · rw [Realizer.time_fold]
     change 2*volume (A,B)+6+Realizer.foldTime Realizer.cons B A≤200*z^2
     have he : volume (A,B)+1=z := rfl
     nlinarith only [hh,hm,hp,he,hz]
   · change volume (A.foldl (fun s a => a::s) B)≤ _
     have ho := hv A.length le_rfl
     rw [List.take_length] at ho
     exact ho.trans (hp.trans (Nat.le_mul_of_pos_left _ (by omega)))

theorem appendList_polynomial : PolyBound (appendList : Realizer (fun x : List α×List α => x.1++x.2)) := by
   unfold appendList
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (polynomial_comp (linear_polynomial linear_fst) reverse_polynomial_generic)
     (linear_polynomial linear_snd)) cons_fold_polynomial_generic

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

 theorem polynomial_fold_bounded {f : α×β → β} {R : Realizer f} (hR : PolyBound R) (E : ℕ)
     (hV : ∀ (xs : List α) b j,j≤ xs.length → volume ((xs.take j).foldl (fun b a => f (a,b)) b)≤ E*(volume (xs,b)+1)) :
     PolyBound R.fold := by
   obtain ⟨C,q,hC,hR⟩ := hR
   let F := C*(E+3)^q
   refine ⟨F+100*E+200,q+2,by dsimp [F]; positivity,?_⟩
   rintro ⟨xs,b⟩
   let z := volume (xs,b)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hlen : xs.length≤ z := by have hh := length_volume xs; dsimp [z]; simp only [volume_pair]; omega
   have hxs : volume xs≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hv (j : ℕ) (hj : j≤ xs.length) : volume ((xs.take j).foldl (fun b a => f (a,b)) b)≤ E*z := hV xs b j hj
   have ht (j : ℕ) (hj : j< xs.length) : R.time (xs[j],(xs.take j).foldl (fun b a => f (a,b)) b)≤ F*z^q := by
     have ha := volume_mem_le (List.getElem_mem hj)
     have hb := hv j hj.le
     have hbase : volume (xs[j],(xs.take j).foldl (fun b a => f (a,b)) b)+1≤(E+3)*z := by simp only [volume_pair]; nlinarith
     have hh := ((hR _).1).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q))
     simpa only [F,mul_pow,Nat.mul_assoc] using hh
   have hh := fold_prefix_bound R xs b (F*z^q) (E*z) hv ht
   have hp1 : z^(q+1)≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hp2 : z^2≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hp : z≤ z^(q+2) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+2)
   have hm := Nat.mul_le_mul hlen (show F*z^q+20*(volume xs+2*(E*z)+1)≤ F*z^q+(40*E+40)*z by nlinarith)
   have he : z*(F*z^q+(40*E+40)*z)=F*z^(q+1)+(40*E+40)*z^2 := by rw [pow_succ]; ring
   rw [he] at hm
   have htime := Nat.mul_le_mul_left F hp1
   have hcopy := Nat.mul_le_mul_left (40*E+40) hp2
   constructor
   · rw [Realizer.time_fold]
     change 2*volume (xs,b)+6+Realizer.foldTime R b xs≤(F+100*E+200)*z^(q+2)
     have hinput : volume (xs,b)+1=z := rfl
     nlinarith only [hh,hm,htime,hcopy,hp,hinput,hz]
   · change volume (xs.foldl (fun b a => f (a,b)) b)≤ _
     have hv' := hv xs.length le_rfl
     rw [List.take_length] at hv'
     have hout := hv'.trans (Nat.mul_le_mul_left E hp)
     have hcoef : E≤ F+100*E+200 := by omega
     exact hout.trans (Nat.mul_le_mul_right _ hcoef)

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

theorem flattenStep_polynomial : PolyBound (flattenStepRealizer (α:=α)) :=
   polynomial_comp (linear_polynomial (linear_pair linear_snd linear_fst)) appendList_polynomial
 
 theorem flatten_fold_polynomial : PolyBound (flattenStepRealizer (α:=α)).fold := by
   apply polynomial_fold_bounded flattenStep_polynomial 1
   intro xs acc j _
   rw [flattenFold]
   have hflat := volume_flatten (xs.take j)
   have ht := take_volume_le xs j
   have ha := volume_append acc (xs.take j).flatten
   simp only [volume_pair,one_mul]
   omega
 
 theorem flattenList_polynomial : PolyBound (flattenList (α:=α)) := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : List (List α) => ([] : List α))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold flattenList
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (linear_polynomial linear_id) (linear_polynomial hn)) flatten_fold_polynomial

theorem repeatStep_linear : Linear (repeatStepRealizer (α:=α)) := linear_pair linear_fst linear_cons
 
 theorem volume_replicate (n : ℕ) (a : α) : volume (List.replicate n a)=n*(volume a+1)+1 := by
   induction n with
   | zero => simp
   | succ n ih => rw [List.replicate_succ,volume_cons,ih]; ring
 theorem repeatStep_growth (s : α×List α) (j : ℕ) : volume (repeatStep^[j] s)≤3*(volume s+j+1)^2 := by
   rcases s with ⟨a,L⟩
   let z := volume (a,L)+j+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hbase : volume a+volume L+j+1≤ z := by dsimp [z]; simp only [volume_pair]; omega
   have hp : j*(volume a+1)≤ z*z := Nat.mul_le_mul (by omega) (by omega)
   have ha := volume_append (List.replicate j a) L
   rw [volume_replicate] at ha
   rw [repeatStep_iterate,volume_pair]
   change _≤3*z^2
   nlinarith
 
 theorem replicateList_polynomial : PolyBound (replicateList (α:=α)) := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : ℕ×α => ([] : List α))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold replicateList
   apply polynomial_congr
   exact polynomial_comp (polynomial_comp (polynomial_pair (linear_polynomial linear_fst)
     (polynomial_pair (linear_polynomial linear_snd) (linear_polynomial hn)))
       (polynomial_iterate_growth (linear_polynomial repeatStep_linear) 3 2 repeatStep_growth)) (linear_polynomial linear_snd)

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack

 theorem rangeStep_first (i : ℕ) (L : List ℕ) (j : ℕ) :
     ((fun s : ℕ×List ℕ => (s.1+1,s.1::s.2))^[j] (i,L)).1=i+j := by
   induction j with
   | zero => rfl
   | succ j ih => rw [Function.iterate_succ_apply']; dsimp only; omega
 theorem rangeStep_list_volume (i : ℕ) (L : List ℕ) (j : ℕ) :
     volume ((fun s : ℕ×List ℕ => (s.1+1,s.1::s.2))^[j] (i,L)).2≤ volume L+j*(2*i+2*j+2) := by
   induction j with
   | zero => simp
   | succ j ih =>
     rw [Function.iterate_succ_apply']
     dsimp only
     rw [volume_cons,volume_nat,rangeStep_first]
     nlinarith
 theorem rangeStep_growth (s : ℕ×List ℕ) (j : ℕ) :
     volume ((fun s : ℕ×List ℕ => (s.1+1,s.1::s.2))^[j] s)≤10*(volume s+j+1)^2 := by
   rcases s with ⟨i,L⟩
   let z := volume (i,L)+j+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hbase : i+volume L+j+1≤ z := by dsimp [z]; simp only [volume_pair,volume_nat]; omega
   have hfirst := rangeStep_first i L j
   have hlist := rangeStep_list_volume i L j
   have hp : j*(2*i+2*j+2)≤ z*(2*z+2) := Nat.mul_le_mul (by omega) (by omega)
   change volume (((fun s : ℕ×List ℕ => (s.1+1,s.1::s.2))^[j] (i,L)).1,
     ((fun s : ℕ×List ℕ => (s.1+1,s.1::s.2))^[j] (i,L)).2)≤10*z^2
   rw [volume_pair,volume_nat,hfirst]
   nlinarith
 theorem range_polynomial : PolyBound Realizer.range := by
   have hs : Linear Realizer.rangeStep := linear_pair (linear_comp linear_fst succ_linear) linear_cons
   have hi : PolyBound Realizer.rangeStep.iterate := polynomial_iterate_growth (linear_polynomial hs) 10 2 rangeStep_growth
   have hz : Linear (Realizer.zero : Realizer (fun _ : ℕ => (0 : ℕ))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   have hn : Linear (Realizer.nil : Realizer (fun _ : ℕ => ([] : List ℕ))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold Realizer.range
   apply polynomial_congr
   exact polynomial_comp (polynomial_comp (polynomial_pair (linear_polynomial linear_id)
     (linear_polynomial (linear_pair hz hn))) hi)
     (polynomial_comp (linear_polynomial linear_snd) reverse_polynomial_generic)

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack
variable {α : Type} [Coding α]

theorem tailList_linear : Linear (tailList (α:=α)) := by
   refine linear_of _ 3 (by omega) (fun L => by change volume L+2≤ _; omega) ?_
   intro L
   cases L with
   | nil => simp
   | cons a L => simp only [List.tail_cons,volume_cons]; omega
 theorem tailList_volume (L : List α) : volume L.tail≤ volume L := by
   cases L with
   | nil => rfl
   | cons a L => simp only [List.tail_cons,volume_cons]; omega

theorem dropList_polynomial : PolyBound (dropList (α:=α)) := by
   unfold dropList
   apply polynomial_congr
   exact polynomial_comp (linear_polynomial (linear_pair linear_snd linear_fst))
     (polynomial_iterate (linear_polynomial tailList_linear) 0 (fun L => by simpa only [Nat.add_zero] using tailList_volume L))

theorem countStep_fold_polynomial : PolyBound (countStep (α:=α)).fold := by
   apply polynomial_fold_bounded (linear_polynomial (linear_comp linear_snd succ_linear)) 3
   intro L k j hj
   dsimp only [Function.comp_apply]
   rw [count_fold]
   have hlen := length_volume L
   simp only [volume_nat,volume_pair,List.length_take]
   omega
 
 theorem listLength_polynomial : PolyBound (listLength (α:=α)) := by
   unfold listLength
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (linear_polynomial linear_id) (linear_polynomial (linear_constant (0 : ℕ)))) countStep_fold_polynomial

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem map_range_ofFn {α : Type} (n : ℕ) (f : ℕ → α) : (List.range n).map f=List.ofFn (fun i : Fin n => f i.val) := by
   rw [← finRange_val n,List.map_map]
   simp only [List.finRange,List.map_ofFn,Function.comp_def,id_eq]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem eqNat_polynomial : PolyBound Realizer.eqNat := by
   refine ⟨10000000001,2,by omega,?_⟩
   rintro ⟨a,b⟩
   have ht := Realizer.time_eqNat_le a b
   have hbase : a+b+1≤ volume (a,b)+1 := by simp only [volume_pair,volume_nat]; omega
   have hp := Nat.pow_le_pow_left hbase 2
   have hv := volume_bool (decide (a=b))
   have hz : 1≤(volume (a,b)+1)^2 := one_le_pow₀ (by omega)
   constructor
   · exact ht.trans ((Nat.mul_le_mul_left 10000000000 hp).trans (Nat.mul_le_mul_right _ (by omega)))
   · change volume (decide (a=b))≤ _
     omega

end EdgeSublinearMWIS.Main.RawStack

end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem headList_polynomial {α : Type} [Coding α] (a : α) : PolyBound (headList a) := by
   unfold headList
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair reverse_polynomial_generic (linear_polynomial (linear_constant a)))
     (polynomial_fold_select (linear_polynomial linear_fst) (fun _ _ => Or.inl rfl))

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem lookupList_polynomial {α : Type} [Coding α] (a : α) : PolyBound (lookupList a) :=
   polynomial_comp dropList_polynomial (headList_polynomial a)

end EdgeSublinearMWIS.Main.RawStack

end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack
variable {α β : Type} [Coding α] [Coding β]

theorem arrayPairAt_polynomial (a : α) (b : β) : PolyBound (arrayPairAt a b) := polynomial_pair
   (polynomial_comp (linear_polynomial (linear_pair (linear_comp linear_snd linear_fst) linear_fst)) (lookupList_polynomial a))
   (polynomial_comp (linear_polynomial (linear_pair (linear_comp linear_snd linear_snd) linear_fst)) (lookupList_polynomial b))

theorem arrayPairs_polynomial (a : α) (b : β) : PolyBound (arrayPairsRealizer a b) := polynomial_comp
   (polynomial_pair (polynomial_comp (polynomial_comp (linear_polynomial linear_fst) listLength_polynomial) range_polynomial)
     (linear_polynomial linear_id)) (polynomial_mapEnvironment (arrayPairAt_polynomial a b))
 theorem arrayPairs_ofFn {n : ℕ} (a : α) (b : β) (f : Fin n → α) (g : Fin n → β) :
     arrayPairs a b (List.ofFn f,List.ofFn g)=List.ofFn (fun i => (f i,g i)) := by
   simp only [arrayPairs,List.length_ofFn]
   rw [map_range_ofFn]
   congr 1
   funext i
   rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_ofFn]
   rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_ofFn]
   simp [i.isLt]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem sumWords_value (A B : List Bool) : value (sumWords A B)=value A+value B := by
   rw [sumWords,trim_value,BinaryAdder.word_value]
 theorem sumWords_length (A B : List Bool) : (sumWords A B).length≤ max A.length B.length+1 := by
   unfold sumWords
   apply trim_length_of_lt
   rw [BinaryAdder.word_value,pow_succ]
   have hA := (value_lt A).trans_le (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.le_max_left A.length B.length))
   have hB := (value_lt B).trans_le (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.le_max_right A.length B.length))
   omega
 
 theorem sumWords_polynomial : PolyBound sumWordsRealizer := polynomial_comp word_polynomial trim_polynomial

theorem fractionWidth_le_volume (s : FractionWords) : fractionWidth s≤ volume s := by
   have ha := bits_length_volume s.1
   have hb := bits_length_volume s.2
   change fractionWidth s≤ volume (s.1,s.2)
   simp only [fractionWidth,volume_pair]
   omega
 theorem fractionVolume_le_width (s : FractionWords) : volume s≤10*fractionWidth s := by
   have ha := BinaryAdder.volume_bits s.1
   have hb := BinaryAdder.volume_bits s.2
   change volume (s.1,s.2)≤10*fractionWidth s
   simp only [volume_pair,fractionWidth]
   omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem xorBits_linear : Linear BinaryAdder.xorBits := by
   unfold BinaryAdder.xorBits
   apply linear_congr
   exact linear_choose linear_not linear_id
 
 theorem oppositeSigns_polynomial : PolyBound oppositeSigns := linear_polynomial (linear_comp linear_fst xorBits_linear)
 
 theorem signedPairLess_polynomial : PolyBound signedPairLess := polynomial_comp (linear_polynomial linear_snd) BinarySubtract.less_polynomial
 
 theorem signedFirstDifference_polynomial : PolyBound signedFirstDifference := polynomial_pair
   (linear_polynomial (linear_comp linear_fst linear_fst)) (polynomial_comp (linear_polynomial linear_snd) BinarySubtract.difference_polynomial)
 
 theorem signedSecondDifference_polynomial : PolyBound signedSecondDifference := polynomial_pair
   (linear_polynomial (linear_comp linear_fst linear_snd))
   (polynomial_comp (linear_polynomial (linear_pair (linear_comp linear_snd linear_snd) (linear_comp linear_snd linear_fst))) BinarySubtract.difference_polynomial)
 
 theorem signedMixedSum_polynomial : PolyBound signedMixedSum := polynomial_comp
   (polynomial_pair signedPairLess_polynomial (linear_polynomial linear_id))
   (polynomial_choose signedSecondDifference_polynomial signedFirstDifference_polynomial)
 
 theorem signedSameSum_polynomial : PolyBound signedSameSum := polynomial_pair (linear_polynomial (linear_comp linear_fst linear_fst))
   (polynomial_comp (linear_polynomial linear_snd) sumWords_polynomial)
 
 theorem signedNumeratorSum_polynomial : PolyBound signedNumeratorSumRealizer := by
   unfold signedNumeratorSumRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair oppositeSigns_polynomial (linear_polynomial linear_id))
     (polynomial_choose signedMixedSum_polynomial signedSameSum_polynomial)

theorem signedCrossLeft_polynomial : PolyBound signedCrossLeft := polynomial_comp
   (linear_polynomial (linear_pair (linear_comp (linear_comp linear_fst linear_snd) linear_fst)
     (linear_comp (linear_comp linear_snd linear_snd) linear_snd))) multiply_polynomial
 theorem signedCrossRight_polynomial : PolyBound signedCrossRight := polynomial_comp
   (linear_polynomial (linear_pair (linear_comp (linear_comp linear_snd linear_snd) linear_fst)
     (linear_comp (linear_comp linear_fst linear_snd) linear_snd))) multiply_polynomial
 
 theorem signedCommonDen_polynomial : PolyBound signedCommonDen := polynomial_comp
   (linear_polynomial (linear_pair (linear_comp (linear_comp linear_fst linear_snd) linear_snd)
     (linear_comp (linear_comp linear_snd linear_snd) linear_snd))) multiply_polynomial

theorem signedSumNumerator_polynomial : PolyBound signedSumNumeratorRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial (linear_pair (linear_comp linear_fst linear_fst) (linear_comp linear_snd linear_fst)))
     (polynomial_pair signedCrossLeft_polynomial signedCrossRight_polynomial)) signedNumeratorSum_polynomial

theorem signedFractionAdd_polynomial : PolyBound signedFractionAddRealizer := polynomial_pair
   (polynomial_comp signedSumNumerator_polynomial (linear_polynomial linear_fst))
   (polynomial_pair (polynomial_comp signedSumNumerator_polynomial (linear_polynomial linear_snd)) signedCommonDen_polynomial)
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem signedNumeratorSum_value (s : SignedPairWords) :
     signedValue (signedNumeratorSum s).1 (signedNumeratorSum s).2=
       signedValue s.1.1 s.2.1+signedValue s.1.2 s.2.2 := by
   rcases s with ⟨⟨a,b⟩,L,R⟩
   have hless : BinarySubtract.less L R=decide (value L< value R) := by
     apply Bool.eq_iff_iff.mpr
     simpa only [decide_eq_true_eq] using BinarySubtract.less_iff L R
   cases a <;> cases b <;> by_cases h : value L< value R <;>
     simp [signedNumeratorSum,signedValue,hless,h,sumWords_value,BinarySubtract.difference_value] <;> omega
 theorem signedValue_multiply (a : Bool) (L D : List Bool) :
     signedValue a (multiply L D)=signedValue a L*(value D:ℤ) := by
   cases a <;> simp [signedValue,multiply_value] <;> ring

theorem signedSumNumerator_value (s : SignedWords×SignedWords) :
     signedValue (signedSumNumerator s).1 (signedSumNumerator s).2=
       signedValue s.1.1 s.1.2.1*(value s.2.2.2:ℤ)+signedValue s.2.1 s.2.2.1*(value s.1.2.2:ℤ) := by
   rw [signedSumNumerator,signedNumeratorSum_value,signedValue_multiply,signedValue_multiply]
 theorem signedFractionAdd_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (signedFractionAdd (a,b)).2.2 := by
   change 0< value (multiply a.2.2 b.2.2)
   rw [multiply_value]
   exact Nat.mul_pos ha hb
 theorem signedFractionAdd_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     signedFractionValue (signedFractionAdd (a,b))=signedFractionValue a+signedFractionValue b := by
   have hA : (value a.2.2:ℚ)≠0 := by exact_mod_cast ha.ne'
   have hB : (value b.2.2:ℚ)≠0 := by exact_mod_cast hb.ne'
   unfold signedFractionAdd signedFractionValue
   rw [signedSumNumerator_value,multiply_value]
   push_cast
   field_simp
   <;> ring
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem signedFractionNeg_polynomial : PolyBound signedFractionNegRealizer := linear_polynomial (linear_pair (linear_comp linear_fst linear_not) linear_snd)
 
 theorem signedProductSign_polynomial : PolyBound signedProductSign := linear_polynomial
   (linear_comp (linear_pair (linear_comp linear_fst linear_fst) (linear_comp linear_snd linear_fst)) xorBits_linear)
 
 theorem signedProductNum_polynomial : PolyBound signedProductNum := polynomial_comp
   (linear_polynomial (linear_pair (linear_comp (linear_comp linear_fst linear_snd) linear_fst)
     (linear_comp (linear_comp linear_snd linear_snd) linear_fst))) multiply_polynomial

theorem signedFractionMul_polynomial : PolyBound signedFractionMulRealizer := polynomial_pair signedProductSign_polynomial
   (polynomial_pair signedProductNum_polynomial signedCommonDen_polynomial)

theorem signedFractionDiv_polynomial : PolyBound signedFractionDivRealizer := polynomial_pair signedProductSign_polynomial
   (polynomial_pair signedCrossLeft_polynomial signedCrossRight_polynomial)
 theorem signedFractionNeg_value (s : SignedWords) : signedFractionValue (signedFractionNeg s)= -signedFractionValue s := by
   rcases s with ⟨b,N,D⟩
   cases b <;> simp [signedFractionValue,signedFractionNeg,signedValue] <;> ring
 theorem signedFractionMul_value (a b : SignedWords) : signedFractionValue (signedFractionMul (a,b))=signedFractionValue a*signedFractionValue b := by
   rcases a with ⟨sa,na,da⟩
   rcases b with ⟨sb,nb,db⟩
   cases sa <;> cases sb <;> simp [signedFractionMul,signedFractionValue,signedValue,multiply_value] <;> ring
 theorem signedFractionDiv_value (a b : SignedWords) : signedFractionValue (signedFractionDiv (a,b))=signedFractionValue a/signedFractionValue b := by
   rcases a with ⟨sa,na,da⟩
   rcases b with ⟨sb,nb,db⟩
   cases sa <;> cases sb <;> simp [signedFractionDiv,signedFractionValue,signedValue,multiply_value,
     div_eq_mul_inv,mul_inv_rev,inv_inv] <;> ring
 theorem signedFractionMul_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (signedFractionMul (a,b)).2.2 := by
   change 0< value (multiply a.2.2 b.2.2)
   rw [multiply_value]
   exact Nat.mul_pos ha hb
 theorem signedFractionDiv_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.1) :
     0< value (signedFractionDiv (a,b)).2.2 := by
   change 0< value (multiply b.2.1 a.2.2)
   rw [multiply_value]
   exact Nat.mul_pos hb ha
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem signedReduced_polynomial : PolyBound signedReducedRealizer :=
   polynomial_pair
     (polynomial_comp (polynomial_pair (linear_polynomial linear_fst)
       (polynomial_comp (polynomial_comp (linear_polynomial (linear_comp linear_snd linear_fst)) trim_polynomial)
         (linear_polynomial nonempty_linear))) (linear_polynomial linear_and))
     (polynomial_comp (linear_polynomial linear_snd) normalizeWords_polynomial)
 theorem signedReduced_canonical (s : SignedWords) (hd : 0< value s.2.2) :
     signedReduced s=(decide ((signedFractionValue s).num<0),
       (natBits (signedFractionValue s).num.natAbs,natBits (signedFractionValue s).den)) := by
   rcases s with ⟨b,N,D⟩
   have hn := normalizeWords_rat b N D hd
   dsimp only [signedReduced,signedFractionValue,Prod.fst,Prod.snd]
   exact Prod.ext (rational_sign b N D hd) (Prod.ext hn.1 hn.2)
 theorem signedReduced_denpos (s : SignedWords) (hd : 0< value s.2.2) :
     0< value (signedReduced s).2.2 := by
   rw [signedReduced_canonical s hd]
   simpa only [value_natBits] using (signedFractionValue s).den_pos
 theorem signedReduced_value (s : SignedWords) (hd : 0< value s.2.2) :
     signedFractionValue (signedReduced s)=signedFractionValue s := by
   rw [signedReduced_canonical s hd]
   let q := signedFractionValue s
   change (signedValue (decide (q.num<0)) (natBits q.num.natAbs):ℚ)/value (natBits q.den)=q
   rw [signedValue_encode,value_natBits]
   exact Rat.num_div_den q

theorem canonicalAdd_polynomial : PolyBound canonicalAddRealizer :=
   polynomial_comp signedFractionAdd_polynomial signedReduced_polynomial
 theorem canonicalAdd_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (canonicalAdd (a,b)).2.2 := signedReduced_denpos _ (signedFractionAdd_denpos a b ha hb)
 theorem canonicalAdd_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     signedFractionValue (canonicalAdd (a,b))=signedFractionValue a+signedFractionValue b := by
   rw [canonicalAdd,signedReduced_value _ (signedFractionAdd_denpos a b ha hb),signedFractionAdd_value a b ha hb]

theorem canonicalMul_polynomial : PolyBound canonicalMulRealizer :=
   polynomial_comp signedFractionMul_polynomial signedReduced_polynomial
 theorem canonicalMul_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (canonicalMul (a,b)).2.2 := signedReduced_denpos _ (signedFractionMul_denpos a b ha hb)
 theorem canonicalMul_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     signedFractionValue (canonicalMul (a,b))=signedFractionValue a*signedFractionValue b := by
   rw [canonicalMul,signedReduced_value _ (signedFractionMul_denpos a b ha hb),signedFractionMul_value]

theorem canonicalDiv_polynomial : PolyBound canonicalDivRealizer :=
   polynomial_comp signedFractionDiv_polynomial signedReduced_polynomial
 theorem canonicalDiv_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.1) :
     0< value (canonicalDiv (a,b)).2.2 := signedReduced_denpos _ (signedFractionDiv_denpos a b ha hb)
 theorem canonicalDiv_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.1) :
     signedFractionValue (canonicalDiv (a,b))=signedFractionValue a/signedFractionValue b := by
   rw [canonicalDiv,signedReduced_value _ (signedFractionDiv_denpos a b ha hb),signedFractionDiv_value]
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem signedNumeratorSum_length (s : SignedPairWords) :
     (signedNumeratorSum s).2.length ≤ max s.2.1.length s.2.2.length+1 := by
   unfold signedNumeratorSum
   split_ifs
   · exact (BinarySubtract.difference_length _ _).trans (by omega)
   · exact (BinarySubtract.difference_length _ _).trans (by omega)
   · exact sumWords_length _ _

 theorem signedAdd_width (a b : SignedWords) :
     fractionWidth (signedFractionAdd (a,b)).2 ≤ fractionWidth a.2+fractionWidth b.2 := by
   have hn := signedNumeratorSum_length
     ((a.1,b.1),(multiply a.2.1 b.2.2,multiply b.2.1 a.2.2))
   have h1 := multiply_length a.2.1 b.2.2
   have h2 := multiply_length b.2.1 a.2.2
   have hd := multiply_length a.2.2 b.2.2
   dsimp only [fractionWidth,signedFractionAdd,signedSumNumerator]
   dsimp only [Prod.fst,Prod.snd] at hn
   omega

 theorem normalizeWords_width (a : FractionWords) :
     fractionWidth (normalizeWords a.1 a.2)≤ fractionWidth a := by
   have h1 := (divide_lengths a.1 (BinaryGcd.gcd a.1 a.2)).1
   have h2 := (divide_lengths a.2 (BinaryGcd.gcd a.1 a.2)).1
   dsimp only [normalizeWords,fractionWidth]
   omega

 theorem canonicalAdd_width (a b : SignedWords) :
     fractionWidth (canonicalAdd (a,b)).2≤ fractionWidth a.2+fractionWidth b.2 := by
   exact (normalizeWords_width (signedFractionAdd (a,b)).2).trans (signedAdd_width a b)

 theorem signedWidth_volume (a : SignedWords) : fractionWidth a.2≤ volume a := by
   have h := fractionWidth_le_volume a.2
   have h1 := volume_bool a.1
   have hp : volume a=volume a.1+volume a.2+1 := by cases a; exact volume_pair _ _
   omega

 theorem signedVolume_width (a : SignedWords) : volume a≤14*fractionWidth a.2 := by
   have h := fractionVolume_le_width a.2
   have h1 := volume_bool a.1
   have hp : volume a=volume a.1+volume a.2+1 := by cases a; exact volume_pair _ _
   have hw : 1≤ fractionWidth a.2 := by simp [fractionWidth]
   omega

 theorem canonicalAdd_fold_width (xs : List SignedWords) (s : SignedWords) :
     fractionWidth (xs.foldl (fun s a => canonicalAdd (a,s)) s).2≤
       fractionWidth s.2+(xs.map (fun a => fractionWidth a.2)).sum := by
   induction xs generalizing s with
   | nil => simp
   | cons a xs ih =>
     rw [List.foldl_cons]
     have hh := ih (canonicalAdd (a,s))
     have ha := canonicalAdd_width a s
     simp only [List.map_cons,List.sum_cons]
     omega

 theorem signedWidths_sum (xs : List SignedWords) :
     (xs.map (fun a => fractionWidth a.2)).sum≤ volume xs := by
   induction xs with
   | nil => simp
   | cons a xs ih =>
     simp only [List.map_cons,List.sum_cons,volume_cons]
     have hh := signedWidth_volume a
     omega

 theorem canonicalAdd_fold_polynomial : PolyBound canonicalAddRealizer.fold := by
   apply polynomial_fold_bounded canonicalAdd_polynomial 14
   intro xs s j hj
   have hv := signedVolume_width ((xs.take j).foldl (fun s a => canonicalAdd (a,s)) s)
   have hw := canonicalAdd_fold_width (xs.take j) s
   have hs := signedWidth_volume s
   have hx := signedWidths_sum (xs.take j)
   have ht := take_volume_le xs j
   simp only [volume_pair]
   nlinarith

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem vectorPairAt_polynomial : PolyBound vectorPairAt :=
   polynomial_pair
     (polynomial_comp (linear_polynomial (linear_pair (linear_comp linear_snd linear_fst) linear_fst)) (lookupList_polynomial signedZero))
     (polynomial_comp (linear_polynomial (linear_pair (linear_comp linear_snd linear_snd) linear_fst)) (lookupList_polynomial signedZero))

theorem vectorPairs_polynomial : PolyBound vectorPairsRealizer :=
   polynomial_comp (polynomial_pair
     (polynomial_comp (polynomial_comp (linear_polynomial linear_fst) listLength_polynomial) range_polynomial)
     (linear_polynomial linear_id)) (polynomial_mapEnvironment vectorPairAt_polynomial)

theorem vectorProducts_polynomial : PolyBound vectorProductsRealizer :=
   polynomial_comp vectorPairs_polynomial (polynomial_mapList canonicalMul_polynomial)

theorem signedSum_polynomial : PolyBound signedSumRealizer :=
   polynomial_comp (linear_polynomial (linear_pair linear_id (linear_constant signedZero))) canonicalAdd_fold_polynomial

theorem signedDot_polynomial : PolyBound signedDotRealizer :=
   polynomial_comp vectorProducts_polynomial signedSum_polynomial

 theorem zero_denpos : 0< value signedZero.2.2 := by decide
 theorem zero_value : signedFractionValue signedZero=0 := by
   norm_num [signedFractionValue,signedZero,signedValue,value]

 theorem signed_fold_sum (xs : SignedVector) (s : SignedWords)
     (hx : ∀ a∈xs,0< value a.2.2) (hs : 0< value s.2.2) :
     0< value (xs.foldl (fun a b => canonicalAdd (b,a)) s).2.2 ∧
     signedFractionValue (xs.foldl (fun a b => canonicalAdd (b,a)) s)=
       signedFractionValue s+(xs.map signedFractionValue).sum := by
   induction xs generalizing s with
   | nil => simpa using hs
   | cons a xs ih =>
     have ha := hx a (by simp)
     have hh := ih (canonicalAdd (a,s)) (fun b hb => hx b (by simp [hb])) (canonicalAdd_denpos a s ha hs)
     rw [List.foldl_cons]
     constructor
     · exact hh.1
     · rw [hh.2,canonicalAdd_value a s ha hs]
       simp only [List.map_cons,List.sum_cons]
       ring

 theorem vectorPairs_ofFn {n : ℕ} (a b : Fin n → SignedWords) :
     vectorPairs (List.ofFn a,List.ofFn b)=List.ofFn (fun i => (a i,b i)) := by
   apply List.ext_getElem
   · simp [vectorPairs]
   · intro j hj hk
     have hjn : j< n := by simpa using hk
     simp only [vectorPairs,List.getElem_map,List.getElem_range]
     rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem (by simpa using hjn)]
     rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem (by simpa using hjn)]
     simp

 theorem signedDot_ofFn {n : ℕ} (a b : Fin n → SignedWords)
     (ha : ∀ i,0< value (a i).2.2) (hb : ∀ i,0< value (b i).2.2) :
     0< value (signedDot (List.ofFn a,List.ofFn b)).2.2 ∧
     signedFractionValue (signedDot (List.ofFn a,List.ofFn b))=
       ∑ i, signedFractionValue (a i)*signedFractionValue (b i) := by
   have he : vectorProducts (List.ofFn a,List.ofFn b)=List.ofFn (fun i => canonicalMul (a i,b i)) := by
     rw [vectorProducts,vectorPairs_ofFn,List.map_ofFn]
     rfl
   have hd : ∀ q∈vectorProducts (List.ofFn a,List.ofFn b),0< value q.2.2 := by
     rw [he]
     intro q hq
     obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
     exact canonicalMul_denpos _ _ (ha i) (hb i)
   have hh := signed_fold_sum (vectorProducts (List.ofFn a,List.ofFn b)) signedZero hd zero_denpos
   refine ⟨hh.1,?_⟩
   rw [signedDot,signedSum,hh.2,zero_value,zero_add,he,List.map_ofFn,List.sum_ofFn]
   apply Finset.sum_congr rfl
   intro i hi
   exact canonicalMul_value (a i) (b i) (ha i) (hb i)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem canonicalSub_polynomial : PolyBound canonicalSubRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial linear_fst)
     (polynomial_comp (linear_polynomial linear_snd) signedFractionNeg_polynomial)) canonicalAdd_polynomial
 theorem canonicalSub_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (canonicalSub (a,b)).2.2 := canonicalAdd_denpos a _ ha hb
 theorem canonicalSub_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     signedFractionValue (canonicalSub (a,b))=signedFractionValue a-signedFractionValue b := by
   change signedFractionValue (canonicalAdd (a,signedFractionNeg b))=_
   rw [canonicalAdd_value a (signedFractionNeg b) ha hb,signedFractionNeg_value,sub_eq_add_neg]

theorem vectorAdd_polynomial : PolyBound vectorAddRealizer :=
   polynomial_comp vectorPairs_polynomial (polynomial_mapList canonicalAdd_polynomial)

theorem vectorSub_polynomial : PolyBound vectorSubRealizer :=
   polynomial_comp vectorPairs_polynomial (polynomial_mapList canonicalSub_polynomial)

theorem vectorScale_polynomial : PolyBound vectorScaleRealizer := polynomial_mapEnvironment canonicalMul_polynomial

theorem vectorSub_ofFn {n : ℕ} (a b : Fin n → SignedWords) :
     vectorSub (List.ofFn a,List.ofFn b)=List.ofFn (fun i => canonicalSub (a i,b i)) := by
   rw [vectorSub,vectorPairs_ofFn,List.map_ofFn]
   rfl
 theorem vectorAdd_ofFn {n : ℕ} (a b : Fin n → SignedWords) :
     vectorAdd (List.ofFn a,List.ofFn b)=List.ofFn (fun i => canonicalAdd (a i,b i)) := by
   rw [vectorAdd,vectorPairs_ofFn,List.map_ofFn]
   rfl
 theorem vectorScale_ofFn {n : ℕ} (a : Fin n → SignedWords) (b : SignedWords) :
     vectorScale (List.ofFn a,b)=List.ofFn (fun i => canonicalMul (a i,b)) := by
   rw [vectorScale,List.map_ofFn]
   rfl

theorem signed_num_positive_of_nonzero (s : SignedWords) (h : signedFractionValue s≠0) : 0< value s.2.1 := by
   by_contra hn
   have hz : value s.2.1=0 := by omega
   apply h
   cases hb : s.1 <;> simp [signedFractionValue,signedValue,hb,hz]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

theorem represents_dot {n : ℕ} {A B : SignedVector} {v w : Vec n}
     (hA : RepresentsVector A v) (hB : RepresentsVector B w) :
     0< value (signedDot (A,B)).2.2 ∧
       (signedFractionValue (signedDot (A,B)):ℝ)=inner ℝ v w := by
   obtain ⟨a,rfl,ha,hv⟩ := hA
   obtain ⟨b,rfl,hb,hw⟩ := hB
   have hh := signedDot_ofFn a b ha hb
   refine ⟨hh.1,?_⟩
   rw [hh.2]
   simp only [Rat.cast_sum,Rat.cast_mul,hv,hw,PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
   apply Finset.sum_congr rfl
   intro i hi
   ring

 theorem represents_sub {n : ℕ} {A B : SignedVector} {v w : Vec n}
     (hA : RepresentsVector A v) (hB : RepresentsVector B w) :
     RepresentsVector (vectorSub (A,B)) (v-w) := by
   obtain ⟨a,rfl,ha,hv⟩ := hA
   obtain ⟨b,rfl,hb,hw⟩ := hB
   refine ⟨fun i => canonicalSub (a i,b i),vectorSub_ofFn a b,?_,?_⟩
   · intro i
     exact canonicalSub_denpos _ _ (ha i) (hb i)
   · intro i
     rw [canonicalSub_value _ _ (ha i) (hb i),Rat.cast_sub,hv,hw]
     rfl

 theorem represents_scale {n : ℕ} {A : SignedVector} {v : Vec n}
     (hA : RepresentsVector A v) (s : SignedWords) (hs : 0< value s.2.2) :
     RepresentsVector (vectorScale (A,s)) ((signedFractionValue s:ℝ) • v) := by
   obtain ⟨a,rfl,ha,hv⟩ := hA
   refine ⟨fun i => canonicalMul (a i,s),vectorScale_ofFn a s,?_,?_⟩
   · intro i
     exact canonicalMul_denpos _ _ (ha i) hs
   · intro i
     rw [canonicalMul_value _ _ (ha i) hs,Rat.cast_mul,hv]
     simp only [PiLp.smul_apply,smul_eq_mul]
     ring

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem floorDivision_polynomial : PolyBound floorDivisionRealizer := polynomial_comp (linear_polynomial linear_snd) divide_polynomial

theorem floorRoundUp_polynomial : PolyBound floorRoundUpRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial linear_fst)
     (polynomial_comp (polynomial_comp (polynomial_comp floorDivision_polynomial (linear_polynomial linear_snd)) trim_polynomial) (linear_polynomial nonempty_linear)))
   (linear_polynomial linear_and)

theorem floorIncrement_polynomial : PolyBound floorIncrementRealizer := polynomial_comp
   (polynomial_pair floorRoundUp_polynomial (linear_polynomial linear_id))
   (polynomial_choose (linear_polynomial (linear_constant [true])) (linear_polynomial (linear_constant ([]:List Bool))))

theorem floorMagnitude_polynomial : PolyBound floorMagnitudeRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp floorDivision_polynomial (linear_polynomial linear_fst)) floorIncrement_polynomial) sumWords_polynomial

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

 theorem trim_empty_iff_zero (A : List Bool) : (trim A).isEmpty=true ↔ value A=0 := by
   constructor
   · intro h
     have he : trim A=[] := List.isEmpty_iff.mp h
     have hv := trim_value A
     rw [he] at hv
     simpa only [value] using hv.symm
   · intro h
     by_contra hn
     have hne : trim A≠[] := by intro he; simp [he] at hn
     have hp := BinaryGcd.value_positive (trim A) (trim_idem A) hne
     rw [trim_value,h] at hp
     omega

 theorem floorRoundUp_iff (s : SignedWords) (hd : 0< value s.2.2) :
     floorRoundUp s=true ↔ s.1=true ∧ value s.2.1%value s.2.2≠0 := by
   simp only [floorRoundUp,Bool.and_eq_true,Bool.not_eq_true']
   have he : (trim (floorDivision s).2).isEmpty=false ↔ value s.2.1%value s.2.2≠0 := by
     rw [Bool.eq_false_iff]
     have hz : (trim (floorDivision s).2).isEmpty=true ↔ value s.2.1%value s.2.2=0 := by
       simpa only [floorDivision,(divide_value _ _ hd).2] using trim_empty_iff_zero (floorDivision s).2
     exact not_congr hz
   rw [he]

 theorem floorMagnitude_value (s : SignedWords) (hd : 0< value s.2.2) :
     value (floorMagnitude s)=value s.2.1/value s.2.2+
       if s.1=true ∧ value s.2.1%value s.2.2≠0 then 1 else 0 := by
   rw [floorMagnitude,sumWords_value,floorDivision,(divide_value _ _ hd).1]
   dsimp only [floorIncrement]
   by_cases h : floorRoundUp s=true
   · rw [if_pos h,if_pos ((floorRoundUp_iff s hd).mp h)]
     simp [value]
   · rw [if_neg h,if_neg (by intro hh; exact h ((floorRoundUp_iff s hd).mpr hh))]
     simp [value]

 theorem floor_nat_fraction (a d : ℕ) (_hd : 0< d) :
     Int.floor ((a:ℚ)/d)=(a/d:ℕ) := by
   rw [Rat.floor_natCast_div_natCast]
   rfl

 theorem floor_neg_nat_fraction (a d : ℕ) (hd : 0< d) :
     Int.floor (-(a:ℚ)/d)= -((a/d+(if a%d≠0 then 1 else 0):ℕ):ℤ) := by
   have hdZ : (0:ℤ)< d := by exact_mod_cast hd
   have hdiv : ((d:ℤ)∣(a:ℤ)) ↔ a%d=0 := by
     rw [Int.natCast_dvd_natCast,Nat.dvd_iff_mod_eq_zero]
   rw [←Int.cast_natCast a,←Int.cast_neg,Rat.floor_intCast_div_natCast,Int.neg_ediv]
   rw [Int.sign_eq_one_of_pos hdZ]
   by_cases he : a%d=0
   · simp only [hdiv,he,if_true,not_true_eq_false,if_false,Nat.add_zero,sub_zero]
     rfl
   · simp only [hdiv,he,if_false,not_false_eq_true,if_true,Nat.cast_add,Nat.cast_one]
     rw [Int.natCast_ediv]
     simp only [if_pos he,Nat.cast_one]
     ring

theorem signedFloorWords_correct (s : SignedWords) (hd : 0< value s.2.2) :
     signedFractionValue (signedFloorWords s)=(Int.floor (signedFractionValue s):ℚ) := by
   rcases s with ⟨b,N,D⟩
   rw [signedFloorWords,signedFractionValue]
   simp only [value,Bool.toNat_true,Nat.mul_zero,Nat.add_zero,Int.cast_one,div_one]
   cases b
   · rw [signedValue,floorMagnitude_value _ hd]
     simp only [Bool.false_eq_true,false_and,if_false,Nat.add_zero,signedFractionValue,signedValue,Int.cast_natCast]
     rw [floor_nat_fraction _ _ hd]
     simp only [Nat.cast_one,div_one]
     simp only [Int.cast_natCast]
   · rw [signedValue,floorMagnitude_value _ hd]
     simp only [if_true,true_and,signedFractionValue,signedValue,Int.cast_natCast,Int.cast_neg]
     rw [floor_neg_nat_fraction _ _ hd]
     simp only [Int.cast_neg,Int.cast_natCast,Nat.cast_one,div_one]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.IntegerRoot
 
 theorem step_square (root rem digit : ℕ) :
     (step root rem digit).1^2+(step root rem digit).2=4*(root^2+rem)+digit := by
   dsimp only [step]
   split_ifs with h
   · simp only
     ring
   · have hh : 4*root+1≤4*rem+digit := by omega
     have hs := Nat.sub_add_cancel hh
     simp only
     nlinarith
 theorem step_remainder (root rem digit : ℕ) (hr : rem≤2*root) (hd : digit≤3) :
     (step root rem digit).2≤2*(step root rem digit).1 := by
   dsimp only [step]
   split_ifs with h
   · simp only
     omega
   · simp only
     omega
 theorem square_characterization (N root rem : ℕ) (hN : N=root^2+rem) (hr : rem≤2*root) : Nat.sqrt N=root := by
   apply le_antisymm
   · apply Nat.le_of_lt_succ
     apply Nat.sqrt_lt.mpr
     nlinarith
   · apply Nat.le_sqrt.mpr
     nlinarith
end EdgeSublinearMWIS.Main.IntegerRoot
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem difference_canonical (A B : List Bool) : trim (BinarySubtract.difference A B)=BinarySubtract.difference A B := by
   unfold BinarySubtract.difference
   split_ifs <;> simp only [trim,trim_idem]
 theorem difference_length_le (A B : List Bool) : (BinarySubtract.difference A B).length≤ A.length := by
   have hv : value (BinarySubtract.difference A B)<2^A.length :=
     (by rw [BinarySubtract.difference_value]; exact (Nat.sub_le _ _).trans_lt (value_lt A))
   have hh := trim_length_of_lt _ _ hv
   rwa [difference_canonical] at hh

theorem rootNextRemainder_linear : Linear rootNextRemainderRealizer := linear_comp
   (linear_pair (linear_comp linear_fst linear_fst) (linear_comp (linear_pair (linear_comp linear_fst linear_snd) (linear_comp linear_snd linear_snd)) linear_cons)) linear_cons
 theorem rootTrial_linear : Linear rootTrialRealizer := linear_comp
   (linear_pair (linear_constant true) (linear_comp (linear_pair (linear_constant false) (linear_comp linear_snd linear_fst)) linear_cons)) linear_cons

theorem rootTakeBit_polynomial : PolyBound rootTakeBitRealizer := polynomial_comp
   (polynomial_comp (linear_polynomial (linear_pair rootNextRemainder_linear rootTrial_linear)) BinarySubtract.less_polynomial) (linear_polynomial linear_not)
 
 theorem rootDifference_polynomial : PolyBound rootDifferenceRealizer := polynomial_comp
   (linear_polynomial (linear_pair rootNextRemainder_linear rootTrial_linear)) BinarySubtract.difference_polynomial

theorem rootWordStep_polynomial : PolyBound rootWordStepRealizer := polynomial_pair
   (polynomial_comp (polynomial_pair rootTakeBit_polynomial (linear_polynomial (linear_comp linear_snd linear_fst))) (linear_polynomial linear_cons))
   (polynomial_comp (polynomial_pair rootTakeBit_polynomial (linear_polynomial linear_id))
     (polynomial_choose rootDifference_polynomial (linear_polynomial rootNextRemainder_linear)))
 theorem rootWordStep_length (s : RootStepWords) :
     (rootWordStep s).1.length+(rootWordStep s).2.length≤ s.2.1.length+s.2.2.length+3 := by
   have hh := difference_length_le (rootNextRemainder s) (rootTrial s)
   unfold rootWordStep
   split_ifs <;> simp only [List.length_cons,rootNextRemainder] at hh ⊢ <;> omega
 theorem rootWordStep_values (s : RootStepWords) :
     (value (rootWordStep s).1,value (rootWordStep s).2)=
       IntegerRoot.step (value s.2.1) (value s.2.2) (s.1.1.toNat+2*s.1.2.toNat) := by
   have hnext : value (rootNextRemainder s)=4*value s.2.2+(s.1.1.toNat+2*s.1.2.toNat) := by simp only [rootNextRemainder,value];ring
   have htrial : value (rootTrial s)=4*value s.2.1+1 := by simp only [rootTrial,value,Bool.toNat_true,Bool.toNat_false];ring
   have hless : BinarySubtract.less (rootNextRemainder s) (rootTrial s)=
       decide (4*value s.2.2+(s.1.1.toNat+2*s.1.2.toNat)<4*value s.2.1+1) := by
     apply Bool.eq_iff_iff.mpr
     simpa only [decide_eq_true_eq,hnext,htrial] using BinarySubtract.less_iff (rootNextRemainder s) (rootTrial s)
   by_cases h : 4*value s.2.2+(s.1.1.toNat+2*s.1.2.toNat)<4*value s.2.1+1
   · simp only [rootWordStep,rootTakeBit,hless,h,decide_true,Bool.not_true,if_false,value,Bool.toNat_false,Nat.zero_add,IntegerRoot.step]
     simp only [h,if_true,hnext,Bool.false_eq_true,if_false]
   · simp only [rootWordStep,rootTakeBit,hless,h,decide_false,Bool.not_false,if_true,value,Bool.toNat_true,IntegerRoot.step]
     simp only [h,if_false,BinarySubtract.difference_value,hnext,htrial]
     congr 1
     omega
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem quarterFull_linear : Linear quarterFull := linear_pair (linear_constant false)
   (linear_pair (linear_constant false) (linear_comp (linear_pair
     (linear_pair (linear_comp (linear_comp linear_snd linear_snd) linear_fst) linear_fst)
     (linear_comp (linear_comp linear_snd linear_snd) linear_snd)) linear_cons))
 theorem quarterHalf_linear : Linear quarterHalf := linear_pair (linear_constant true)
   (linear_pair linear_fst (linear_comp (linear_comp linear_snd linear_snd) linear_snd))
 
 theorem quarterStep_linear : Linear quarterStepRealizer := by
   unfold quarterStepRealizer
   apply linear_congr
   exact linear_comp (linear_pair (linear_comp linear_snd linear_fst) linear_id) (linear_choose quarterFull_linear quarterHalf_linear)
 theorem quarterStep_volume (s : Bool×QuarterState) : volume (quarterStep s)≤ volume s.2+12 := by
   rcases s with ⟨b,w,c,acc⟩
   cases b <;> cases w <;> cases c <;> simp [quarterStep,volume_pair,volume_cons] <;> omega
 theorem quarterFold_volume (L : List Bool) (s : QuarterState) :
     volume (L.foldl (fun s b => quarterStep (b,s)) s)≤ volume s+12*L.length := by
   induction L generalizing s with
   | nil => simp
   | cons b L ih =>
     rw [List.foldl_cons]
     have hi := ih (quarterStep (b,s))
     have hs := quarterStep_volume (b,s)
     change volume (quarterStep (b,s))≤ volume s+12 at hs
     simp only [List.length_cons]
     omega
 theorem quarterFold_polynomial : PolyBound quarterStepRealizer.fold := by
   apply polynomial_fold_bounded (linear_polynomial quarterStep_linear) 13
   intro L s j hj
   have hh := quarterFold_volume (L.take j) s
   have hl := length_volume L
   simp only [List.length_take] at hh
   simp only [volume_pair]
   omega

theorem quarterFinish_linear : Linear quarterFinishRealizer := by
   unfold quarterFinishRealizer
   apply linear_congr
   exact linear_comp (linear_pair linear_fst linear_id)
     (linear_choose (linear_comp (linear_pair (linear_pair (linear_comp linear_snd linear_fst) (linear_constant false))
       (linear_comp linear_snd linear_snd)) linear_cons) (linear_comp linear_snd linear_snd))

theorem quarterPairs_polynomial : PolyBound quarterPairsRealizer := polynomial_comp
   (polynomial_comp (linear_polynomial (linear_pair linear_id (linear_constant (false,(false,([] : List (Bool×Bool))))))) quarterFold_polynomial)
   (linear_polynomial quarterFinish_linear)
 
 theorem quarterPairs_acc (L : List Bool) (acc : List (Bool×Bool)) :
     quarterFinish (L.foldl (fun s b => quarterStep (b,s)) (false,(false,acc)))=(quarterLittle L).reverse++acc := by
   induction L using List.twoStepInduction generalizing acc with
   | nil => rfl
   | singleton b => rfl
   | cons_cons b c L ih ih2 =>
     simp only [List.foldl_cons,quarterStep,Bool.false_eq_true,if_false,if_true]
     change quarterFinish (L.foldl (fun s b => quarterStep (b,s)) (false,(false,(b,c)::acc)))=_
     rw [ih]
     simp only [quarterLittle,List.reverse_cons,List.append_assoc,List.singleton_append]
 theorem quarterPairs_eq (L : List Bool) : quarterPairs L=(quarterLittle L).reverse := by
   simpa only [quarterPairs,List.append_nil] using quarterPairs_acc L []
 
 theorem quarterValue_little (L : List Bool) : quarterValue (quarterLittle L)=value L := by
   induction L using List.twoStepInduction with
   | nil => rfl
   | singleton b => simp [quarterLittle,quarterValue,value]
   | cons_cons b c L ih ih2 => simp only [quarterLittle,quarterValue,ih,value];ring
 theorem quarterValue_fold (L : List (Bool×Bool)) :
     L.reverse.foldl (fun N d => 4*N+(d.1.toNat+2*d.2.toNat)) 0=quarterValue L := by
   induction L with
   | nil => rfl
   | cons d L ih =>
     rw [List.reverse_cons,List.foldl_append,ih]
     simp only [List.foldl_cons,List.foldl_nil,quarterValue]
     ring
 theorem quarterPairs_value (L : List Bool) :
     (quarterPairs L).foldl (fun N d => 4*N+(d.1.toNat+2*d.2.toNat)) 0=value L := by
   rw [quarterPairs_eq,quarterValue_fold,quarterValue_little]
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem rootWordFold_length (L : List (Bool×Bool)) (s : RootWords) :
     (rootWordFold L s).1.length+(rootWordFold L s).2.length≤ s.1.length+s.2.length+3*L.length := by
   induction L generalizing s with
   | nil => simp [rootWordFold]
   | cons d L ih =>
     change (rootWordFold L (rootWordStep (d,s))).1.length+(rootWordFold L (rootWordStep (d,s))).2.length≤ _
     have hi := ih (rootWordStep (d,s))
     have hs := rootWordStep_length (d,s)
     change (rootWordStep (d,s)).1.length+(rootWordStep (d,s)).2.length≤ s.1.length+s.2.length+3 at hs
     simp only [List.length_cons]
     omega
 theorem rootWordFold_polynomial : PolyBound rootWordStepRealizer.fold := by
   apply polynomial_fold_bounded rootWordStep_polynomial 20
   intro L s j hj
   let t := rootWordFold (L.take j) s
   have hlen := rootWordFold_length (L.take j) s
   change t.1.length+t.2.length≤ s.1.length+s.2.length+3*(L.take j).length at hlen
   have ht1 := BinaryAdder.volume_bits t.1
   have ht2 := BinaryAdder.volume_bits t.2
   have htv : volume t=volume t.1+volume t.2+1 := by cases t;exact volume_pair _ _
   have hs1 := bits_length_volume s.1
   have hs2 := bits_length_volume s.2
   have hsv : volume s=volume s.1+volume s.2+1 := by cases s;exact volume_pair _ _
   have hL := length_volume L
   change volume t≤20*(volume (L,s)+1)
   simp only [volume_pair,List.length_take] at hlen ⊢
   omega
 
 theorem rootWordFold_values (L : List (Bool×Bool)) (s : RootWords) :
     (value (rootWordFold L s).1,value (rootWordFold L s).2)=L.foldl rootNatStep (value s.1,value s.2) := by
   induction L generalizing s with
   | nil => rfl
   | cons d L ih =>
     change (value (rootWordFold L (rootWordStep (d,s))).1,value (rootWordFold L (rootWordStep (d,s))).2)=_
     rw [ih,rootWordStep_values]
     rfl
 theorem rootNatFold_square (L : List (Bool×Bool)) (s : ℕ×ℕ) :
     (L.foldl rootNatStep s).1^2+(L.foldl rootNatStep s).2=
       L.foldl (fun N d => 4*N+(d.1.toNat+2*d.2.toNat)) (s.1^2+s.2) := by
   induction L generalizing s with
   | nil => rfl
   | cons d L ih =>
     rw [List.foldl_cons,ih,List.foldl_cons]
     unfold rootNatStep
     rw [IntegerRoot.step_square]
 theorem rootNatFold_remainder (L : List (Bool×Bool)) (s : ℕ×ℕ) (hs : s.2≤2*s.1) :
     (L.foldl rootNatStep s).2≤2*(L.foldl rootNatStep s).1 := by
   induction L generalizing s with
   | nil => exact hs
   | cons d L ih =>
     rw [List.foldl_cons]
     apply ih
     have hd : d.1.toNat+2*d.2.toNat≤3 := by rcases d with ⟨a,b⟩;cases a <;> cases b <;> decide
     exact IntegerRoot.step_remainder s.1 s.2 _ hs hd
 theorem rootFold_sqrt (L : List Bool) :
     value (rootWordFold (quarterPairs L) ([],[])).1=Nat.sqrt (value L) := by
   let s := (quarterPairs L).foldl rootNatStep (0,0)
   have hv := rootWordFold_values (quarterPairs L) ([],[])
   change (value (rootWordFold (quarterPairs L) ([],[])).1,value (rootWordFold (quarterPairs L) ([],[])).2)=s at hv
   have hs := rootNatFold_square (quarterPairs L) (0,0)
   change s.1^2+s.2=(quarterPairs L).foldl (fun N d => 4*N+(d.1.toNat+2*d.2.toNat)) (0^2+0) at hs
   simp only [zero_pow (by decide : 2≠0),Nat.zero_add,quarterPairs_value] at hs
   have hr := rootNatFold_remainder (quarterPairs L) (0,0) (by omega)
   have hroot := IntegerRoot.square_characterization (value L) s.1 s.2 hs.symm hr
   have hh := congrArg Prod.fst hv
   exact hh.trans hroot.symm

theorem integerRootWord_polynomial : PolyBound integerRootWordRealizer := polynomial_comp
   (polynomial_comp (polynomial_comp (polynomial_pair quarterPairs_polynomial (linear_polynomial (linear_constant (([] : List Bool),([] : List Bool)))))
     rootWordFold_polynomial) (linear_polynomial linear_fst)) trim_polynomial
 theorem integerRootWord_correct (L : List Bool) : integerRootWord L=natBits (Nat.sqrt (value L)) := by
   rw [integerRootWord,trim_eq_natBits,rootFold_sqrt]
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem dyadicZeros_polynomial : PolyBound dyadicZeros := polynomial_comp
   (linear_polynomial (linear_pair linear_snd (linear_constant false))) replicateList_polynomial
 
 theorem dyadicNumerator_polynomial : PolyBound dyadicNumerator := polynomial_comp
   (polynomial_pair dyadicZeros_polynomial (linear_polynomial (linear_comp (linear_comp linear_fst linear_snd) linear_fst))) appendBits_polynomial

theorem dyadicDenominator_polynomial : PolyBound dyadicDenominator := polynomial_comp
   (polynomial_pair dyadicZeros_polynomial (linear_polynomial (linear_constant [true]))) appendBits_polynomial

theorem zeroPrefix_value (p : ℕ) (A : List Bool) : value (List.replicate p false++A)=2^p*value A := by
   induction p with
   | zero => simp
   | succ p ih =>
     simp only [List.replicate_succ,List.cons_append,value,Bool.toNat_false,Nat.zero_add,ih,pow_succ]
     ring

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem rootDoubleInput_polynomial : PolyBound rootDoubleInputRealizer := polynomial_pair
   (linear_polynomial (linear_pair (linear_constant false) linear_fst))
   (polynomial_comp (linear_polynomial (linear_pair linear_snd linear_snd)) BinaryGcd.nat_add_polynomial)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem powerTwoWord_polynomial : PolyBound powerTwoWordRealizer :=
   polynomial_comp (polynomial_pair (polynomial_comp (linear_polynomial
     (linear_pair linear_id (linear_constant false))) replicateList_polynomial)
       (linear_polynomial (linear_constant [true]))) appendBits_polynomial
 theorem powerTwoWord_value (k : ℕ) : value (powerTwoWord k)=2^k := by
   induction k with
   | zero => simp [powerTwoWord,value]
   | succ k ih =>
     have he : powerTwoWord (k+1)=false::powerTwoWord k := by simp only [powerTwoWord,List.replicate_succ,List.cons_append]
     rw [he,value,Bool.toNat_false,zero_add,ih,pow_succ]
     omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem upperRootInput_polynomial : PolyBound upperRootInputRealizer := polynomial_pair
   (linear_polynomial (linear_constant true)) (polynomial_pair
     (polynomial_comp rootDoubleInput_polynomial dyadicNumerator_polynomial)
     (linear_polynomial (linear_comp linear_fst linear_snd)))

theorem upperRootInteger_polynomial : PolyBound upperRootIntegerRealizer :=
   polynomial_comp (polynomial_comp upperRootInput_polynomial floorMagnitude_polynomial) integerRootWord_polynomial

theorem upperRootSumInput_polynomial : PolyBound upperRootSumInputRealizer :=
   polynomial_pair upperRootInteger_polynomial (linear_polynomial (linear_constant [true]))

theorem upperRootMagnitude_polynomial : PolyBound upperRootMagnitudeRealizer :=
   polynomial_comp upperRootSumInput_polynomial sumWords_polynomial

theorem sqrtUpperWords_polynomial : PolyBound sqrtUpperWordsRealizer := polynomial_pair
   (linear_polynomial (linear_constant false)) (polynomial_pair upperRootMagnitude_polynomial
     (polynomial_comp (linear_polynomial linear_snd) powerTwoWord_polynomial))

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem scaledFloorInput_polynomial : PolyBound scaledFloorInputRealizer := polynomial_pair
   (linear_polynomial (linear_comp linear_fst linear_fst))
   (polynomial_pair dyadicNumerator_polynomial (linear_polynomial (linear_comp (linear_comp linear_fst linear_snd) linear_snd)))

theorem signedFloorDyadic_polynomial : PolyBound signedFloorDyadicRealizer := polynomial_pair
   (linear_polynomial (linear_comp linear_fst linear_fst))
   (polynomial_pair (polynomial_comp scaledFloorInput_polynomial floorMagnitude_polynomial) dyadicDenominator_polynomial)
 theorem scaledFloorInput_value (s : SignedWords) (p : ℕ) :
     signedFractionValue (scaledFloorInput (s,p))=signedFractionValue s*(2:ℚ)^p := by
   rcases s with ⟨b,N,D⟩
   cases b <;> simp [scaledFloorInput,signedFractionValue,signedValue,zeroPrefix_value] <;> ring
 theorem signedFloorDyadic_correct (s : SignedWords) (p : ℕ) (hd : 0< value s.2.2) :
     0< value (signedFloorDyadic (s,p)).2.2 ∧
       signedFractionValue (signedFloorDyadic (s,p))=
         GLS.RationalRounding.roundDown (signedFractionValue s) (2^p) := by
   have hd' : 0< value (scaledFloorInput (s,p)).2.2 := hd
   have h := signedFloorWords_correct (scaledFloorInput (s,p)) hd'
   rw [scaledFloorInput_value] at h
   have he : signedFractionValue (signedFloorDyadic (s,p))=
       signedFractionValue (signedFloorWords (scaledFloorInput (s,p)))/(2:ℚ)^p := by
     simp only [signedFractionValue,signedFloorDyadic,signedFloorWords,scaledFloorInput,zeroPrefix_value]
     have hone : value [true]=1 := by decide
     rw [hone,Nat.mul_one,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,div_one]
   refine ⟨?_,?_⟩
   · change 0< value (List.replicate p false++[true])
     rw [zeroPrefix_value]
     simp [value]
   · rw [he,h]
     simp only [GLS.RationalRounding.roundDown,Nat.cast_pow,Nat.cast_ofNat]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem matrixVector_polynomial : PolyBound matrixVectorRealizer := polynomial_mapEnvironment signedDot_polynomial

theorem matrixScale_polynomial : PolyBound matrixScaleRealizer := polynomial_mapEnvironment vectorScale_polynomial

theorem matrixSub_polynomial : PolyBound matrixSubRealizer :=
   polynomial_comp (arrayPairs_polynomial ([]:SignedVector) ([]:SignedVector)) (polynomial_mapList vectorSub_polynomial)

theorem matrixAdd_polynomial : PolyBound matrixAddRealizer :=
   polynomial_comp (arrayPairs_polynomial ([]:SignedVector) ([]:SignedVector)) (polynomial_mapList vectorAdd_polynomial)

theorem outerRow_polynomial : PolyBound outerRowRealizer :=
   polynomial_comp (linear_polynomial (linear_pair linear_snd linear_fst)) vectorScale_polynomial

theorem matrixOuter_polynomial : PolyBound matrixOuterRealizer := polynomial_mapEnvironment outerRow_polynomial

theorem floorVector_polynomial : PolyBound floorVectorRealizer := polynomial_mapEnvironment signedFloorDyadic_polynomial

theorem floorMatrix_polynomial : PolyBound floorMatrixRealizer := polynomial_mapEnvironment floorVector_polynomial

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

namespace EdgeSublinearMWIS.Main.LLLBounds.GS
open LLLFactor.RedBasis LLLFactor.Reduction
section GS
variable {n : ℕ}

end GS
end EdgeSublinearMWIS.Main.LLLBounds.GS
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem signedReduced_idempotent (s : SignedWords) (hd : 0< value s.2.2) :
     SignedCanonical (signedReduced s) := by
   change signedReduced (signedReduced s)=signedReduced s
   rw [signedReduced_canonical _ (signedReduced_denpos s hd),signedReduced_value s hd,
     signedReduced_canonical s hd]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open EdgeSublinearMWIS.Main.RealizerBounds

theorem represents_rational_dot {n : ℕ} (A B : SignedVector) (a b : Fin n → ℚ)
     (hA : RepresentsVector A (rationalVector a)) (hB : RepresentsVector B (rationalVector b)) :
     0< value (signedDot (A,B)).2.2 ∧ signedFractionValue (signedDot (A,B))=a ⬝ᵥ b := by
   have hh := represents_dot hA hB
   refine ⟨hh.1,?_⟩
   apply Rat.cast_injective (α:=ℝ)
   rw [hh.2]
   simp [rationalVector,PiLp.inner_apply,dotProduct,mul_comm]

 theorem represents_rational_scale {n : ℕ} (A : SignedVector) (a : Fin n → ℚ)
     (hA : RepresentsVector A (rationalVector a)) (s : SignedWords) (hs : 0< value s.2.2) :
     RepresentsVector (vectorScale (A,s)) (rationalVector (signedFractionValue s • a)) := by
   have hh := represents_scale hA s hs
   have he : (signedFractionValue s:ℝ) • rationalVector a=rationalVector (signedFractionValue s • a) := by
     ext i
     simp [rationalVector,smul_eq_mul]
   exact he ▸ hh

 theorem represents_matrix_vector {n : ℕ} (bs : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ)
     (hA : RepresentsMatrix bs A) (v : SignedVector) (x : Fin n → ℚ)
     (hv : RepresentsVector v (rationalVector x)) :
     RepresentsVector (matrixVector (bs,v)) (rationalVector (A *ᵥ x)) := by
   obtain ⟨rows,rfl,hrows⟩ := hA
   refine ⟨fun i => signedDot (rows i,v),?_,?_,?_⟩
   · simp only [matrixVector,List.map_ofFn]; rfl
   · intro i; exact (represents_rational_dot (rows i) v (A i) x (hrows i) hv).1
   · intro i
     rw [(represents_rational_dot (rows i) v (A i) x (hrows i) hv).2]
     rfl

 theorem represents_matrix_scale {n : ℕ} (bs : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ)
     (hA : RepresentsMatrix bs A) (s : SignedWords) (hs : 0< value s.2.2) :
     RepresentsMatrix (matrixScale (bs,s)) (signedFractionValue s • A) := by
   obtain ⟨rows,rfl,hrows⟩ := hA
   refine ⟨fun i => vectorScale (rows i,s),?_,?_⟩
   · simp only [matrixScale,List.map_ofFn]; rfl
   · intro i; exact represents_rational_scale (rows i) (A i) (hrows i) s hs

 theorem represents_rational_sub {n : ℕ} (A B : SignedVector) (a b : Fin n → ℚ)
     (hA : RepresentsVector A (rationalVector a)) (hB : RepresentsVector B (rationalVector b)) :
     RepresentsVector (vectorSub (A,B)) (rationalVector (a-b)) := by
   have hh := represents_sub hA hB
   have he : rationalVector a-rationalVector b=rationalVector (a-b) := by ext i; simp [rationalVector]
   exact he ▸ hh

 theorem represents_matrix_sub {n : ℕ} (bs cs : SignedMatrix) (A B : Matrix (Fin n) (Fin n) ℚ)
     (hA : RepresentsMatrix bs A) (hB : RepresentsMatrix cs B) :
     RepresentsMatrix (matrixSub (bs,cs)) (A-B) := by
   obtain ⟨rows,rfl,hrows⟩ := hA
   obtain ⟨cols,rfl,hcols⟩ := hB
   refine ⟨fun i => vectorSub (rows i,cols i),?_,?_⟩
   · simp only [matrixSub,Function.comp_apply,arrayPairs_ofFn,List.map_ofFn]; rfl
   · intro i; exact represents_rational_sub _ _ _ _ (hrows i) (hcols i)

 theorem represents_matrix_outer {n : ℕ} (as bs : SignedVector) (a b : Fin n → ℚ)
     (ha : RepresentsVector as (rationalVector a)) (hb : RepresentsVector bs (rationalVector b)) :
     RepresentsMatrix (matrixOuter (as,bs)) (Matrix.vecMulVec a b) := by
   obtain ⟨words,rfl,hden,hval⟩ := ha
   refine ⟨fun i => outerRow (words i,bs),?_,?_⟩
   · simp only [matrixOuter,List.map_ofFn]; rfl
   · intro i
     have hh := represents_rational_scale bs b hb (words i) (hden i)
     have he : signedFractionValue (words i)=a i := Rat.cast_injective (α:=ℝ) (hval i)
     rw [he] at hh
     exact hh

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLFactor.RedBasis

theorem normalizeVector_polynomial : PolyBound normalizeVectorRealizer := polynomial_mapList signedReduced_polynomial

theorem normalizeMatrix_polynomial : PolyBound normalizeMatrixRealizer := polynomial_mapList normalizeVector_polynomial
 theorem normalizeVector_rep {n : ℕ} {A : SignedVector} {v : Vec n} (hA : RepresentsVector A v) :
     RepresentsVector (normalizeVector A) v ∧ VectorCanonical (normalizeVector A) := by
   obtain ⟨a,rfl,ha,hv⟩ := hA
   have he : normalizeVector (List.ofFn a)=List.ofFn (fun i => signedReduced (a i)) := by
     simp only [normalizeVector,List.map_ofFn]; rfl
   rw [he]
   constructor
   · refine ⟨fun i => signedReduced (a i),rfl,?_,?_⟩
     · intro i; exact signedReduced_denpos (a i) (ha i)
     · intro i; rw [signedReduced_value (a i) (ha i)]; exact hv i
   · intro s hs
     obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
     exact signedReduced_idempotent (a i) (ha i)
 theorem normalizeMatrix_rep {n : ℕ} {bs : SignedMatrix} {A : Matrix (Fin n) (Fin n) ℚ}
     (hA : RepresentsMatrix bs A) :
     RepresentsMatrix (normalizeMatrix bs) A ∧ ∀ row∈normalizeMatrix bs,VectorCanonical row := by
   obtain ⟨rows,rfl,hrows⟩ := hA
   have he : normalizeMatrix (List.ofFn rows)=List.ofFn (fun i => normalizeVector (rows i)) := by
     simp only [normalizeMatrix,List.map_ofFn]; rfl
   rw [he]
   refine ⟨⟨fun i => normalizeVector (rows i),rfl,fun i => (normalizeVector_rep (hrows i)).1⟩,?_⟩
   intro row hrow
   obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow
   exact (normalizeVector_rep (hrows i)).2

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem naturalProduct_polynomial : PolyBound naturalProductRealizer := by
   unfold naturalProductRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_comp (polynomial_comp
     (polynomial_pair (linear_polynomial linear_fst) (polynomial_comp (linear_polynomial linear_snd) replicateTrue_polynomial))
     replicateList_polynomial) flattenList_polynomial) listLength_polynomial

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem unsignedInteger_linear : Linear unsignedIntegerRealizer :=
   linear_pair (linear_constant false) (linear_pair linear_id (linear_constant [true]))

theorem diagonalWord_polynomial : PolyBound diagonalWordRealizer := by
   unfold diagonalWordRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair (polynomial_comp
     (linear_polynomial (linear_pair linear_fst (linear_comp linear_snd linear_fst))) eqNat_polynomial)
       (linear_polynomial linear_id))
     (polynomial_choose (linear_polynomial (linear_comp linear_snd linear_snd))
       (linear_polynomial (linear_constant zeroSignedWord)))

theorem approximationRowEnvironment_linear : Linear approximationRowEnvironment :=
   linear_pair (linear_comp linear_snd linear_fst) (linear_pair linear_fst (linear_comp linear_snd linear_snd))

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem naturalSignedWord_polynomial : PolyBound naturalSignedWordRealizer :=
   polynomial_comp naturalWord_polynomial (linear_polynomial unsignedInteger_linear)

theorem shapeDimensionSquare_polynomial : PolyBound shapeDimensionSquareRealizer :=
   polynomial_comp (polynomial_pair naturalSignedWord_polynomial naturalSignedWord_polynomial) canonicalMul_polynomial

theorem shapeDimensionDenominator_polynomial : PolyBound shapeDimensionDenominatorRealizer := polynomial_comp
   (polynomial_pair shapeDimensionSquare_polynomial (linear_polynomial (linear_constant scalarOne))) canonicalSub_polynomial

theorem shapeDimensionCoefficient_polynomial : PolyBound shapeDimensionCoefficientRealizer :=
   polynomial_comp (polynomial_pair shapeDimensionSquare_polynomial shapeDimensionDenominator_polynomial) canonicalDiv_polynomial

theorem nextDimensionWord_polynomial : PolyBound nextDimensionWordRealizer := polynomial_comp
   (polynomial_pair naturalSignedWord_polynomial (linear_polynomial (linear_constant scalarOne))) canonicalAdd_polynomial

theorem shapeCutDenominator_polynomial : PolyBound shapeCutDenominatorRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp (linear_polynomial linear_fst) nextDimensionWord_polynomial) (linear_polynomial linear_snd)) canonicalMul_polynomial

theorem shapeCutCoefficient_polynomial : PolyBound shapeCutCoefficientRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial (linear_constant scalarTwo)) shapeCutDenominator_polynomial) canonicalDiv_polynomial

theorem centerCutCoefficient_polynomial : PolyBound centerCutCoefficientRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial (linear_constant scalarOne)) shapeCutDenominator_polynomial) canonicalDiv_polynomial

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open LLLBounds

 theorem unsignedInteger_den (A : List Bool) : 0< value (unsignedIntegerWord A).2.2 := by change 0< value [true]; decide
 theorem unsignedInteger_value (A : List Bool) : signedFractionValue (unsignedIntegerWord A)=(value A:ℚ) := by
   simp [unsignedIntegerWord,signedFractionValue,signedValue,value]
 theorem zeroSigned_den : 0< value zeroSignedWord.2.2 := by decide
 theorem zeroSigned_value : signedFractionValue zeroSignedWord=0 := by
   simp [zeroSignedWord,signedFractionValue,signedValue,value]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

 theorem scalarOne_den : 0< value scalarOne.2.2 := unsignedInteger_den _
 theorem scalarTwo_den : 0< value scalarTwo.2.2 := unsignedInteger_den _
 theorem scalarOne_value : signedFractionValue scalarOne=1 := by simp [scalarOne,unsignedInteger_value,value]
 theorem scalarTwo_value : signedFractionValue scalarTwo=2 := by simp [scalarTwo,unsignedInteger_value,value]
 theorem naturalSignedWord_den (n : ℕ) : 0< value (naturalSignedWord n).2.2 := unsignedInteger_den _
 theorem naturalSignedWord_value (n : ℕ) : signedFractionValue (naturalSignedWord n)=(n:ℚ) := by
   rw [naturalSignedWord,Function.comp_apply,unsignedInteger_value,value_natBits]
 theorem shapeDimensionSquare_correct (n : ℕ) :
     0< value (shapeDimensionSquare n).2.2 ∧ signedFractionValue (shapeDimensionSquare n)=(n:ℚ)^2 := by
   refine ⟨canonicalMul_denpos _ _ (naturalSignedWord_den n) (naturalSignedWord_den n),?_⟩
   rw [shapeDimensionSquare,Function.comp_apply,canonicalMul_value _ _ (naturalSignedWord_den n) (naturalSignedWord_den n),naturalSignedWord_value]
   ring
 theorem shapeDimensionDenominator_correct (n : ℕ) :
     0< value (shapeDimensionDenominator n).2.2 ∧ signedFractionValue (shapeDimensionDenominator n)=(n:ℚ)^2-1 := by
   refine ⟨canonicalSub_denpos _ _ (shapeDimensionSquare_correct n).1 scalarOne_den,?_⟩
   rw [shapeDimensionDenominator,canonicalSub_value _ _ (shapeDimensionSquare_correct n).1 scalarOne_den,
     (shapeDimensionSquare_correct n).2,scalarOne_value]
 theorem shapeDimensionCoefficient_correct (n : ℕ) (hn : 2≤ n) :
     0< value (shapeDimensionCoefficient n).2.2 ∧
       signedFractionValue (shapeDimensionCoefficient n)=(n:ℚ)^2/((n:ℚ)^2-1) := by
   have hnQ : (2:ℚ)≤ n := by exact_mod_cast hn
   have hne : signedFractionValue (shapeDimensionDenominator n)≠0 := by
     rw [(shapeDimensionDenominator_correct n).2]
     nlinarith
   have hnum := signed_num_positive_of_nonzero _ hne
   refine ⟨canonicalDiv_denpos _ _ (shapeDimensionSquare_correct n).1 hnum,?_⟩
   rw [shapeDimensionCoefficient,canonicalDiv_value _ _ (shapeDimensionSquare_correct n).1 hnum,
     (shapeDimensionSquare_correct n).2,(shapeDimensionDenominator_correct n).2]
 theorem nextDimensionWord_correct (n : ℕ) :
     0< value (nextDimensionWord n).2.2 ∧ signedFractionValue (nextDimensionWord n)=(n:ℚ)+1 := by
   refine ⟨canonicalAdd_denpos _ _ (naturalSignedWord_den n) scalarOne_den,?_⟩
   rw [nextDimensionWord,canonicalAdd_value _ _ (naturalSignedWord_den n) scalarOne_den,naturalSignedWord_value,scalarOne_value]
 theorem shapeCutDenominator_correct (n : ℕ) (q : SignedWords) (hq : 0< value q.2.2) :
     0< value (shapeCutDenominator (n,q)).2.2 ∧
       signedFractionValue (shapeCutDenominator (n,q))=((n:ℚ)+1)*signedFractionValue q := by
   refine ⟨canonicalMul_denpos _ _ (nextDimensionWord_correct n).1 hq,?_⟩
   rw [shapeCutDenominator,canonicalMul_value _ _ (nextDimensionWord_correct n).1 hq,(nextDimensionWord_correct n).2]
 theorem shapeCutCoefficient_correct (n : ℕ) (q : SignedWords) (hq : 0< value q.2.2)
     (hne : signedFractionValue q≠0) :
     0< value (shapeCutCoefficient (n,q)).2.2 ∧
       signedFractionValue (shapeCutCoefficient (n,q))=2/(((n:ℚ)+1)*signedFractionValue q) := by
   have hdne : signedFractionValue (shapeCutDenominator (n,q))≠0 := by
     rw [(shapeCutDenominator_correct n q hq).2]
     exact mul_ne_zero (by positivity) hne
   have hnum := signed_num_positive_of_nonzero _ hdne
   refine ⟨canonicalDiv_denpos _ _ scalarTwo_den hnum,?_⟩
   rw [shapeCutCoefficient,Function.comp_apply,canonicalDiv_value _ _ scalarTwo_den hnum,
     scalarTwo_value,(shapeCutDenominator_correct n q hq).2]
 theorem centerCutCoefficient_correct (n : ℕ) (q : SignedWords) (hq : 0< value q.2.2)
     (hne : signedFractionValue q≠0) :
     0< value (centerCutCoefficient (n,q)).2.2 ∧
       signedFractionValue (centerCutCoefficient (n,q))=1/(((n:ℚ)+1)*signedFractionValue q) := by
   have hdne : signedFractionValue (shapeCutDenominator (n,q))≠0 := by
     rw [(shapeCutDenominator_correct n q hq).2]
     exact mul_ne_zero (by positivity) hne
   have hnum := signed_num_positive_of_nonzero _ hdne
   refine ⟨canonicalDiv_denpos _ _ scalarOne_den hnum,?_⟩
   rw [centerCutCoefficient,Function.comp_apply,canonicalDiv_value _ _ scalarOne_den hnum,
     scalarOne_value,(shapeCutDenominator_correct n q hq).2]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open EdgeSublinearMWIS.Main.RealizerBounds

 theorem represents_rational_add {n : ℕ} (A B : SignedVector) (a b : Fin n → ℚ)
     (hA : RepresentsVector A (rationalVector a)) (hB : RepresentsVector B (rationalVector b)) :
     RepresentsVector (vectorAdd (A,B)) (rationalVector (a+b)) := by
   obtain ⟨as,rfl,ha,hav⟩ := hA
   obtain ⟨bs,rfl,hb,hbv⟩ := hB
   refine ⟨fun i => canonicalAdd (as i,bs i),vectorAdd_ofFn as bs,?_,?_⟩
   · intro i; exact canonicalAdd_denpos _ _ (ha i) (hb i)
   · intro i
     rw [canonicalAdd_value _ _ (ha i) (hb i),Rat.cast_add,hav,hbv]
     simp [rationalVector]

 theorem represents_matrix_add {n : ℕ} (bs cs : SignedMatrix) (A B : Matrix (Fin n) (Fin n) ℚ)
     (hA : RepresentsMatrix bs A) (hB : RepresentsMatrix cs B) :
     RepresentsMatrix (matrixAdd (bs,cs)) (A+B) := by
   obtain ⟨rows,rfl,hrows⟩ := hA
   obtain ⟨cols,rfl,hcols⟩ := hB
   refine ⟨fun i => vectorAdd (rows i,cols i),?_,?_⟩
   · simp only [matrixAdd,Function.comp_apply,arrayPairs_ofFn,List.map_ofFn]; rfl
   · intro i; exact represents_rational_add _ _ _ _ (hrows i) (hcols i)

 theorem represents_floor_vector {n : ℕ} (A : SignedVector) (a : Fin n → ℚ)
     (hA : RepresentsVector A (rationalVector a)) (p : ℕ) :
     RepresentsVector (floorVector (A,p)) (rationalVector (fun i => GLS.RationalRounding.roundDown (a i) (2^p))) := by
   obtain ⟨as,rfl,ha,hav⟩ := hA
   refine ⟨fun i => signedFloorDyadic (as i,p),?_,?_,?_⟩
   · simp only [floorVector,List.map_ofFn]; rfl
   · intro i; exact (signedFloorDyadic_correct (as i) p (ha i)).1
   · intro i
     rw [(signedFloorDyadic_correct (as i) p (ha i)).2]
     have he : signedFractionValue (as i)=a i := Rat.cast_injective (α:=ℝ) (hav i)
     rw [he]
     rfl

 theorem represents_floor_matrix {n : ℕ} (bs : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ)
     (hA : RepresentsMatrix bs A) (p : ℕ) :
     RepresentsMatrix (floorMatrix (bs,p)) (fun i j => GLS.RationalRounding.roundDown (A i j) (2^p)) := by
   obtain ⟨rows,rfl,hrows⟩ := hA
   refine ⟨fun i => floorVector (rows i,p),?_,?_⟩
   · simp only [floorMatrix,List.map_ofFn]; rfl
   · intro i; exact represents_floor_vector (rows i) (A i) (hrows i) p

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem dyadicUnitWord_polynomial : PolyBound dyadicUnitWordRealizer := polynomial_pair
   (linear_polynomial (linear_constant false)) (polynomial_pair (linear_polynomial (linear_constant [true])) powerTwoWord_polynomial)
 theorem dyadicUnitWord_den (p : ℕ) : 0< value (dyadicUnitWord p).2.2 := by change 0< value (powerTwoWord p); rw [powerTwoWord_value]; positivity
 theorem dyadicUnitWord_value (p : ℕ) : signedFractionValue (dyadicUnitWord p)=1/(2:ℚ)^p := by
   simp [dyadicUnitWord,signedFractionValue,signedValue,powerTwoWord_value,value]

theorem enlargedUnitWord_polynomial : PolyBound enlargedUnitWordRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial (linear_constant scalarOne)) dyadicUnitWord_polynomial) canonicalAdd_polynomial
 theorem enlargedUnitWord_correct (p : ℕ) :
     0< value (enlargedUnitWord p).2.2 ∧ signedFractionValue (enlargedUnitWord p)=1+1/(2:ℚ)^p := by
   refine ⟨canonicalAdd_denpos _ _ scalarOne_den (dyadicUnitWord_den p),?_⟩
   rw [enlargedUnitWord,canonicalAdd_value _ _ scalarOne_den (dyadicUnitWord_den p),scalarOne_value,dyadicUnitWord_value]

theorem enlargementCoefficient_polynomial : PolyBound enlargementCoefficientRealizer := polynomial_comp
   (polynomial_pair enlargedUnitWord_polynomial enlargedUnitWord_polynomial) canonicalMul_polynomial
 theorem enlargementCoefficient_correct (p : ℕ) :
     0< value (enlargementCoefficient p).2.2 ∧ signedFractionValue (enlargementCoefficient p)=(1+1/(2:ℚ)^p)^2 := by
   refine ⟨canonicalMul_denpos _ _ (enlargedUnitWord_correct p).1 (enlargedUnitWord_correct p).1,?_⟩
   rw [enlargementCoefficient,Function.comp_apply,canonicalMul_value _ _ (enlargedUnitWord_correct p).1 (enlargedUnitWord_correct p).1,
     (enlargedUnitWord_correct p).2]
   ring

theorem roundingAllowance_polynomial : PolyBound roundingAllowanceRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp (linear_polynomial linear_fst) naturalSignedWord_polynomial)
     (polynomial_comp (linear_polynomial linear_snd) dyadicUnitWord_polynomial)) canonicalMul_polynomial
 theorem roundingAllowance_correct (n p : ℕ) :
     0< value (roundingAllowance (n,p)).2.2 ∧ signedFractionValue (roundingAllowance (n,p))=(n:ℚ)/(2:ℚ)^p := by
   refine ⟨canonicalMul_denpos _ _ (naturalSignedWord_den n) (dyadicUnitWord_den p),?_⟩
   rw [roundingAllowance,canonicalMul_value _ _ (naturalSignedWord_den n) (dyadicUnitWord_den p),naturalSignedWord_value,dyadicUnitWord_value]
   ring

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem cutDirection_polynomial : PolyBound cutDirectionRealizer := polynomial_comp (linear_polynomial linear_snd) matrixVector_polynomial

theorem cutQuadratic_polynomial : PolyBound cutQuadraticRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial (linear_comp linear_snd linear_snd)) cutDirection_polynomial) signedDot_polynomial

theorem cutRankOne_polynomial : PolyBound cutRankOneRealizer := polynomial_comp
   (polynomial_pair cutDirection_polynomial cutDirection_polynomial) matrixOuter_polynomial

theorem cutRankScalar_polynomial : PolyBound cutRankScalarRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial linear_fst) cutQuadratic_polynomial) shapeCutCoefficient_polynomial

theorem cutRankCorrection_polynomial : PolyBound cutRankCorrectionRealizer := polynomial_comp
   (polynomial_pair cutRankOne_polynomial cutRankScalar_polynomial) matrixScale_polynomial

theorem cutDifference_polynomial : PolyBound cutDifferenceRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial (linear_comp linear_snd linear_fst)) cutRankCorrection_polynomial) matrixSub_polynomial

theorem cutShapeWords_polynomial : PolyBound cutShapeWordsRealizer := polynomial_comp
   (polynomial_pair cutDifference_polynomial (polynomial_comp (linear_polynomial linear_fst) shapeDimensionCoefficient_polynomial)) matrixScale_polynomial

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack

 theorem cutDirection_correct {n : ℕ} (bs : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ)
     (hA : RepresentsMatrix bs A) (v : SignedVector) (a : Fin n → ℚ)
     (ha : RepresentsVector v (rationalVector a)) :
     RepresentsVector (cutDirection (n,(bs,v))) (rationalVector (A *ᵥ a)) :=
   represents_matrix_vector bs A hA v a ha
 theorem cutQuadratic_correct {n : ℕ} (bs : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ)
     (hA : RepresentsMatrix bs A) (v : SignedVector) (a : Fin n → ℚ)
     (ha : RepresentsVector v (rationalVector a)) :
     0< value (cutQuadratic (n,(bs,v))).2.2 ∧
       signedFractionValue (cutQuadratic (n,(bs,v)))=a ⬝ᵥ (A *ᵥ a) :=
   represents_rational_dot v (cutDirection (n,(bs,v))) a (A *ᵥ a) ha (cutDirection_correct bs A hA v a ha)
 theorem cutShapeWords_correct {n : ℕ} (hn : 2≤ n) (bs : SignedMatrix)
     (A : Matrix (Fin n) (Fin n) ℚ) (hA : RepresentsMatrix bs A)
     (v : SignedVector) (a : Fin n → ℚ) (ha : RepresentsVector v (rationalVector a))
     (hq : a ⬝ᵥ (A *ᵥ a)≠0) :
     RepresentsMatrix (cutShapeWords (n,(bs,v))) (GLS.EllipsoidBounds.cutShape n A a) := by
   let s := (n,(bs,v))
   have hd := cutDirection_correct bs A hA v a ha
   have hquad := cutQuadratic_correct bs A hA v a ha
   have hqne : signedFractionValue (cutQuadratic s)≠0 := by rw [hquad.2]; exact hq
   have hbeta := shapeCutCoefficient_correct n (cutQuadratic s) hquad.1 hqne
   have halpha := shapeDimensionCoefficient_correct n hn
   have houter := represents_matrix_outer (cutDirection s) (cutDirection s) (A *ᵥ a) (A *ᵥ a) hd hd
   have hcorr := represents_matrix_scale (cutRankOne s) (Matrix.vecMulVec (A *ᵥ a) (A *ᵥ a)) houter
     (cutRankScalar s) hbeta.1
   have hsub := represents_matrix_sub bs (cutRankCorrection s) A _ hA hcorr
   have hscaled := represents_matrix_scale (cutDifference s) _ hsub (shapeDimensionCoefficient n) halpha.1
   rw [halpha.2] at hscaled
   have hb : signedFractionValue (cutRankScalar s)=2/(((n:ℚ)+1)*(a ⬝ᵥ (A *ᵥ a))) := by simpa only [cutRankScalar,s,hquad.2] using hbeta.2
   rw [hb] at hscaled
   exact hscaled

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem diagonalRow_polynomial : PolyBound diagonalRowRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp (linear_polynomial linear_fst) range_polynomial) (linear_polynomial linear_snd))
     (polynomial_mapEnvironment diagonalWord_polynomial)

theorem matrixDiagonal_polynomial : PolyBound matrixDiagonalRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp (linear_polynomial linear_fst) range_polynomial) (linear_polynomial linear_id))
   (polynomial_mapEnvironment (polynomial_comp (linear_polynomial approximationRowEnvironment_linear) diagonalRow_polynomial))

 theorem diagonalRow_correct {n : ℕ} (s : SignedWords) (hs : 0< value s.2.2) (i : Fin n) :
     RepresentsVector (diagonalRow (n,(i.val,s)))
       (rationalVector (fun j => if j=i then signedFractionValue s else 0)) := by
   refine ⟨fun j => if j=i then s else zeroSignedWord,?_,?_,?_⟩
   · simp only [diagonalRow]
     rw [map_range_ofFn]
     congr 1
     funext j
     simp only [diagonalWord,Fin.ext_iff]
   · intro j
     dsimp only
     by_cases h : j=i
     · simp only [if_pos h]; exact hs
     · simp only [if_neg h]; exact zeroSigned_den
   · intro j
     simp only [rationalVector,WithLp.ofLp_toLp]
     by_cases h : j=i
     · simp only [if_pos h]
     · simp only [if_neg h,zeroSigned_value,Rat.cast_zero]

 theorem matrixDiagonal_correct (n : ℕ) (s : SignedWords) (hs : 0< value s.2.2) :
     RepresentsMatrix (matrixDiagonal (n,s)) (signedFractionValue s • (1:Matrix (Fin n) (Fin n) ℚ)) := by
   refine ⟨fun i => diagonalRow (n,(i.val,s)),?_,?_⟩
   · simp only [matrixDiagonal]
     rw [map_range_ofFn]
   · intro i
     have hh := diagonalRow_correct s hs i
     have he : (fun j => if j=i then signedFractionValue s else 0)=
         (signedFractionValue s • (1:Matrix (Fin n) (Fin n) ℚ)) i := by
       funext j
       simp only [Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
       by_cases h : j=i
       · subst j; simp
       · simp [h,Ne.symm h]
     rw [he] at hh
     exact hh

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem roundingDiagonal_polynomial : PolyBound roundingDiagonalRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial (linear_comp linear_fst linear_fst))
     (polynomial_comp (linear_polynomial linear_fst) roundingAllowance_polynomial)) matrixDiagonal_polynomial

theorem roundedShapeWords_polynomial : PolyBound roundedShapeWordsRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp (linear_polynomial (linear_pair linear_snd (linear_comp linear_fst linear_snd))) floorMatrix_polynomial)
     roundingDiagonal_polynomial) matrixAdd_polynomial

theorem shapeCutData_linear : Linear shapeCutDataRealizer :=
   linear_pair (linear_comp (linear_comp linear_fst linear_fst) linear_fst) linear_snd

theorem shapeRoundData_polynomial : PolyBound shapeRoundDataRealizer := polynomial_pair
   (linear_polynomial (linear_comp linear_fst linear_fst)) (polynomial_comp (linear_polynomial shapeCutData_linear) cutShapeWords_polynomial)

theorem roundedStepShapeWords_polynomial : PolyBound roundedStepShapeWordsRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp shapeRoundData_polynomial roundedShapeWords_polynomial)
     (polynomial_comp (linear_polynomial (linear_comp linear_fst linear_snd)) enlargementCoefficient_polynomial)) matrixScale_polynomial

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack

 theorem roundedShapeWords_correct {n : ℕ} (bs : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ)
     (hA : RepresentsMatrix bs A) (p : ℕ) :
     RepresentsMatrix (roundedShapeWords ((n,p),bs)) (GLS.EllipsoidRounding.roundedShape A (2^p)) := by
   have hfloor := represents_floor_matrix bs A hA p
   have hdiag := matrixDiagonal_correct n (roundingAllowance (n,p)) (roundingAllowance_correct n p).1
   rw [(roundingAllowance_correct n p).2] at hdiag
   have hadd := represents_matrix_add (floorMatrix (bs,p)) (matrixDiagonal (n,roundingAllowance (n,p))) _ _ hfloor hdiag
   have he : GLS.EllipsoidRounding.roundedShape A (2^p)=
       (Matrix.of (fun i j => GLS.RationalRounding.roundDown (A i j) (2^p)))+((n:ℚ)/(2:ℚ)^p) • (1:Matrix (Fin n) (Fin n) ℚ) := by
     ext i j
     simp only [GLS.EllipsoidRounding.roundedShape,Matrix.add_apply,Matrix.of_apply,Matrix.smul_apply,Nat.cast_pow,Nat.cast_ofNat]
   rw [he]
   exact hadd
 theorem roundedStepShapeWords_correct {n : ℕ} (hn : 2≤ n) (bs : SignedMatrix)
     (A : Matrix (Fin n) (Fin n) ℚ) (hA : RepresentsMatrix bs A)
     (v : SignedVector) (a : Fin n → ℚ) (ha : RepresentsVector v (rationalVector a))
     (hq : a ⬝ᵥ (A *ᵥ a)≠0) (p h : ℕ) :
     RepresentsMatrix (roundedStepShapeWords (((n,p),h),(bs,v)))
       (GLS.EllipsoidCenter.roundedStepShape n A a (2^p) (1/(2:ℚ)^h)) := by
   have hcut := cutShapeWords_correct hn bs A hA v a ha hq
   have hround := roundedShapeWords_correct (cutShapeWords (n,(bs,v))) _ hcut p
   have hscale := represents_matrix_scale (roundedShapeWords ((n,p),cutShapeWords (n,(bs,v)))) _ hround
     (enlargementCoefficient h) (enlargementCoefficient_correct h).1
   rw [(enlargementCoefficient_correct h).2] at hscale
   simpa only [roundedStepShapeWords,shapeRoundData,GLS.EllipsoidCenter.roundedStepShape] using hscale

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

 theorem ceil_nat_fraction (a d : ℕ) (hd : 0< d) :
     Nat.ceil ((a:ℚ)/d)=a/d+(if a%d≠0 then 1 else 0) := by
   have h := floor_neg_nat_fraction a d hd
   rw [neg_div,Int.floor_neg] at h
   have hi := Int.neg_inj.mp h
   apply Int.natCast_inj.mp
   rw [Int.natCast_ceil_eq_ceil (by positivity)]
   exact hi

 theorem upperRootInput_denpos (s : FractionWords) (p : ℕ) (hd : 0< value s.2) :
     0< value (upperRootInput (s,p)).2.2 := hd
 theorem upperRootMagnitude_value (s : FractionWords) (p : ℕ) (hd : 0< value s.2) :
     value (upperRootMagnitude (s,p))=Nat.sqrt (Nat.ceil (fractionValue s*((2:ℚ)^p)^2))+1 := by
   simp only [upperRootMagnitude,upperRootSumInput,upperRootInteger,Function.comp_apply]
   rw [sumWords_value,integerRootWord_correct,value_natBits]
   rw [floorMagnitude_value _ (upperRootInput_denpos s p hd)]
   simp only [upperRootInput,zeroPrefix_value,true_and]
   have hc := ceil_nat_fraction (2^(p+p)*value s.1) (value s.2) hd
   have he : fractionValue s*((2:ℚ)^p)^2=((2^(p+p)*value s.1:ℕ):ℚ)/value s.2 := by
     simp only [fractionValue,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_two]
     ring
   rw [he,hc]
   have hone : value [true]=1 := by decide
   rw [hone]

 theorem sqrtUpperWords_correct (s : FractionWords) (p : ℕ) (hd : 0< value s.2) :
     0< value (sqrtUpperWords (s,p)).2.2 ∧
       signedFractionValue (sqrtUpperWords (s,p))=
         GLS.RationalRounding.sqrtUpper (fractionValue s) (2^p) := by
   constructor
   · change 0< value (powerTwoWord p)
     rw [powerTwoWord_value]
     positivity
   · simp only [signedFractionValue,sqrtUpperWords,signedValue,Bool.false_eq_true,if_false,
       Int.cast_natCast,upperRootMagnitude_value s p hd,powerTwoWord_value,GLS.RationalRounding.sqrtUpper,
       Nat.cast_pow,Nat.cast_ofNat]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem fractionValue_abs (s : SignedWords) : fractionValue s.2=|signedFractionValue s| := by
   rcases s with ⟨b,N,D⟩
   cases b <;> simp [fractionValue,signedFractionValue,signedValue,abs_div,
     abs_of_nonneg (Nat.cast_nonneg (value N): (0:ℚ)≤ value N),
     abs_of_nonneg (Nat.cast_nonneg (value D): (0:ℚ)≤ value D)]

theorem signedSqrtUpper_polynomial : PolyBound signedSqrtUpperRealizer := polynomial_comp
   (linear_polynomial (linear_pair (linear_comp linear_fst linear_snd) linear_snd)) sqrtUpperWords_polynomial
 theorem signedSqrtUpper_correct (s : SignedWords) (p : ℕ) (hd : 0< value s.2.2)
     (hq : 0≤ signedFractionValue s) :
     0< value (signedSqrtUpper (s,p)).2.2 ∧
       signedFractionValue (signedSqrtUpper (s,p))=GLS.RationalRounding.sqrtUpper (signedFractionValue s) (2^p) := by
   have hh := sqrtUpperWords_correct s.2 p hd
   rw [fractionValue_abs,abs_of_nonneg hq] at hh
   exact hh
 theorem sqrtUpperWords_positive (s : FractionWords) (p : ℕ) : 0< signedFractionValue (sqrtUpperWords (s,p)) := by
   have hnum : 0< value (upperRootMagnitude (s,p)) := by
     simp only [upperRootMagnitude,Function.comp_apply,upperRootSumInput,sumWords_value]
     have h1 : value [true]=1 := by decide
     rw [h1]
     omega
   simp only [sqrtUpperWords,signedFractionValue,signedValue,Bool.false_eq_true,if_false,Int.cast_natCast,powerTwoWord_value]
   positivity
 theorem signedSqrtUpper_positive (s : SignedWords) (p : ℕ) : 0< signedFractionValue (signedSqrtUpper (s,p)) :=
   sqrtUpperWords_positive s.2 p

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem centerShapeData_linear : Linear centerShapeDataRealizer :=
   linear_pair (linear_comp linear_fst linear_fst)
     (linear_pair (linear_comp linear_snd linear_fst) (linear_comp (linear_comp linear_snd linear_snd) linear_fst))

theorem centerRootData_polynomial : PolyBound centerRootDataRealizer := polynomial_pair
   (polynomial_comp (linear_polynomial centerShapeData_linear) cutQuadratic_polynomial) (linear_polynomial (linear_comp linear_fst linear_snd))

theorem centerRoot_polynomial : PolyBound centerRootRealizer := polynomial_comp centerRootData_polynomial signedSqrtUpper_polynomial

theorem centerScalar_polynomial : PolyBound centerScalarRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial (linear_comp linear_fst linear_fst)) centerRoot_polynomial) centerCutCoefficient_polynomial

theorem centerDisplacement_polynomial : PolyBound centerDisplacementRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp (linear_polynomial centerShapeData_linear) cutDirection_polynomial) centerScalar_polynomial) vectorScale_polynomial

theorem approximateCenterWords_polynomial : PolyBound approximateCenterWordsRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial (linear_comp (linear_comp linear_snd linear_snd) linear_snd)) centerDisplacement_polynomial) vectorSub_polynomial

theorem roundedCenterWords_polynomial : PolyBound roundedCenterWordsRealizer := polynomial_comp
   (polynomial_pair approximateCenterWords_polynomial (linear_polynomial (linear_comp linear_fst linear_snd))) floorVector_polynomial

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack

 theorem centerRoot_correct {n : ℕ} (bs : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ)
     (hA : RepresentsMatrix bs A) (v c : SignedVector) (a : Fin n → ℚ)
     (ha : RepresentsVector v (rationalVector a)) (hq : 0≤ a ⬝ᵥ (A *ᵥ a)) (p : ℕ) :
     0< value (centerRoot ((n,p),(bs,(v,c)))).2.2 ∧
       signedFractionValue (centerRoot ((n,p),(bs,(v,c))))=
         GLS.RationalRounding.sqrtUpper (a ⬝ᵥ (A *ᵥ a)) (2^p) := by
   have hquad := cutQuadratic_correct bs A hA v a ha
   have hh := signedSqrtUpper_correct (cutQuadratic (n,(bs,v))) p hquad.1 (by rw [hquad.2]; exact hq)
   rw [hquad.2] at hh
   exact hh
 theorem approximateCenterWords_correct {n : ℕ} (bs : SignedMatrix)
     (A : Matrix (Fin n) (Fin n) ℚ) (hA : RepresentsMatrix bs A)
     (v cs : SignedVector) (a c : Fin n → ℚ) (ha : RepresentsVector v (rationalVector a))
     (hc : RepresentsVector cs (rationalVector c)) (hq : 0≤ a ⬝ᵥ (A *ᵥ a)) (p : ℕ) :
     RepresentsVector (approximateCenterWords ((n,p),(bs,(v,cs))))
       (rationalVector (GLS.EllipsoidCenter.approximateCenter n A a c (2^p))) := by
   let s := ((n,p),(bs,(v,cs)))
   have hd := cutDirection_correct bs A hA v a ha
   have hroot := centerRoot_correct bs A hA v cs a ha hq p
   have hpos : 0< signedFractionValue (centerRoot s) := signedSqrtUpper_positive _ _
   have hcoef := centerCutCoefficient_correct n (centerRoot s) hroot.1 (ne_of_gt hpos)
   have hscale := represents_rational_scale (cutDirection (centerShapeData s)) (A *ᵥ a) hd (centerScalar s) hcoef.1
   have hsub := represents_rational_sub cs (centerDisplacement s) c _ hc hscale
   have he : signedFractionValue (centerScalar s)=1/(((n:ℚ)+1)*GLS.RationalRounding.sqrtUpper (a ⬝ᵥ (A *ᵥ a)) (2^p)) := by
     simpa only [centerScalar,s,hroot.2] using hcoef.2
   rw [he] at hsub
   have hcast : (((2:ℕ)^p:ℕ):ℚ)=(2:ℚ)^p := by norm_cast
   simpa only [approximateCenterWords,centerDisplacement,GLS.EllipsoidCenter.approximateCenter,hcast] using hsub
 theorem roundedCenterWords_correct {n : ℕ} (bs : SignedMatrix)
     (A : Matrix (Fin n) (Fin n) ℚ) (hA : RepresentsMatrix bs A)
     (v cs : SignedVector) (a c : Fin n → ℚ) (ha : RepresentsVector v (rationalVector a))
     (hc : RepresentsVector cs (rationalVector c)) (hq : 0≤ a ⬝ᵥ (A *ᵥ a)) (p : ℕ) :
     RepresentsVector (roundedCenterWords ((n,p),(bs,(v,cs))))
       (rationalVector (GLS.EllipsoidCenter.roundedCenter n A a c (2^p))) := by
   have hh := approximateCenterWords_correct bs A hA v cs a c ha hc hq p
   have hf := represents_floor_vector (approximateCenterWords ((n,p),(bs,(v,cs)))) _ hh p
   exact hf

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem accuracyExponent_polynomial : PolyBound accuracyExponentRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp (linear_polynomial (linear_pair (linear_constant (2:ℕ)) linear_id)) naturalProduct_polynomial)
     (linear_polynomial (linear_constant (4:ℕ)))) BinaryGcd.nat_add_polynomial

theorem gridDouble_polynomial : PolyBound gridDouble := polynomial_comp (linear_polynomial (linear_pair (linear_constant (2:ℕ)) linear_snd)) naturalProduct_polynomial
 theorem gridTriple_polynomial : PolyBound gridTriple := polynomial_comp (linear_polynomial (linear_pair (linear_constant (3:ℕ)) linear_fst)) naturalProduct_polynomial
 
 theorem gridExponent_polynomial : PolyBound gridExponentRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp (polynomial_pair gridDouble_polynomial gridTriple_polynomial) BinaryGcd.nat_add_polynomial)
     (linear_polynomial (linear_constant (9:ℕ)))) BinaryGcd.nat_add_polynomial

theorem ellipsoidShapeData_polynomial : PolyBound ellipsoidShapeDataRealizer := polynomial_pair
   (polynomial_pair (polynomial_pair (linear_polynomial (linear_comp linear_fst linear_fst))
     (polynomial_comp (linear_polynomial linear_fst) gridExponent_polynomial))
     (polynomial_comp (linear_polynomial (linear_comp linear_fst linear_fst)) accuracyExponent_polynomial))
   (linear_polynomial (linear_pair (linear_comp linear_snd linear_fst) (linear_comp (linear_comp linear_snd linear_snd) linear_fst)))

theorem ellipsoidCenterData_polynomial : PolyBound ellipsoidCenterDataRealizer := polynomial_pair
   (polynomial_pair (linear_polynomial (linear_comp linear_fst linear_fst)) (polynomial_comp (linear_polynomial linear_fst) gridExponent_polynomial))
   (linear_polynomial linear_snd)

theorem ellipsoidUpdate_polynomial : PolyBound ellipsoidUpdateRealizer := polynomial_pair
   (polynomial_comp ellipsoidShapeData_polynomial roundedStepShapeWords_polynomial)
   (polynomial_comp ellipsoidCenterData_polynomial roundedCenterWords_polynomial)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack

 theorem ellipsoid_grid_exponent (n k : ℕ) :
     2^(gridExponent (n,k))=GLS.EllipsoidPrecision.gridDenominator (2*k+2) (2*n+4) n := by
   unfold gridExponent GLS.EllipsoidPrecision.gridDenominator
   congr 1
   omega
 theorem ellipsoidUpdate_correct {n : ℕ} (hn : 2≤ n) (k : ℕ)
     (bs : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ) (hA : RepresentsMatrix bs A)
     (vs cs : SignedVector) (a c : Fin n → ℚ) (ha : RepresentsVector vs (rationalVector a))
     (hc : RepresentsVector cs (rationalVector c)) (hq : 0< a ⬝ᵥ (A *ᵥ a)) :
     RepresentsMatrix (ellipsoidUpdate ((n,k),(bs,(vs,cs)))).1
       (GLS.EllipsoidCenter.roundedStepShape n A a
         (GLS.EllipsoidPrecision.gridDenominator (2*k+2) (2*n+4) n) (GLS.EllipsoidIteration.stepAccuracy n)) ∧
       RepresentsVector (ellipsoidUpdate ((n,k),(bs,(vs,cs)))).2
         (rationalVector (GLS.EllipsoidCenter.roundedCenter n A a c
           (GLS.EllipsoidPrecision.gridDenominator (2*k+2) (2*n+4) n))) := by
   have hshape := roundedStepShapeWords_correct hn bs A hA vs a ha (ne_of_gt hq) (gridExponent (n,k)) (accuracyExponent n)
   have hcenter := roundedCenterWords_correct bs A hA vs cs a c ha hc (le_of_lt hq) (gridExponent (n,k))
   rw [ellipsoid_grid_exponent] at hshape hcenter
   refine ⟨?_,hcenter⟩
   simpa only [ellipsoidUpdate,ellipsoidShapeData,GLS.EllipsoidIteration.stepAccuracy,accuracyExponent] using hshape

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem normalizeEllipsoidState_polynomial : PolyBound normalizeEllipsoidStateRealizer := polynomial_pair
   (polynomial_comp (linear_polynomial linear_fst) normalizeMatrix_polynomial)
   (polynomial_comp (linear_polynomial linear_snd) normalizeVector_polynomial)

theorem canonicalEllipsoidUpdate_polynomial : PolyBound canonicalEllipsoidUpdateRealizer :=
   polynomial_comp ellipsoidUpdate_polynomial normalizeEllipsoidState_polynomial
 theorem canonicalEllipsoidUpdate_correct {n : ℕ} (hn : 2≤ n) (k : ℕ)
     (bs : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ) (hA : RepresentsMatrix bs A)
     (vs cs : SignedVector) (a c : Fin n → ℚ) (ha : RepresentsVector vs (rationalVector a))
     (hc : RepresentsVector cs (rationalVector c)) (hq : 0< a ⬝ᵥ (A *ᵥ a)) :
     RepresentsMatrix (canonicalEllipsoidUpdate ((n,k),(bs,(vs,cs)))).1
       (GLS.EllipsoidCenter.roundedStepShape n A a
         (GLS.EllipsoidPrecision.gridDenominator (2*k+2) (2*n+4) n) (GLS.EllipsoidIteration.stepAccuracy n)) ∧
       RepresentsVector (canonicalEllipsoidUpdate ((n,k),(bs,(vs,cs)))).2
         (rationalVector (GLS.EllipsoidCenter.roundedCenter n A a c
           (GLS.EllipsoidPrecision.gridDenominator (2*k+2) (2*n+4) n))) ∧
       (∀ row∈(canonicalEllipsoidUpdate ((n,k),(bs,(vs,cs)))).1,VectorCanonical row) ∧
       VectorCanonical (canonicalEllipsoidUpdate ((n,k),(bs,(vs,cs)))).2 := by
   have hh := ellipsoidUpdate_correct hn k bs A hA vs cs a c ha hc hq
   have hmatrix := normalizeMatrix_rep hh.1
   have hvector := normalizeVector_rep hh.2
   exact ⟨hmatrix.1,hvector.1,hmatrix.2,hvector.2⟩

end EdgeSublinearMWIS.Main.RawStack
end


open Matrix EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
noncomputable section
theorem solution :
    PolyBound canonicalEllipsoidUpdateRealizer ∧
    ∀ {n : ℕ}, 2 ≤ n → ∀ (k : ℕ)
      (bs : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ), RepresentsMatrix bs A →
      ∀ (vs cs : SignedVector) (a c : Fin n → ℚ), RepresentsVector vs (rationalVector a) →
      RepresentsVector cs (rationalVector c) → 0 < a ⬝ᵥ (A *ᵥ a) →
      RepresentsMatrix (canonicalEllipsoidUpdate ((n,k),(bs,(vs,cs)))).1
        (GLS.EllipsoidCenter.roundedStepShape n A a
          (GLS.EllipsoidPrecision.gridDenominator (2*k+2) (2*n+4) n) (GLS.EllipsoidIteration.stepAccuracy n)) ∧
      RepresentsVector (canonicalEllipsoidUpdate ((n,k),(bs,(vs,cs)))).2
        (rationalVector (GLS.EllipsoidCenter.roundedCenter n A a c
          (GLS.EllipsoidPrecision.gridDenominator (2*k+2) (2*n+4) n))) ∧
      (∀ row ∈ (canonicalEllipsoidUpdate ((n,k),(bs,(vs,cs)))).1, VectorCanonical row) ∧
      VectorCanonical (canonicalEllipsoidUpdate ((n,k),(bs,(vs,cs)))).2 :=
  ⟨canonicalEllipsoidUpdate_polynomial,fun hn k bs A hb vs cs a c ha hc hq => canonicalEllipsoidUpdate_correct hn k bs A hb vs cs a c ha hc hq⟩
end
