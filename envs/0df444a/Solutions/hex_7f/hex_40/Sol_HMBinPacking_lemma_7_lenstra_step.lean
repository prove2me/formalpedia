-- Prove2me | solution 1 for HMBinPacking.lemma_7_lenstra_step
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T17:45:24.435624+00:00
-- url     : https://prove2.me/submissions/da1c9798-3bca-4b9b-89b8-be743230a578

import Mathlib
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
import Theorems.hex_a9.hex_2b.Thm_RationalEllipsoid_canonical_update_realizer
import Theorems.hex_80.hex_aa.Thm_EdgeSublinearMWIS_Main_realizer_native_program
import Theorems.hex_02.hex_6a.Thm_BinaryTM2_run_bitstack_procedure
import Theorems.hex_f7.hex_fe.Thm_BinaryTM2_compose_outputs_within
import Definitions.hex_ed.hex_95.Def_OAILP_QF_BitStackWords
import Definitions.hex_0f.hex_0f.Def_OAILP_QF_BitStackBasicProcedures
import Definitions.hex_fb.hex_fa.Def_HMBinPacking_Instance
import Definitions.hex_04.hex_93.Def_HMBinPacking_ILP
import Definitions.hex_d9.hex_3f.Def_HMBinPacking_Oracles
import Theorems.hex_19.hex_b5.Thm_BinaryTM2_run_dialogue_with_partial_subroutine
import Theorems.hex_5f.hex_66.Thm_HMBinPacking_lemma_5
import Theorems.hex_35.hex_68.Thm_BinaryTM2_inline_oracle_with_prefix
import Theorems.hex_49.hex_44.Thm_HMBinPacking_lenstra_residue_optimization
import Theorems.hex_7f.hex_db.Thm_HMBinPacking_lenstra_clear_denominators

/-! Uniform binary integer optimization on a residue knapsack via bounded integer feasibility. The input, separation, threshold search, witness conversion, and composition are implemented on finite tape machines. The raw arithmetic primitives are adapted from the Apache-2.0 Prove2Me proof of EdgeSublinearMWIS.Main.exact_binary_oracle_feasibility. The finite-tape encodings and cost interfaces build on HMBinPacking.lemma_6 and IntConeFPT.oracle_loop. -/

section
/-! Parsing and exact rational serialization use the checked raw-stack lemmas in
the public proof of EdgeSublinearMWIS.Main.exact_binary_oracle_feasibility
(Prove2Me, Apache-2.0). Natural and rational field compatibility, framing the
matrix update, and the end-to-end Boolean tape bound are proved here. -/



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

theorem falseCons_linear : Linear falseCons := by
   have ht : Linear (Realizer.false : Realizer (fun _ : List Bool => false)) := linear_bool _ 3 (fun _ => by change 2≤ _; omega)
   exact linear_comp (linear_pair ht linear_id) linear_cons
 
 theorem prefix_polynomial : PolyBound prefixRealizer :=
   polynomial_comp (polynomial_pair (polynomial_comp BinaryGcd.wordLength_polynomial replicateTrue_polynomial)
     (linear_polynomial falseCons_linear)) appendBits_polynomial

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem rationalBits_polynomial : PolyBound rationalBitsRealizer := by
   have hs : PolyBound signRealizer := polynomial_comp
     (polynomial_pair (linear_polynomial linear_fst)
       (polynomial_comp (polynomial_comp (linear_polynomial (linear_comp linear_snd linear_fst)) trim_polynomial)
         (linear_polynomial nonempty_linear))) (linear_polynomial linear_and)
   have hn : PolyBound normalizedRealizer := polynomial_comp (linear_polynomial linear_snd) normalizeWords_polynomial
   have hu : PolyBound unsignedBitsRealizer := polynomial_comp
     (polynomial_pair (polynomial_comp (linear_polynomial linear_fst) prefix_polynomial)
       (polynomial_comp (linear_polynomial linear_snd) prefix_polynomial)) appendBits_polynomial
   exact polynomial_comp (polynomial_pair hs (polynomial_comp hn hu)) (linear_polynomial linear_cons)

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

 theorem rationalBits_correct (b : Bool) (A B : List Bool) (hB : 0< value B) :
     rationalBits (b,(A,B))=encodeRat ((signedValue b A : ℚ)/value B) := by
   have hn := normalizeWords_rat b A B hB
   dsimp only [rationalBits]
   rw [hn.1,hn.2,prefix_natBits,prefix_natBits,rational_sign b A B hB]
   rfl

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem takeWordStep_linear : Linear takeWordStepRealizer := by
   unfold takeWordStepRealizer
   apply linear_congr
   exact linear_comp (linear_pair (linear_comp linear_fst nonempty_linear) linear_id)
     (linear_choose (linear_pair (linear_comp linear_fst BinaryAdder.tailBits_linear)
       (linear_comp (linear_pair (linear_comp linear_fst BinaryAdder.headBit_linear) linear_snd) linear_cons)) linear_id)

 theorem takeWordStep_volume (s : List Bool×List Bool) : volume (takeWordStep s)≤ volume s := by
   rcases s with ⟨L,R⟩
   cases L with
   | nil => rfl
   | cons a L => simp only [takeWordStep,List.isEmpty_cons,Bool.false_eq_true,if_false,List.tail_cons,List.headD_cons,volume_pair,volume_cons]; omega

theorem splitWord_polynomial : PolyBound splitWordRealizer := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : List Bool×ℕ => ([] : List Bool))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   have hi := polynomial_iterate (linear_polynomial takeWordStep_linear) 0 (fun x => by simpa only [Nat.add_zero] using takeWordStep_volume x)
   unfold splitWordRealizer
   apply polynomial_congr
   exact polynomial_comp
     (polynomial_comp (polynomial_pair (linear_polynomial linear_snd)
       (polynomial_pair (linear_polynomial linear_fst) (linear_polynomial hn))) hi)
     (polynomial_pair (polynomial_comp (linear_polynomial linear_snd) reverse_polynomial) (linear_polynomial linear_fst))

theorem readWord_prefix (A rest : List Bool) : readWord (prefixBits A++rest)=(A,rest) := by
   have hk : ((prefixBits A++rest).takeWhile id).length=A.length := by
     simp only [prefixBits,List.append_assoc]
     have h (n : ℕ) : ((List.replicate n true++false::(A++rest)).takeWhile id).length=n := by
       induction n with
       | zero => simp
       | succ n ih => simpa using congrArg Nat.succ ih
     exact h A.length
   dsimp only [readWord]
   rw [hk]
   have hd : (prefixBits A++rest).drop (A.length+1)=A++rest := by
     simp only [prefixBits,List.append_assoc]
     rw [← List.drop_drop,List.drop_left' (by simp)]
     rfl
   rw [hd]
   simp only [splitWord,List.take_left,List.drop_left]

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

theorem leadingStep_polynomial : PolyBound leadingStepRealizer := by
   obtain ⟨C,hC⟩ := Costs.leadingStepCost
   refine ⟨C+10,1,by omega,?_⟩
   rintro ⟨a,b,k⟩
   have ht := hC (a,(b,k))
   simp only [pow_one] at ht
   have hbase : k+2≤ volume (a,(b,k))+1 := by simp only [volume_pair,volume_nat]; omega
   have hv : volume (Binary.leadingStep (a,(b,k)))≤ volume (a,(b,k))+5 := by
     cases a <;> cases b <;> simp [Binary.leadingStep,volume_pair,volume_nat] <;> omega
   constructor
   · change _≤(C+10)*(volume (a,(b,k))+1)^1
     rw [pow_one]
     exact ht.trans ((Nat.mul_le_mul_left C hbase).trans (by nlinarith))
   · rw [pow_one]
     nlinarith

 theorem leading_fold_volume (L : List Bool) (b : Bool) (k : ℕ) :
     volume (L.foldl (fun s a => Binary.leadingStep (a,s)) (b,k))≤2*(k+L.length)+5 := by
   have hc := Binary.leading_fold L b k
   have hlen : Binary.leading L≤ L.length := by exact (List.takeWhile_sublist _).length_le
   have hb := volume_bool (L.foldl (fun s a => Binary.leadingStep (a,s)) (b,k)).1
   change volume ((L.foldl (fun s a => Binary.leadingStep (a,s)) (b,k)).1,
     (L.foldl (fun s a => Binary.leadingStep (a,s)) (b,k)).2)≤ _
   simp only [volume_pair,volume_nat,hc]
   split_ifs <;> omega

 theorem leading_fold_polynomial : PolyBound leadingStepRealizer.fold := by
   obtain ⟨C,q,hC,hR⟩ := leadingStep_polynomial
   refine ⟨C*17^q+2010,q+2,by positivity,?_⟩
   rintro ⟨L,b,k⟩
   let z := volume (L,(b,k))+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hL := bits_length_volume L
   have hbase : k+L.length+1≤ z := by dsimp [z]; simp only [volume_pair,volume_nat]; omega
   have hvol : ∀j,j≤ L.length → volume ((L.take j).foldl (fun s a => Binary.leadingStep (a,s)) (b,k))≤12*z := by
     intro j hj
     have hh := leading_fold_volume (L.take j) b k
     simp only [List.length_take] at hh
     omega
   have ht := bit_fold_envelope leadingStepRealizer C q (fun x => (hR x).1) L (b,k) z hz
     (by omega) (by dsimp [z]; simp only [volume_pair]; omega) hvol
   have hv := hvol L.length le_rfl
   rw [List.take_length] at hv
   have hp : z≤ z^(q+2) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+2)
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume (L.foldl (fun s a => Binary.leadingStep (a,s)) (b,k))≤ _
     exact hv.trans ((Nat.mul_le_mul_left 12 hp).trans (Nat.mul_le_mul_right _ (by omega)))

theorem leading_polynomial : PolyBound leadingRealizer := by
   unfold leadingRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_comp (polynomial_pair (linear_polynomial linear_id)
     (linear_polynomial (linear_constant (true,0)))) leading_fold_polynomial) (linear_polynomial linear_snd)

end EdgeSublinearMWIS.Main.RawStack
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

theorem skipPrefix_polynomial : PolyBound skipPrefixRealizer := by
   unfold skipPrefixRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_comp
     (polynomial_pair (linear_polynomial linear_id) (polynomial_comp leading_polynomial (linear_polynomial succ_linear)))
     splitWord_polynomial) (linear_polynomial linear_snd)
 theorem readWord_polynomial : PolyBound readWordRealizer := by
   unfold readWordRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair skipPrefix_polynomial leading_polynomial) splitWord_polynomial

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem readRational_polynomial : PolyBound readRationalRealizer := by
   have hn : PolyBound numeratorRealizer := polynomial_comp (linear_polynomial BinaryAdder.tailBits_linear) readWord_polynomial
   have hd : PolyBound denominatorRealizer := polynomial_comp (polynomial_comp hn (linear_polynomial linear_snd)) readWord_polynomial
   exact polynomial_pair (polynomial_pair (linear_polynomial BinaryAdder.headBit_linear)
     (polynomial_pair (polynomial_comp hn (linear_polynomial linear_fst)) (polynomial_comp hd (linear_polynomial linear_fst))))
     (polynomial_comp hd (linear_polynomial linear_snd))

 theorem readRational_prefix (b : Bool) (A B rest : List Bool) :
     readRational (b::(prefixBits A++prefixBits B++rest))=((b,(A,B)),rest) := by
   simp only [readRational,List.tail_cons,List.headD_cons,List.append_assoc,readWord_prefix]

 theorem readRational_code (q : RationalCode) (rest : List Bool) :
     readRational (q.bits++rest)=((decide (q.numerator<0),(natBits q.numerator.natAbs,natBits q.denominator)),rest) := by
   have he : q.bits++rest=decide (q.numerator<0)::
       (prefixBits (natBits q.numerator.natAbs)++prefixBits (natBits q.denominator)++rest) := by
     simp only [RationalCode.bits,encodeInt,prefix_natBits,List.singleton_append,List.cons_append,List.append_assoc,List.nil_append]
   rw [he,readRational_prefix]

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

theorem boolNat_linear : Linear boolNat := by
   refine linear_of _ 3 (by omega) (fun b => by change volume b+2≤ _; omega) ?_
   intro b
   cases b <;> decide

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators
open EdgeSublinearMWIS.Main
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.EncodingBounds

 theorem natBits_length (n : ℕ) : (natBits n).length ≤ n := by
  simpa only [natBits, List.length_map] using
    (Nat.digits_length_le_iff (by decide : 1 < 2) n).mpr (show n < 2 ^ n from Nat.lt_two_pow_self)

end EdgeSublinearMWIS.Main.EncodingBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem readWord_encoded (n : ℕ) (rest : List Bool) : readWord (encodeNat n++rest)=(natBits n,rest) := by
   rw [← prefix_natBits,readWord_prefix]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem volume_take_drop (L : List Bool) (k : ℕ) : volume (L.take k)+volume (L.drop k)=volume L+1 := by
   have hh := volume_append (L.take k) (L.drop k)
   rw [List.take_append_drop] at hh
   omega
 theorem volume_drop_le (L : List Bool) (k : ℕ) : volume (L.drop k)≤ volume L := by
   have hh := volume_take_drop L k
   have hp := volume_pos (L.take k)
   omega
 theorem readWord_volume (L : List Bool) : volume (readWord L).1+volume (readWord L).2≤ volume L+1 := by
   dsimp only [readWord,splitWord]
   have hh := volume_take_drop (L.drop ((L.takeWhile id).length+1)) ((L.takeWhile id).length)
   have hd := volume_drop_le L ((L.takeWhile id).length+1)
   omega
 theorem readRational_volume (L : List Bool) : volume (readRational L).1+volume (readRational L).2≤ volume L+7 := by
   have hA := readWord_volume L.tail
   have hB := readWord_volume (readWord L.tail).2
   have ht : volume L.tail≤ volume L := by cases L <;> simp [volume_cons] <;> omega
   have hs := volume_bool (L.headD false)
   dsimp only [readRational]
   simp only [volume_pair]
   omega

theorem batchStep_polynomial : PolyBound batchStepRealizer :=
   polynomial_pair (polynomial_comp (polynomial_comp (linear_polynomial linear_fst) readRational_polynomial) (linear_polynomial linear_snd))
     (polynomial_comp (polynomial_pair
       (polynomial_comp (polynomial_comp (linear_polynomial linear_fst) readRational_polynomial) (linear_polynomial linear_fst))
       (linear_polynomial linear_snd)) (linear_polynomial linear_cons))
 theorem batchStep_volume (s : BatchState) : volume (batchStep s)≤ volume s+8 := by
   rcases s with ⟨L,R⟩
   have hv := readRational_volume L
   simp only [batchStep,volume_pair,volume_cons]
   omega

theorem readMany_polynomial : PolyBound readManyRealizer := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : ℕ×List Bool => ([] : List SignedWords))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   unfold readManyRealizer
   refine polynomial_comp (polynomial_comp (polynomial_pair (linear_polynomial linear_fst)
     (polynomial_pair (linear_polynomial linear_snd) (linear_polynomial hn)))
       (polynomial_iterate batchStep_polynomial 8 batchStep_volume))
     (polynomial_pair (polynomial_comp (linear_polynomial linear_snd) ?_) (linear_polynomial linear_fst))
   
   refine ⟨201,2,by omega,?_⟩
   intro L
   have hlen : L.length≤ volume L := by
     induction L with
     | nil => simp
     | cons a L ih => simp only [List.length_cons,volume_cons]; omega
   have ht := Uniform.time_reverse (I:=Unit) (α:=fun _ => SignedWords) () L
   have hp : L.length+1≤ volume L+1 := by omega
   have hm := Nat.mul_le_mul_right (200*(volume L+1)) hp
   constructor
   · change Realizer.reverse.time L≤ _
     have he : 200*(L.length+1)*(volume L+1)≤200*(volume L+1)^2 := by nlinarith only [hm]
     exact ht.trans (he.trans (Nat.mul_le_mul_right _ (by omega)))
   · rw [volume_reverse]
     nlinarith

end EdgeSublinearMWIS.Main.RawStack

namespace EdgeSublinearMWIS.Main.RawStack
 
 theorem batchStep_codes (qs : List RationalCode) (rest : List Bool) (acc : List SignedWords) :
     batchStep^[qs.length] (qs.flatMap RationalCode.bits++rest,acc)=
       (rest,(qs.map codeWords).reverse++acc) := by
   induction qs generalizing acc with
   | nil => simp
   | cons q qs ih =>
     rw [List.length_cons,Function.iterate_succ_apply]
     simp only [List.flatMap_cons,List.append_assoc,batchStep,readRational_code]
     rw [ih,List.map_cons,List.reverse_cons]
     simp only [List.append_assoc,List.singleton_append,codeWords]
 theorem readMany_codes (qs : List RationalCode) (rest : List Bool) :
     readMany qs.length (qs.flatMap RationalCode.bits++rest)=(qs.map codeWords,rest) := by
   dsimp only [readMany]
   rw [batchStep_codes]
   simp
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
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem valueStep_polynomial : PolyBound valueStepRealizer := by
   unfold valueStepRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair
     (polynomial_comp (linear_polynomial (linear_pair linear_snd linear_snd)) BinaryGcd.nat_add_polynomial)
     (linear_polynomial (linear_comp linear_fst boolNat_linear))) BinaryGcd.nat_add_polynomial
 
 theorem value_drop_le (A : List Bool) (k : ℕ) : value (A.drop k)≤ value A := by
   induction k generalizing A with
   | zero => rfl
   | succ k ih =>
     cases A with
     | nil => simp [value]
     | cons b A => rw [List.drop_succ_cons]; exact (ih A).trans (by dsimp only [value]; omega)
 theorem valuePrefix (A : List Bool) (j : ℕ) :
     (A.reverse.take j).foldl (fun v b => valueStep (b,v)) 0≤ value A := by
   rw [valueFold,Nat.mul_zero,Nat.add_zero,List.reverse_take,List.reverse_reverse,List.length_reverse]
   exact value_drop_le A _

theorem valueInitial_polynomial : PolyBound valueInitial := polynomial_pair reverse_polynomial (linear_polynomial (linear_constant (0 : ℕ)))
 theorem value_time : ∃ C q : ℕ,0< C ∧ ∀ A : List Bool,
     valueRealizer.time A≤ C*(value A+A.length+1)^q := by
   obtain ⟨C,q,hC,hR⟩ := valueStep_polynomial
   obtain ⟨I,p,hI,hinit⟩ := valueInitial_polynomial
   let F := C*17^q+2000
   let e := p+q+3
   refine ⟨I*5^p+F+100,e,by dsimp [F]; positivity,?_⟩
   intro A
   let z := value A+A.length+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hL : A.length≤ z := by dsimp [z]; omega
   have hV : value A≤ z := by dsimp [z]; omega
   have hvolA := BinaryAdder.volume_bits A
   have hprefix : ∀j,j≤ A.reverse.length → volume ((A.reverse.take j).foldl (fun v b => valueStep (b,v)) 0)≤12*z := by
     intro j _
     have hh := valuePrefix A j
     simp only [volume_nat]
     omega
   have hfold := bit_fold_envelope valueStepRealizer C q (fun x => (hR x).1) A.reverse 0 z hz
     (by simpa only [List.length_reverse] using hL) (by rw [volume_reverse]; omega) hprefix
   have hp : z^p≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hq : z^(q+2)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hze : z≤ z^e := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by dsimp [e]; omega : 1≤ e)
   have hi : valueInitial.time A≤ I*5^p*z^e := by
     have hh := ((hinit A).1).trans (Nat.mul_le_mul_left I (Nat.pow_le_pow_left (show volume A+1≤5*z by omega) p))
     simp only [mul_pow] at hh
     exact hh.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (I*5^p) hp)
   have hf := hfold.trans (Nat.mul_le_mul_left F hq)
   have hcopy : 10*(volume (A.reverse,(0 : ℕ))+1)≤100*z^e := by
     simp only [volume_pair,volume_nat,volume_reverse]
     omega
   have heq : valueRealizer.time A=valueInitial.time A+valueStepRealizer.fold.time (A.reverse,0)+10*(volume (A.reverse,(0 : ℕ))+1) := by
     dsimp only [valueRealizer]
     simp only [Realizer.time_congr,Realizer.time_comp,Function.comp_apply]
   rw [heq]
   change _≤(I*5^p+F+100)*z^e
   nlinarith only [hi,hf,hcopy]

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
open OAI.ThreeMachine.StackCompiler
variable {α γ : Type} [Coding α] [Coding γ]

theorem selectSingleton_polynomial {p : α×γ → Bool} {P : Realizer p} (hP : PolyBound P) : PolyBound (selectSingleton P) := by
   have hn : Linear (Realizer.nil : Realizer (fun _ : α×γ => ([] : List α))) :=
     linear_of _ 3 (by omega) (fun _ => by change 2≤ _; omega) (fun _ => by simp; omega)
   exact polynomial_comp (polynomial_pair hP (linear_polynomial linear_id))
     (polynomial_choose (linear_polynomial (linear_comp (linear_pair linear_fst hn) linear_cons)) (linear_polynomial hn))

theorem filterEnvironment_polynomial {p : α×γ → Bool} {P : Realizer p} (hP : PolyBound P) : PolyBound (filterEnvironment P) := by
   unfold filterEnvironment
   apply polynomial_congr
   exact polynomial_comp (polynomial_mapEnvironment (selectSingleton_polynomial hP)) flattenList_polynomial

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

theorem headNat_linear : Linear headNat := by
   refine linear_of _ 3 (by omega) (fun L => by change volume L+2≤ _; omega) ?_
   intro L
   cases L with
   | nil => simp
   | cons a L => simp only [List.headD_cons,volume_cons]; omega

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

theorem nonemptyNatList_linear : Linear nonemptyNatList := by
   apply linear_bool _ 10000
   intro L
   exact Realizer.time_test_le (fun L : List ℕ => !L.isEmpty) (by intro L; cases L <;> rfl) L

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
 
 theorem signedFractionValue_code (q : RationalCode) : signedFractionValue (codeWords q)=q.value := by
   simp only [signedFractionValue,codeWords,signedValue_encode,value_natBits,RationalCode.value]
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

theorem vectorSub_polynomial : PolyBound vectorSubRealizer :=
   polynomial_comp vectorPairs_polynomial (polynomial_mapList canonicalSub_polynomial)

theorem vectorSub_ofFn {n : ℕ} (a b : Fin n → SignedWords) :
     vectorSub (List.ofFn a,List.ofFn b)=List.ofFn (fun i => canonicalSub (a i,b i)) := by
   rw [vectorSub,vectorPairs_ofFn,List.map_ofFn]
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

end EdgeSublinearMWIS.Main.RawStack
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

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem natPred_linear : Linear Realizer.pred := by
   refine linear_of _ 3 (by omega) ?_ ?_
   · intro n
     change volume n+2≤ _
     omega
   · intro n
     have h:=Nat.pred_le n
     simp only [volume_nat]
     omega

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
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

theorem represents_lookup {n : ℕ} (A : SignedVector) (x : Vec n) (h : RepresentsVector A x)
     (i : Fin n) (default : SignedWords) :
     0< value ((A.drop i.val).headD default).2.2 ∧
       (signedFractionValue ((A.drop i.val).headD default):ℝ)=x i := by
   obtain ⟨a,rfl,ha,hv⟩ := h
   rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_ofFn]
   simp only [i.isLt,dif_pos,Option.getD_some]
   exact ⟨ha i,hv i⟩

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]
 theorem volume_pair_eta {β γ : Type} [Coding β] [Coding γ] (s : β×γ) : volume s=volume s.1+volume s.2+1 := by cases s;exact volume_pair _ _

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem readWord_rest_volume (L : List Bool) : volume (readWord L).2≤ volume L := by
   have hh := readWord_volume L
   have hp := volume_pos (readWord L).1
   omega
 
 theorem readRational_rest_volume (L : List Bool) : volume (readRational L).2≤ volume L := by
   exact (readWord_rest_volume (readWord L.tail).2).trans ((readWord_rest_volume L.tail).trans (tailList_volume L))

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem readMany_remaining_volume (n : ℕ) (L : List Bool) : volume (readMany n L).2≤ volume L := by
   have h (j : ℕ) (s : BatchState) : volume (batchStep^[j] s).1≤ volume s.1 := by
     induction j with
     | zero => exact le_rfl
     | succ j ih =>
       rw [Function.iterate_succ_apply']
       exact (readRational_rest_volume (batchStep^[j] s).1).trans ih
   exact h n (L,[])

theorem readMatrixRow_polynomial : PolyBound readMatrixRow := polynomial_comp
   (linear_polynomial (linear_pair linear_fst (linear_comp linear_snd linear_fst))) readMany_polynomial

theorem readMatrixStep_polynomial : PolyBound readMatrixStepRealizer := polynomial_pair
   (linear_polynomial linear_fst)
   (polynomial_pair (polynomial_comp readMatrixRow_polynomial (linear_polynomial linear_snd))
     (polynomial_comp (polynomial_pair (polynomial_comp readMatrixRow_polynomial (linear_polynomial linear_fst))
       (linear_polynomial (linear_comp linear_snd linear_snd))) (linear_polynomial linear_cons)))

 theorem readMatrix_iterate_bound (C q : ℕ)
     (hrow : ∀ n L,volume (readMany n L).1≤ C*(volume n+volume L+2)^q)
     (s : MatrixReadState) (j : ℕ) :
     (readMatrixStep^[j] s).1=s.1 ∧ volume (readMatrixStep^[j] s).2.1≤ volume s.2.1 ∧
       volume (readMatrixStep^[j] s)≤ volume s+j*(C*(volume s.1+volume s.2.1+2)^q+1) := by
   induction j with
   | zero => simp
   | succ j ih =>
     let t := readMatrixStep^[j] s
     have hr := readMany_remaining_volume t.1 t.2.1
     have he := hrow t.1 t.2.1
     have he' : volume (readMany t.1 t.2.1).1≤ C*(volume s.1+volume s.2.1+2)^q := by
       rw [ih.1] at he ⊢
       exact he.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left ih.2.1 _) _) q))
     rw [Function.iterate_succ_apply']
     refine ⟨ih.1,hr.trans ih.2.1,?_⟩
     have hi := ih.2.2
     have ht : volume t=volume t.1+volume t.2.1+volume t.2.2+2 := by rw [volume_pair_eta t,volume_pair_eta t.2]; omega
     have hn : volume (readMatrixStep t)=volume t.1+volume (readMany t.1 t.2.1).2+
         volume (readMany t.1 t.2.1).1+volume t.2.2+3 := by simp only [readMatrixStep,volume_pair,volume_cons]; omega
     change volume (readMatrixStep t)≤ _
     nlinarith

 theorem readMatrix_iterate_polynomial : PolyBound readMatrixStepRealizer.iterate := by
   obtain ⟨C,q,hC,hR⟩ := readMany_polynomial
   have hrow : ∀ n L,volume (readMany n L).1≤ C*(volume n+volume L+2)^q := by
     intro n L
     have h := (hR (n,L)).2
     rw [volume_pair_eta (readMany n L)] at h
     simp only [volume_pair] at h
     have heq : volume n+volume L+1+1=volume n+volume L+2 := by omega
     rw [heq] at h
     omega
   apply polynomial_iterate_growth readMatrixStep_polynomial (C+10) (q+2)
   intro s j
   have h := (readMatrix_iterate_bound C q hrow s j).2.2
   let z := volume s+j+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hs : volume s≤ z := by dsimp [z]; omega
   have hj : j≤ z := by dsimp [z]; omega
   have hbase : volume s.1+volume s.2.1+2≤ z := by
     dsimp [z]
     rw [volume_pair_eta s,volume_pair_eta s.2]
     omega
   have hq := Nat.pow_le_pow_left hbase q
   have h1 : 1≤ z^q := one_le_pow₀ hz
   have hm := Nat.mul_le_mul hj (show C*(volume s.1+volume s.2.1+2)^q+1≤(C+1)*z^q by nlinarith)
   have he : z*((C+1)*z^q)=(C+1)*z^(q+1) := by rw [pow_succ]; ring
   rw [he] at hm
   have hp : z^(q+1)≤ z^(q+2) := Nat.pow_le_pow_right hz (by omega)
   have hl : z≤ z^(q+2) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+2)
   change volume (readMatrixStep^[j] s)≤(C+10)*z^(q+2)
   nlinarith [Nat.mul_le_mul_left (C+1) hp]

theorem readMatrixRows_polynomial : PolyBound readMatrixRowsRealizer := polynomial_comp
   (polynomial_comp (linear_polynomial (linear_pair linear_fst (linear_pair linear_fst
     (linear_pair linear_snd (linear_constant ([] : List (List SignedWords))))))) readMatrix_iterate_polynomial)
   (polynomial_pair (polynomial_comp (linear_polynomial (linear_comp linear_snd linear_snd)) reverse_polynomial_generic)
     (linear_polynomial (linear_comp linear_snd linear_fst)))

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLBounds

theorem serializeRow_polynomial : PolyBound serializeRowRealizer := by
   unfold serializeRowRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_mapList rationalBits_polynomial) flattenList_polynomial

theorem serializePayload_polynomial : PolyBound serializePayloadRealizer := by
   unfold serializePayloadRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_mapList serializeRow_polynomial) flattenList_polynomial

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem readMatrixStep_codes (n : ℕ) (rows : List (List RationalCode))
     (hlen : ∀ row∈rows,row.length=n) (rest : List Bool) (acc : List SignedVector) :
     readMatrixStep^[rows.length] (n,(rows.flatMap (fun row => row.flatMap RationalCode.bits)++rest,acc))=
       (n,(rest,(rows.map (List.map codeWords)).reverse++acc)) := by
   induction rows generalizing acc with
   | nil => simp
   | cons row rows ih =>
     have hr := hlen row (by simp)
     have hs : ∀ a∈rows,a.length=n := by intro a ha; exact hlen a (by simp [ha])
     rw [List.length_cons,Function.iterate_succ_apply]
     simp only [List.flatMap_cons,List.append_assoc,readMatrixStep]
     rw [← hr,readMany_codes,hr]
     rw [ih hs,List.map_cons,List.reverse_cons]
     simp only [List.append_assoc,List.singleton_append]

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

 theorem scalarOne_value : signedFractionValue scalarOne=1 := by simp [scalarOne,unsignedInteger_value,value]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem rationalCode_value (q : ℚ) : (rationalCode q).value=q := Rat.num_div_den q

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

 theorem fractionValue_abs (s : SignedWords) : fractionValue s.2=|signedFractionValue s| := by
   rcases s with ⟨b,N,D⟩
   cases b <;> simp [fractionValue,signedFractionValue,signedValue,abs_div,
     abs_of_nonneg (Nat.cast_nonneg (value N): (0:ℚ)≤ value N),
     abs_of_nonneg (Nat.cast_nonneg (value D): (0:ℚ)≤ value D)]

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

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem phaseInitialRaw_polynomial : PolyBound phaseInitialRawRealizer := polynomial_pair
   (polynomial_comp (linear_polynomial (linear_pair linear_id (linear_constant scalarOne))) matrixDiagonal_polynomial)
   (polynomial_comp (linear_polynomial (linear_pair linear_id (linear_constant signedZero))) replicateList_polynomial)

theorem phaseInitial_polynomial : PolyBound phaseInitialRealizer := polynomial_pair
   (linear_polynomial (linear_pair linear_id (linear_constant (0:ℕ))))
   (polynomial_comp phaseInitialRaw_polynomial normalizeEllipsoidState_polynomial)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem zeroWord_iff (A : List Bool) : (trim A).isEmpty=true ↔ value A=0 := by
   constructor
   · intro h
     have hn : trim A=[] := List.isEmpty_iff.mp h
     rw [← trim_value,hn]
     rfl
   · intro h
     by_cases hn : trim A=[]
     · simp [hn]
     · have hp := BinaryGcd.value_positive (trim A) (trim_idem A) hn
       rw [trim_value,h] at hp
       omega

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem wordNonzero_polynomial : PolyBound wordNonzeroRealizer := polynomial_comp
   (polynomial_comp (linear_polynomial (linear_comp linear_snd linear_fst)) trim_polynomial) (linear_polynomial nonempty_linear)
 theorem wordNonzero_correct (s : SignedWords) (hd : 0 < value s.2.2) :
     wordNonzero s=true ↔ signedFractionValue s≠0 := by
   have hdQ : (value s.2.2:ℚ)≠0 := by exact_mod_cast (ne_of_gt hd)
   have hn : signedFractionValue s=0 ↔ value s.2.1=0 := by
     rcases s with ⟨b,N,D⟩
     cases b <;> simp [signedFractionValue,signedValue,div_eq_zero_iff,hdQ]
   have hz := zeroWord_iff s.2.1
   cases hb : (trim s.2.1).isEmpty <;> simp_all [wordNonzero]

theorem nonzeroCoordinate_polynomial : PolyBound nonzeroCoordinateRealizer := polynomial_comp
   (polynomial_comp (linear_polynomial (linear_pair linear_snd linear_fst)) (lookupList_polynomial signedZero)) wordNonzero_polynomial

theorem nonzeroIndices_polynomial : PolyBound nonzeroIndicesRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp listLength_polynomial range_polynomial) (linear_polynomial linear_id))
   (filterEnvironment_polynomial nonzeroCoordinate_polynomial)

theorem findNonzero_polynomial : PolyBound findNonzeroRealizer := polynomial_comp
   nonzeroIndices_polynomial (linear_polynomial (linear_pair nonemptyNatList_linear headNat_linear))
 theorem nonzeroIndices_mem {n : ℕ} (ps : SignedVector) (p : Fin n → ℚ)
     (hps : RepresentsVector ps (rationalVector p)) (i : ℕ) :
     i∈nonzeroIndices ps ↔ ∃ j : Fin n,i=j.val ∧ p j≠0 := by
   have hn : ps.length=n := by obtain ⟨words,rfl,hD,hv⟩ := hps; simp
   simp only [nonzeroIndices,List.mem_filter,List.mem_range,hn]
   constructor
   · rintro ⟨hi,h⟩
     have hh := represents_lookup ps (rationalVector p) hps ⟨i,hi⟩ signedZero
     have hv : signedFractionValue ((ps.drop i).headD signedZero)=p ⟨i,hi⟩ := Rat.cast_injective (α:=ℝ) hh.2
     exact ⟨⟨i,hi⟩,rfl,by rw [←hv]; exact (wordNonzero_correct _ hh.1).mp h⟩
   · rintro ⟨j,rfl,hj⟩
     have hh := represents_lookup ps (rationalVector p) hps j signedZero
     have hv : signedFractionValue ((ps.drop j.val).headD signedZero)=p j := Rat.cast_injective (α:=ℝ) hh.2
     exact ⟨j.isLt,(wordNonzero_correct _ hh.1).mpr (by rwa [hv])⟩
 theorem findNonzero_correct {n : ℕ} (ps : SignedVector) (p : Fin n → ℚ)
     (hps : RepresentsVector ps (rationalVector p)) (hp : p≠0) :
     (findNonzero ps).1=true ∧ ∃ j : Fin n,(findNonzero ps).2=j.val ∧ p j≠0 := by
   have hne : nonzeroIndices ps≠[] := by
     intro he
     apply hp
     funext j
     by_contra hj
     have hm := (nonzeroIndices_mem ps p hps j.val).mpr ⟨j,rfl,hj⟩
     rw [he] at hm; cases hm
   have hm : (nonzeroIndices ps).headD 0∈nonzeroIndices ps := by
     cases he : nonzeroIndices ps with
     | nil => exact (hne he).elim
     | cons a xs => simp
   refine ⟨?_,(nonzeroIndices_mem ps p hps _).mp hm⟩
   cases he : nonzeroIndices ps with
   | nil => exact (hne he).elim
   | cons a xs => simp [findNonzero,he]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

theorem polynomial_expanded {f : α → β} {R : Realizer f} (hR : PolyBound R) (N : α → ℕ) : Expanded R N := by
   obtain ⟨C,q,hC,hR⟩ := hR
   refine ⟨C,q,hC,?_⟩
   intro x
   have hp := Nat.pow_le_pow_left (show volume x+1≤ volume x+N x+1 by omega) q
   exact ⟨(hR x).1.trans (Nat.mul_le_mul_left C hp),(hR x).2.trans (Nat.mul_le_mul_left C hp)⟩
 theorem expanded_comp {f : α → β} {g : β → γ} {R : Realizer f} {S : Realizer g} {N : α → ℕ}
     (hR : Expanded R N) (hS : PolyBound S) : Expanded (R.comp S) N := by
   obtain ⟨C,q,hC,hR⟩ := hR
   obtain ⟨D,r,hD,hS⟩ := hS
   refine ⟨C+D*(C+1)^r+10*(C+1),q+q*r,by positivity,?_⟩
   intro x
   let z := volume x+N x+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hp : 1≤ z^q := one_le_pow₀ hz
   have h1 := hR x
   change R.time x≤ C*z^q ∧ volume (f x)≤ C*z^q at h1
   have h2 := hS (f x)
   have hv : volume (f x)+1≤(C+1)*z^q := by nlinarith
   have hVp := Nat.pow_le_pow_left hv r
   rw [mul_pow,← pow_mul] at hVp
   have hq := Nat.pow_le_pow_right hz (show q≤ q+q*r by omega)
   have hr := Nat.pow_le_pow_right hz (show q*r≤ q+q*r by omega)
   have ht1 := h1.1.trans (Nat.mul_le_mul_left C hq)
   have ht2 := h2.1.trans (Nat.mul_le_mul_left D hVp)
   have ht2 := ht2.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+1)^r) hr)
   have hc := (Nat.mul_le_mul_left 10 hv).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (10*(C+1)) hq)
   have ho := h2.2.trans (Nat.mul_le_mul_left D hVp)
   have ho := ho.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+1)^r) hr)
   constructor
   · rw [Realizer.time_comp]
     change _≤(C+D*(C+1)^r+10*(C+1))*z^(q+q*r)
     nlinarith only [ht1,ht2,hc]
   · change volume (g (f x))≤(C+D*(C+1)^r+10*(C+1))*z^(q+q*r)
     have hcoef : D*(C+1)^r≤ C+D*(C+1)^r+10*(C+1) := by omega
     exact ho.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (z^(q+q*r)) hcoef)
 theorem polynomial_comp_expanded {f : α → β} {g : β → γ} {R : Realizer f} {S : Realizer g} {N : β → ℕ}
     (hR : PolyBound R) (hS : Expanded S N) : Expanded (R.comp S) (N ∘ f) := by
   obtain ⟨C,q,hC,hR⟩ := hR
   obtain ⟨D,r,hD,hS⟩ := hS
   let e := q+(q+1)*r+1
   refine ⟨C+D*(C+2)^r+10*(C+1),e,by positivity,?_⟩
   intro x
   let z := volume x+N (f x)+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hN : N (f x)≤ z := by dsimp [z]; omega
   have hp := Nat.pow_le_pow_left (show volume x+1≤ z by dsimp [z]; omega) q
   have h1 := hR x
   have ht : R.time x≤ C*z^q := h1.1.trans (Nat.mul_le_mul_left C hp)
   have hv : volume (f x)≤ C*z^q := h1.2.trans (Nat.mul_le_mul_left C hp)
   have hq : z^q≤ z^(q+1) := Nat.pow_le_pow_right hz (by omega)
   have hze : z≤ z^(q+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+1)
   have hv' := hv.trans (Nat.mul_le_mul_left C hq)
   have hbase : volume (f x)+N (f x)+1≤(C+2)*z^(q+1) := by nlinarith
   have h2 := hS (f x)
   have hbp := Nat.pow_le_pow_left hbase r
   rw [mul_pow,← pow_mul] at hbp
   have hqe : z^q≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hre : z^((q+1)*r)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have ht1 := ht.trans (Nat.mul_le_mul_left C hqe)
   have ht2 := h2.1.trans (Nat.mul_le_mul_left D hbp)
   have ht2 := ht2.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+2)^r) hre)
   have ho := h2.2.trans (Nat.mul_le_mul_left D hbp)
   have ho := ho.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+2)^r) hre)
   have hv1 : volume (f x)+1≤(C+1)*z^q := by have hh := one_le_pow₀ hz (n:=q); nlinarith
   have hc := (Nat.mul_le_mul_left 10 hv1).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (10*(C+1)) hqe)
   constructor
   · rw [Realizer.time_comp]
     change _≤(C+D*(C+2)^r+10*(C+1))*z^e
     nlinarith only [ht1,ht2,hc]
   · change volume (g (f x))≤(C+D*(C+2)^r+10*(C+1))*z^e
     have hcoef : D*(C+2)^r≤ C+D*(C+2)^r+10*(C+1) := by omega
     exact ho.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (z^e) hcoef)

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]
 theorem expanded_pair {f : α → β} {g : α → γ} {R : Realizer f} {S : Realizer g} {N : α → ℕ}
     (hR : Expanded R N) (hS : Expanded S N) : Expanded (R.pair S) N := by
   obtain ⟨C,q,hC,hR⟩ := hR
   obtain ⟨D,r,hD,hS⟩ := hS
   refine ⟨21*C+21*D+40,q+r+1,by positivity,?_⟩
   intro x
   let z := volume x+N x+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hq : z^q≤ z^(q+r+1) := Nat.pow_le_pow_right hz (by omega)
   have hr : z^r≤ z^(q+r+1) := Nat.pow_le_pow_right hz (by omega)
   have hv : volume x+1≤ z^(q+r+1) := (show volume x+1≤ z by dsimp [z]; omega).trans
     (by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+r+1))
   have h1 := hR x
   have h2 := hS x
   change R.time x≤ C*z^q ∧ volume (f x)≤ C*z^q at h1
   change S.time x≤ D*z^r ∧ volume (g x)≤ D*z^r at h2
   have ht1 := h1.1.trans (Nat.mul_le_mul_left C hq)
   have ht2 := h2.1.trans (Nat.mul_le_mul_left D hr)
   have ho1 := h1.2.trans (Nat.mul_le_mul_left C hq)
   have ho2 := h2.2.trans (Nat.mul_le_mul_left D hr)
   constructor
   · rw [Realizer.time_pair]
     change _≤(21*C+21*D+40)*z^(q+r+1)
     nlinarith only [ht1,ht2,ho1,ho2,hv]
   · change volume (f x,g x)≤(21*C+21*D+40)*z^(q+r+1)
     rw [volume_pair]
     nlinarith only [ho1,ho2,hv]
end EdgeSublinearMWIS.Main.RealizerBounds

namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]
 theorem expanded_comp_expanded {f : α → β} {g : β → γ} {R : Realizer f} {S : Realizer g}
     {N : α → ℕ} {M : β → ℕ} (hR : Expanded R N) (hS : Expanded S M) :
     Expanded (R.comp S) (fun x => N x+M (f x)) := by
   obtain ⟨C,q,hC,hR⟩ := hR
   obtain ⟨D,r,hD,hS⟩ := hS
   let e := q+(q+1)*r+1
   refine ⟨C+D*(C+2)^r+10*(C+1),e,by positivity,?_⟩
   intro x
   let z := volume x+(N x+M (f x))+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hM : M (f x)≤ z := by dsimp [z]; omega
   have hp := Nat.pow_le_pow_left (show volume x+N x+1≤ z by dsimp [z]; omega) q
   have h1 := hR x
   have ht : R.time x≤ C*z^q := h1.1.trans (Nat.mul_le_mul_left C hp)
   have hv : volume (f x)≤ C*z^q := h1.2.trans (Nat.mul_le_mul_left C hp)
   have hq : z^q≤ z^(q+1) := Nat.pow_le_pow_right hz (by omega)
   have hze : z≤ z^(q+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+1)
   have hv' := hv.trans (Nat.mul_le_mul_left C hq)
   have hbase : volume (f x)+M (f x)+1≤(C+2)*z^(q+1) := by nlinarith
   have h2 := hS (f x)
   have hbp := Nat.pow_le_pow_left hbase r
   rw [mul_pow,← pow_mul] at hbp
   have hqe : z^q≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hre : z^((q+1)*r)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have ht1 := ht.trans (Nat.mul_le_mul_left C hqe)
   have ht2 := h2.1.trans (Nat.mul_le_mul_left D hbp)
   have ht2 := ht2.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+2)^r) hre)
   have ho := h2.2.trans (Nat.mul_le_mul_left D hbp)
   have ho := ho.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (D*(C+2)^r) hre)
   have hv1 : volume (f x)+1≤(C+1)*z^q := by have hh := one_le_pow₀ hz (n:=q); nlinarith
   have hc := (Nat.mul_le_mul_left 10 hv1).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (10*(C+1)) hqe)
   constructor
   · rw [Realizer.time_comp]
     change _≤(C+D*(C+2)^r+10*(C+1))*z^e
     nlinarith only [ht1,ht2,hc]
   · change volume (g (f x))≤(C+D*(C+2)^r+10*(C+1))*z^e
     exact ho.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (z^e) (show D*(C+2)^r≤ C+D*(C+2)^r+10*(C+1) by omega))
end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem value_expanded : Expanded valueRealizer value := by
   obtain ⟨C,q,hC,hT⟩ := value_time
   refine ⟨C+3,q+1,by omega,?_⟩
   intro A
   let z := volume A+value A+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hl := bits_length_volume A
   have hbase : value A+A.length+1≤ z := by dsimp [z]; omega
   have hp : z^q≤ z^(q+1) := Nat.pow_le_pow_right hz (by omega)
   have ht := (hT A).trans ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q)).trans (Nat.mul_le_mul_left C hp))
   have hv : value A+1≤ z^(q+1) := (show value A+1≤ z by dsimp [z]; omega).trans
     (by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+1))
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume (value A)≤(C+3)*z^(q+1)
     rw [volume_nat]
     nlinarith

theorem readUnboundedNatural_expanded : Expanded readUnboundedNaturalRealizer (fun L => value (readWord L).1) :=
   polynomial_comp_expanded readWord_polynomial (expanded_pair
     (polynomial_comp_expanded (linear_polynomial linear_fst) value_expanded)
     (polynomial_expanded (linear_polynomial linear_snd) (fun s : List Bool×List Bool => value s.1)))
 theorem readUnboundedNatural_encoded (n : ℕ) (rest : List Bool) : readUnboundedNatural (encodeNat n++rest)=(n,rest) := by
   simp only [readUnboundedNatural,readWord_encoded,value_natBits]
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 theorem rationalCode_bits (q : ℚ) : (rationalCode q).bits=encodeRat q := rfl

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical BigOperators
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open InverseMath GLS.EllipsoidSequence GLS.EllipsoidRounding GLS.Cast

 theorem phaseInitial_correct (n : ℕ) :
     (phaseInitial n).1=(n,0) ∧
       RepresentsMatrix (phaseInitial n).2.1 (1:Matrix (Fin n) (Fin n) ℚ) ∧
       RepresentsVector (phaseInitial n).2.2 (rationalVector (0:Fin n → ℚ)) ∧
       (∀ row∈(phaseInitial n).2.1,VectorCanonical row) ∧ VectorCanonical (phaseInitial n).2.2 := by
   have hm := matrixDiagonal_correct n scalarOne scalarOne_den
   rw [scalarOne_value,one_smul] at hm
   have hv : RepresentsVector (List.replicate n signedZero) (rationalVector (0:Fin n → ℚ)) := by
     refine ⟨fun _ => signedZero,?_,fun _ => zero_denpos,?_⟩
     · simp
     · intro i; simp only [zero_value,rationalVector,WithLp.ofLp_toLp,Pi.zero_apply,Rat.cast_zero]
   have hM := normalizeMatrix_rep hm
   have hV := normalizeVector_rep hv
   exact ⟨rfl,hM.1,hV.1,hM.2,hV.2⟩

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical BigOperators
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open GLS.EllipsoidSequence

theorem findNonzero_true_iff {n : ℕ} (ps : SignedVector) (p : Fin n → ℚ)
     (hps : RepresentsVector ps (rationalVector p)) : (findNonzero ps).1=true ↔ p≠0 := by
   constructor
   · intro hflag hp
     have he : nonzeroIndices ps=[] := by
       apply List.eq_nil_iff_forall_not_mem.mpr
       intro i hi
       obtain ⟨j,hj,hpj⟩ := (nonzeroIndices_mem ps p hps i).mp hi
       apply hpj
       rw [hp,Pi.zero_apply]
     simp only [findNonzero,he,List.isEmpty_nil,Bool.not_true] at hflag
     contradiction
   · intro hp
     exact (findNonzero_correct ps p hps hp).1

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical BigOperators
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack

theorem rationalWords_rep {n : ℕ} (a : Fin n → ℚ) : RepresentsVector (rationalWords a) (rationalVector a) := by
   refine ⟨fun i => codeWords (rationalCode (a i)),rfl,?_,?_⟩
   · intro i
     change 0 < value (natBits (a i).den)
     rw [value_natBits]
     exact (a i).den_pos
   · intro i
     rw [signedFractionValue_code,rationalCode_value]
     rfl

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical BigOperators
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack

 theorem serializeRationalVector_rep {n : ℕ} (xs : SignedVector) (a : Fin n → ℚ)
     (hx : RepresentsVector xs (rationalVector a)) : serializeRow xs=vectorBits a := by
   obtain ⟨words,rfl,hD,hv⟩ := hx
   have hval (i : Fin n) : signedFractionValue (words i)=a i := Rat.cast_injective (α:=ℝ) (hv i)
   simp only [serializeRow,List.flatMap_def,List.map_ofFn,vectorBits]
   congr 1
   congr 1
   funext i
   have hh := rationalBits_correct (words i).1 (words i).2.1 (words i).2.2 (hD i)
   change rationalBits (words i)=encodeRat (signedFractionValue (words i)) at hh
   simpa only [Function.comp_apply,hval i] using hh
 theorem rationalVectorCode_bits {n : ℕ} (a : Fin n → ℚ) :
     (List.ofFn (fun i => rationalCode (a i))).flatMap RationalCode.bits=vectorBits a := by
   simp only [List.flatMap_def,List.map_ofFn,Function.comp_def,rationalCode_bits,vectorBits]

end EdgeSublinearMWIS.Main.RawStack
end
end

section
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
namespace EdgeSublinearMWIS.Main.RawStack

theorem canonical_value_injective (A B : List Bool) (hA : trim A=A) (hB : trim B=B) (h : value A=value B) : A=B := by
   rw [canonical_eq_natBits A hA,canonical_eq_natBits B hB,h]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

theorem capStep_first (b : Bool) (v c : ℕ) : (capStep (b,(v,c))).1≤ c := Nat.min_le_left _ _
 theorem capFold_second (L : List Bool) (v c : ℕ) :
     (L.foldl (fun s b => capStep (b,s)) (v,c)).2=c := by
   induction L generalizing v with
   | nil => rfl
   | cons b L ih => exact ih _
 theorem capFold_bound (L : List Bool) (v c : ℕ) :
     (L.foldl (fun s b => capStep (b,s)) (v,c)).1≤ v+c := by
   cases L with
   | nil => simp
   | cons b L =>
     have h (L : List Bool) (v : ℕ) (hv : v≤ c) : (L.foldl (fun s b => capStep (b,s)) (v,c)).1≤ c := by
       induction L generalizing v with
       | nil => exact hv
       | cons b L ih => exact ih _ (capStep_first b v c)
     exact (h L _ (capStep_first b v c)).trans (by omega)

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem nat_le_polynomial : PolyBound Realizer.le := by
   refine ⟨1000000001,2,by omega,?_⟩
   rintro ⟨a,b⟩
   have ht := Realizer.time_le_le a b
   have hbase : a+b+1≤ volume (a,b)+1 := by simp only [volume_pair,volume_nat]; omega
   have hp := Nat.pow_le_pow_left hbase 2
   have hv := volume_bool (decide (a≤ b))
   have hz : 1≤(volume (a,b)+1)^2 := one_le_pow₀ (by omega)
   constructor
   · exact ht.trans ((Nat.mul_le_mul_left 1000000000 hp).trans (Nat.mul_le_mul_right _ (by omega)))
   · change volume (decide (a≤ b))≤ _
     omega
 
 theorem min_polynomial : PolyBound minRealizer := by
   unfold minRealizer
   apply polynomial_congr
   exact polynomial_comp (polynomial_pair nat_le_polynomial (linear_polynomial linear_id))
     (polynomial_choose (linear_polynomial linear_fst) (linear_polynomial linear_snd))

theorem capStep_polynomial : PolyBound capStepRealizer := by
   have hc : PolyBound capCurrent := linear_polynomial (linear_comp linear_snd linear_fst)
   have hl : PolyBound capLimit := linear_polynomial (linear_comp linear_snd linear_snd)
   have hn : PolyBound capNext := by
     unfold capNext
     apply polynomial_congr
     exact polynomial_comp (polynomial_pair (polynomial_comp (polynomial_pair hc hc) BinaryGcd.nat_add_polynomial)
       (linear_polynomial (linear_comp linear_fst boolNat_linear))) BinaryGcd.nat_add_polynomial
   exact polynomial_pair (polynomial_comp (polynomial_pair hl hn) min_polynomial) hl

 theorem capFold_volume (L : List Bool) (v c : ℕ) :
     volume (L.foldl (fun s b => capStep (b,s)) (v,c))≤2*v+4*c+3 := by
   have h1 := capFold_bound L v c
   have h2 := capFold_second L v c
   change volume ((L.foldl (fun s b => capStep (b,s)) (v,c)).1,
     (L.foldl (fun s b => capStep (b,s)) (v,c)).2)≤ _
   simp only [volume_pair,volume_nat,h2]
   omega
 theorem cap_fold_polynomial : PolyBound capStepRealizer.fold := by
   obtain ⟨C,q,hC,hR⟩ := capStep_polynomial
   refine ⟨C*17^q+2010,q+2,by positivity,?_⟩
   rintro ⟨L,v,c⟩
   let z := volume (L,(v,c))+1
   have hz : 1≤ z := by dsimp [z]; omega
   have hL := bits_length_volume L
   have hsmall : v+c+L.length+1≤ z := by dsimp [z]; simp only [volume_pair,volume_nat]; omega
   have hvol : ∀j,j≤ L.length → volume ((L.take j).foldl (fun s b => capStep (b,s)) (v,c))≤12*z := by
     intro j _
     have hh := capFold_volume (L.take j) v c
     omega
   have ht := bit_fold_envelope capStepRealizer C q (fun x => (hR x).1) L (v,c) z hz
     (by omega) (by dsimp [z]; simp only [volume_pair]; omega) hvol
   have hv := hvol L.length le_rfl
   rw [List.take_length] at hv
   have hp : z≤ z^(q+2) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ q+2)
   constructor
   · exact ht.trans (Nat.mul_le_mul_right _ (by omega))
   · change volume (L.foldl (fun s b => capStep (b,s)) (v,c))≤ _
     exact hv.trans ((Nat.mul_le_mul_left 12 hp).trans (Nat.mul_le_mul_right _ (by omega)))

theorem cappedValue_polynomial : PolyBound cappedValueRealizer :=
   polynomial_comp (polynomial_comp (polynomial_pair (polynomial_comp (linear_polynomial linear_fst) reverse_polynomial)
     (polynomial_pair (linear_polynomial (linear_constant (0 : ℕ))) (linear_polynomial linear_snd))) cap_fold_polynomial)
     (linear_polynomial linear_fst)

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
 
 theorem naturalCode_polynomial : PolyBound naturalCodeRealizer := by
   unfold naturalCodeRealizer
   apply polynomial_congr
   exact polynomial_comp naturalWord_polynomial prefix_polynomial

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem readNatural_polynomial : PolyBound readNaturalRealizer :=
   polynomial_pair (polynomial_comp (polynomial_pair (polynomial_comp readWord_polynomial (linear_polynomial linear_fst))
     (polynomial_comp BinaryGcd.wordLength_polynomial (linear_polynomial succ_linear))) cappedValue_polynomial)
     (polynomial_comp readWord_polynomial (linear_polynomial linear_snd))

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

end EdgeSublinearMWIS.Main.RawStack
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration

noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
abbrev W := List Bool
structure Fast {A B : Type} [Coding A] [Coding B] (f : A→B) where
  machine : Realizer f
  ok : PolyBound machine
def Fast.thenP {A B C : Type} [Coding A] [Coding B] [Coding C] {f : A→B} {g : B→C}
    (p : Fast f) (q : Fast g) : Fast (g ∘ f) := ⟨p.machine.comp q.machine,polynomial_comp p.ok q.ok⟩
def Fast.pairP {A B C : Type} [Coding A] [Coding B] [Coding C] {f : A→B} {g : A→C}
    (p : Fast f) (q : Fast g) : Fast (fun x=>(f x,g x)) := ⟨p.machine.pair q.machine,polynomial_pair p.ok q.ok⟩
def fstP {A B : Type} [Coding A] [Coding B] : Fast (Prod.fst : A×B→A) :=
  ⟨Realizer.fst,linear_polynomial linear_fst⟩
def sndP {A B : Type} [Coding A] [Coding B] : Fast (Prod.snd : A×B→B) :=
  ⟨Realizer.snd,linear_polynomial linear_snd⟩
def headU (w : W) := ((w.takeWhile id).length,w.drop ((w.takeWhile id).length+1))
def headUProgram : Fast headU := ⟨leadingRealizer.pair skipPrefixRealizer,polynomial_pair leading_polynomial skipPrefix_polynomial⟩

def idP {A : Type} [Coding A] : Fast (id : A→A) := ⟨Realizer.id,linear_polynomial linear_id⟩
def constP {A B : Type} [Coding A] [Coding B] (b : B) : Fast (fun _ : A=>b) :=
  ⟨Realizer.constant b,linear_polynomial (linear_constant b)⟩
def Fast.selectP {A B : Type} [Coding A] [Coding B] {f g : A→B} (p : Fast f) (q : Fast g) :
    Fast (fun x : Bool×A=>if x.1 then f x.2 else g x.2) :=
  ⟨p.machine.choose q.machine,polynomial_choose p.ok q.ok⟩
def Fast.extP {A B : Type} [Coding A] [Coding B] {f g : A→B} (p : Fast f) (h : ∀ a, f a=g a) :
    Fast g := ⟨p.machine.congr h,polynomial_congr p.machine h p.ok⟩
abbrev Rep {n : ℕ} (a : SignedVector) (q : Fin n→ℚ) := RepresentsVector a (rationalVector q)

def delta (p : SignedVector×SignedVector) : SignedVector := vectorSub p
def idx (L : SignedVector) := (findNonzero L).2
def mag (L : SignedVector) : SignedWords := (false,((L.drop (idx L)).headD signedZero).2)
def divideRows (x : SignedVector×SignedWords) := x.1.map (fun a=>canonicalDiv (a,x.2))
def normCut (a : SignedVector) := divideRows (a,mag a)
def magP : Fast mag := by
  let i : Fast idx := (⟨findNonzeroRealizer,findNonzero_polynomial⟩ : Fast findNonzero).thenP sndP
  let x := (idP.pairP i).thenP (⟨lookupList signedZero,lookupList_polynomial signedZero⟩ :
    Fast (fun s : SignedVector×ℕ=>(s.1.drop s.2).headD signedZero))
  exact (constP false).pairP (x.thenP sndP)
def normP : Fast normCut :=
  (idP.pairP magP).thenP ⟨mapEnvironment canonicalDivRealizer,polynomial_mapEnvironment canonicalDiv_polynomial⟩

theorem subRep {n : ℕ} {P Y : SignedVector} {p y : Fin n→ℚ} (hP : Rep P p) (hY : Rep Y y) :
    Rep (vectorSub (P,Y)) (p-y) := by
  have h:=represents_sub hP hY
  have e : rationalVector p - rationalVector y = rationalVector (p-y) := by ext i; simp [rationalVector]
  rwa [e] at h

theorem dotRep {n : ℕ} {C P : SignedVector} {c p : Fin n→ℚ} (hc : Rep C c) (hp : Rep P p) :
    0 < value (signedDot (C,P)).2.2 ∧ signedFractionValue (signedDot (C,P)) = c ⬝ᵥ p := by
  obtain ⟨a,rfl,ha,va⟩:=hc
  obtain ⟨b,rfl,hb,vb⟩:=hp
  have hh:=signedDot_ofFn a b ha hb
  refine ⟨hh.1,hh.2.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg₂ (· * ·) (Rat.cast_injective (α:=ℝ) (va i)) (Rat.cast_injective (α:=ℝ) (vb i))

def signP : Fast rationalSign := by
  have h : PolyBound signRealizer := polynomial_comp
    (polynomial_pair (linear_polynomial linear_fst)
      (polynomial_comp (polynomial_comp (linear_polynomial (linear_comp linear_snd linear_fst)) trim_polynomial)
        (linear_polynomial nonempty_linear))) (linear_polynomial linear_and)
  exact ⟨_,h⟩
theorem signOK (a : SignedWords) (h : 0<value a.2.2) :
    rationalSign a=decide (signedFractionValue a<0) := by
  obtain ⟨b,N,D⟩:=a
  apply Bool.eq_iff_iff.mpr
  rw [rational_sign b N D h]
  simp [signedFractionValue,Rat.num_neg] <;> constructor
  · intro hneg; exact decide_eq_true hneg
  · intro hneg; exact of_decide_eq_true hneg

def firstIndex {n : ℕ} (q : Fin n→ℚ) :=
  (List.finRange n).find? (fun j=>decide (q j≠0))

theorem firstOK {n : ℕ} (L : SignedVector) (q : Fin n→ℚ) (h : Rep L q) :
    (nonzeroIndices L).head? = (firstIndex q).map Fin.val := by
  have hl : L.length=n := by obtain ⟨a,rfl,_,_⟩ := h; simp
  have test (i : Fin n) : nonzeroCoordinate (i.val,L) = decide (q i≠0) := by
    have hv:=represents_lookup L (rationalVector q) h i signedZero
    have hw : signedFractionValue ((L.drop i.val).headD signedZero)=q i := Rat.cast_injective (α:=ℝ) hv.2
    apply Bool.eq_iff_iff.mpr
    simpa only [nonzeroCoordinate,wordNonzero_correct _ hv.1,hw,decide_eq_true_eq]
  have eqr : (List.finRange n).map Fin.val=List.range n := by
    apply List.ext_getElem <;> simp
  simp only [nonzeroIndices,hl,← eqr,List.filter_map,firstIndex,←List.head?_filter]
  have hp : (fun x : Fin n => nonzeroCoordinate (x.val,L))=(fun x=>decide (q x≠0)) := funext test
  simp [Function.comp_def,hp]
theorem normOK {n : ℕ} (L : SignedVector) (q : Fin n→ℚ) (h : Rep L q) (i : Fin n)
    (hi : firstIndex q = some i) :
    Rep (normCut L) (fun j=>q j/|q i|) := by
  have a := firstOK L q h
  rw [hi] at a
  have he : idx L = i.val := by simp [idx,findNonzero,List.headD_eq_head?_getD,a]
  have raw := represents_lookup L (rationalVector q) h i signedZero
  let z := (L.drop i.val).headD signedZero
  have hz : signedFractionValue z=q i := Rat.cast_injective (α:=ℝ) raw.2
  have nz : q i≠0 := by simpa [firstIndex] using List.find?_some hi
  have hn := signed_num_positive_of_nonzero z (by rwa [hz])
  have vm : signedFractionValue (mag L)=|q i| := by
    rw [←hz,←fractionValue_abs]
    simp [mag,he,z,signedFractionValue,signedValue,fractionValue]
  have hm : 0<value (mag L).2.1 := by simpa only [mag,he,z] using hn
  obtain ⟨a,ha,hD,hv⟩:=h
  refine ⟨fun j=>canonicalDiv (a j,mag L),?_,fun j=>canonicalDiv_denpos _ _ (hD j) hm,?_⟩
  · simp [normCut,divideRows,ha,List.map_ofFn,Function.comp_def]
  · intro j
    have hv' : signedFractionValue (a j)=q j := Rat.cast_injective (α:=ℝ) (hv j)
    change ((signedFractionValue _ : ℚ):ℝ)=((q j/|q i|:ℚ):ℝ)
    rw [canonicalDiv_value _ _ (hD j) hm,hv',vm]

end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
def un (k : ℕ) := List.replicate k true++[false]
lemma unaryReads (n : ℕ) (w : W) : headU (un n++w)=(n,w) := by
  have ht : ∀ k, ((List.replicate k true ++ false::w).takeWhile id) = List.replicate k true := by
    intro k; induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ,ih]
  simp [headU,un,List.append_assoc,ht,List.drop_append]
lemma bitsEq (n : ℕ) : natBits n = n.bits := by
  have h : (fun b : Bool => (cond b (1:ℕ) 0 == 1)) = id := by funext b; cases b <;> rfl
  simp [natBits,Nat.digits_two_eq_bits,List.map_map,Function.comp_def,h]
lemma ratEq (x : ℚ) : EdgeSublinearMWIS.Main.encodeRat x = ExponomialAssortment.FPTAS.encodeRat x := by
  simp [EdgeSublinearMWIS.Main.encodeRat,EdgeSublinearMWIS.Main.encodeInt,EdgeSublinearMWIS.Main.encodeNat,
    ExponomialAssortment.FPTAS.encodeRat,ExponomialAssortment.FPTAS.encodeInt,ExponomialAssortment.FPTAS.encodeNat,bitsEq]
lemma vecEq {n : ℕ} (z : Fin n→ℚ) : vectorBits z = HMBinPacking.encVec z := by
  simp [vectorBits,HMBinPacking.encVec,ratEq]
def matWire {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) := (List.ofFn (fun i=>HMBinPacking.encVec (A i))).flatten
def wordsMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) := List.ofFn (fun i=>rationalWords (A i))
lemma matrixRep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : RepresentsMatrix (wordsMat A) A :=
  ⟨_,rfl,fun i=>rationalWords_rep (A i)⟩
lemma readsVec {n : ℕ} (z : Fin n→ℚ) (tail : W) :
    readMany n (HMBinPacking.encVec z++tail)=(rationalWords z,tail) := by
  have h:=readMany_codes (List.ofFn (fun i=>rationalCode (z i))) tail
  simpa [rationalVectorCode_bits,vecEq,rationalWords,Function.comp_def] using h
lemma readsMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (tail : W) :
    readMatrixRows (n,matWire A++tail)=(wordsMat A,tail) := by
  let rows := List.ofFn (fun i : Fin n=>List.ofFn (fun j : Fin n=>rationalCode (A i j)))
  have hl : ∀ r∈rows,r.length=n := by simp [rows]
  have h:=readMatrixStep_codes n rows hl tail []
  have eqw : rows.flatMap (fun r=>r.flatMap RationalCode.bits)=matWire A := by
    simp [rows,List.flatMap_def,List.map_ofFn,Function.comp_def,matWire,←vecEq,vectorBits,rationalCode_bits]
  have eqr : rows.map (List.map codeWords) = wordsMat A := by simp [rows,wordsMat,rationalWords,Function.comp_def]
  rw [eqw,eqr,show rows.length=n by simp [rows]] at h
  simp [readMatrixRows,h]
lemma matOutput {n : ℕ} (bs : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ)
    (h : RepresentsMatrix bs A) : bs.flatMap serializeRow=matWire A := by
  obtain ⟨rows,rfl,hr⟩:=h
  simp only [List.flatMap_def,List.map_ofFn,Function.comp_def,matWire]
  congr 1; congr 1; funext i
  exact (serializeRationalVector_rep _ _ (hr i)).trans (vecEq _)

def Fast.join {A : Type} [Coding A] {f g : A→W} (p : Fast f) (q : Fast g) :
    Fast (fun x=>f x++g x) := (p.pairP q).thenP ⟨appendBits,appendBits_polynomial⟩
def Fast.pushBit {A : Type} [Coding A] {f : A→W} (p : Fast f) (b : Bool) : Fast (fun x=>b::f x) :=
  ((constP b).pairP p).thenP ⟨Realizer.cons,linear_polynomial linear_cons⟩
def unaryP : Fast un := ((⟨replicateTrue,replicateTrue_polynomial⟩ : Fast (fun k=>List.replicate k true)).join
  (constP [false]))
def quote (x : W) := x.flatMap (fun b=>[true,b])++[false]
def quoteP : Fast quote := by
  let one : Fast (fun b : Bool=>[true,b]) :=
    ((idP.pairP (constP ([]:W))).thenP (⟨Realizer.cons,linear_polynomial linear_cons⟩ : Fast (fun s : Bool×W=>s.1::s.2))).pushBit true
  let mapped : Fast (fun q : W=>q.map (fun b=>[true,b])) := ⟨mapList one.machine,polynomial_mapList one.ok⟩
  exact ((mapped.thenP ⟨flattenList,flattenList_polynomial⟩).join (constP [false])).extP
    (by intro x; simp [quote,List.flatMap_def,Function.comp_def])
def vecW : Fast serializeRow := ⟨serializeRowRealizer,serializeRow_polynomial⟩
def matW : Fast (fun s : SignedMatrix=>s.flatMap serializeRow) := ⟨serializePayloadRealizer,serializePayload_polynomial⟩
end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

abbrev encR := ExponomialAssortment.FPTAS.encodeRat
def getFlag : Fast (fun L : W => L.headD false) := ⟨BinaryAdder.headBit,linear_polynomial BinaryAdder.headBit_linear⟩
def tailP : Fast (fun L : W=> L.tail) := ⟨BinaryAdder.tailBits,linear_polynomial BinaryAdder.tailBits_linear⟩
def positiveN : Fast (fun n=> (un n).headD false) := unaryP.thenP getFlag
def bigN (n : ℕ) := (un n).tail.headD false
def bigP : Fast bigN := (unaryP.thenP tailP).thenP getFlag
theorem bigFlag {n : ℕ} (hn : 2≤n) : bigN n=true := by
  obtain ⟨j,rfl⟩ : ∃ j,n=j+2 := ⟨n-2,by omega⟩
  simp [bigN,un,List.replicate_succ]

def lineContext (second : Bool) (y : W) := false::second::y
def lineAsk (α : ℚ) (second : Bool) (y : W) :=
  false::(quote (encR α) ++ lineContext second y)
def lineCut (α : ℚ) (w : W) := true::false::(encR α++w)
def lineStart (s : ℕ×(ℕ×W)) := if (un s.1).headD false then lineAsk 1 false s.2.2 else [true,true]
def lineAskP (q : ℚ) (b : Bool) : Fast (lineAsk q b) :=
  ((constP (quote (encR q))).join ((idP.pushBit b).pushBit false)).pushBit false
def lineStartP : Fast lineStart := by
  let r : Fast (fun s : ℕ×(ℕ×W)=>lineAsk 1 false s.2.2) := (sndP.thenP sndP).thenP (lineAskP 1 false)
  exact ((fstP.thenP positiveN).pairP idP).thenP (r.selectP (constP [true,true]))
def firstRat (w : W) := (readRational w).1
def readRatP : Fast firstRat := (⟨readRationalRealizer,readRational_polynomial⟩ : Fast readRational).thenP fstP
def rawLess (x : SignedWords×SignedWords) := rationalSign (canonicalSub x)
def ltP : Fast rawLess := (⟨canonicalSubRealizer,canonicalSub_polynomial⟩ : Fast canonicalSub).thenP signP
def lineResponse (s : W×W) :=
  let y := s.1.tail.tail
  let z := s.2
  if s.1.tail.headD false then
    if rawLess (firstRat y,firstRat z) then lineCut (-1) (rationalBits (signedFractionNeg (firstRat z))) else [true,true]
  else if rawLess (firstRat z,firstRat y) then lineCut 1 z else lineAsk (-1) true y
def lineCutP (u : ℚ) : Fast (lineCut u) := (((constP (encR u)).join idP).pushBit false).pushBit true
def lineRespP : Fast lineResponse := by
  let y : Fast (fun s : W×W=>s.1.tail.tail) := (fstP.thenP tailP).thenP tailP
  let p : Fast (Prod.snd : W×W→W) := sndP
  let yr := y.thenP readRatP
  let pr := p.thenP readRatP
  let lt1 := (pr.pairP yr).thenP ltP
  let lt2 := (yr.pairP pr).thenP ltP
  let neg := (pr.thenP (⟨_,signedFractionNeg_polynomial⟩ : Fast signedFractionNeg)).thenP (⟨_,rationalBits_polynomial⟩ : Fast rationalBits)
  let lo := (lt2.pairP idP).thenP ((neg.thenP (lineCutP (-1))).selectP (constP [true,true]))
  let hi := (lt1.pairP idP).thenP ((p.thenP (lineCutP 1)).selectP (y.thenP (lineAskP (-1) true)))
  let flag : Fast (fun s : W×W=>s.1.tail.headD false) := (fstP.thenP tailP).thenP getFlag
  exact (flag.pairP idP).thenP (lo.selectP hi)

theorem ratRead (x : ℚ) : firstRat (encR x)=codeWords (rationalCode x) := by
  have h:=readRational_code (rationalCode x) []
  simpa [firstRat,rationalCode_bits,ratEq,codeWords] using congrArg Prod.fst h
theorem wordOK (x : ℚ) : 0<value (firstRat (encR x)).2.2 ∧ signedFractionValue (firstRat (encR x))=x := by
  rw [ratRead]; refine ⟨?_,(signedFractionValue_code _).trans (rationalCode_value _)⟩
  change 0 < value (natBits x.den);rw [value_natBits];exact x.den_pos
theorem ltOK (x y : ℚ) : rawLess (firstRat (encR x),firstRat (encR y))=decide (x<y) := by
  have hx:=wordOK x;have hy:=wordOK y
  rw [rawLess,signOK _ (canonicalSub_denpos _ _ hx.1 hy.1)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,canonicalSub_value _ _ hx.1 hy.1,hx.2,hy.2,sub_neg]
theorem negOK (x : ℚ) : rationalBits (signedFractionNeg (firstRat (encR x)))=encR (-x) := by
  let w:=signedFractionNeg (firstRat (encR x))
  have h : 0<value w.2.2 := (wordOK x).1
  have hz : signedFractionValue w= -x := (signedFractionNeg_value _).trans (congrArg Neg.neg (wordOK x).2)
  have corr (s : SignedWords) (hd : 0<value s.2.2) : rationalBits s=encR (signedFractionValue s) := by
    obtain ⟨b,N,D⟩:=s;exact (rationalBits_correct b N D hd).trans (ratEq _)
  exact (corr w h).trans (congrArg encR hz)
theorem lineHi (y z : ℚ) : lineResponse (lineContext false (encR y),encR z) =
    (if z<y then lineCut 1 (encR z) else lineAsk (-1) true (encR y)) := by
  simp [lineResponse,lineContext,ltOK]
theorem lineLo (y z : ℚ) : lineResponse (lineContext true (encR y),encR z) =
    (if y<z then lineCut (-1) (encR (-z)) else [true,true]) := by
  simp [lineResponse,lineContext,ltOK,negOK]

end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

def Fast.plus {A : Type} [Coding A] {f g : A→ℕ} (p : Fast f) (q : Fast g) :
    Fast (fun x=>f x+g x) := (p.pairP q).thenP ⟨Realizer.add,BinaryGcd.nat_add_polynomial⟩
theorem natProductBound : PolyBound naturalProductRealizer := by
  unfold naturalProductRealizer
  apply polynomial_congr
  exact polynomial_comp (polynomial_comp (polynomial_comp
    (polynomial_pair (linear_polynomial linear_fst) (polynomial_comp (linear_polynomial linear_snd) replicateTrue_polynomial))
    replicateList_polynomial) flattenList_polynomial) listLength_polynomial
def Fast.times {A : Type} [Coding A] {f g : A→ℕ} (p : Fast f) (q : Fast g) :
    Fast (fun x=>f x*g x) := (p.pairP q).thenP ⟨naturalProductRealizer,natProductBound⟩

def available (w : W×W) := if w.1.isEmpty then w.2 else []
def flagP : Fast (fun w : W×W=>w.1.isEmpty) := by
  let h : Fast (fun w : W=> !w.isEmpty) := ⟨nonemptyBits,linear_polynomial nonempty_linear⟩
  exact ((fstP.thenP h).thenP (⟨Realizer.not,linear_polynomial linear_not⟩ : Fast Bool.not)).extP (by simp)
def availableP : Fast available := (flagP.pairP idP).thenP (sndP.selectP (constP []))
end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

theorem natEq (n : ℕ) : EdgeSublinearMWIS.Main.encodeNat n=ExponomialAssortment.FPTAS.encodeNat n := by
  simp [EdgeSublinearMWIS.Main.encodeNat,ExponomialAssortment.FPTAS.encodeNat,bitsEq]
end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

open OAI.ExactQuantumFactoring.BitStackProgram
def frame (x y : W) := quote x++y
def width (x y : W) := prefixBits x++y
def writer : Procedure (prodCode (id : W→W) (id : W→W)) (fun z : W×W=>width z.1 z.2) id := by
  let l : Procedure (prodCode (id : W→W) (id : W→W)) id (fun z=>List.replicate z.1.length true) :=
    (Procedure.length.comp (Procedure.first (id : W→W) (id : W→W))).result (fun _=>rfl)
  let pre : Procedure (id : W→W) id (fun w=>false::w) := (Procedure.prepend id [false]).result (fun _=>rfl)
  let b := pre.comp Procedure.append
  let p := Procedure.append.comp (l.pair b)
  exact p.result (fun z=>by simp [l,b,width,prefixBits,Function.comp_def,List.append_assoc])
theorem frameLengths (x y : W) : (frame x y).length=(width x y).length := by
  have h : (x.flatMap (fun b=>[true,b])).length = 2*x.length := by
    induction x with
    | nil => simp
    | cons a w ih => simp [ih]; omega
  simp [frame,width,quote,prefixBits,h]; omega
end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler Matrix
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open EdgeSublinearMWIS.Main.GLS.EllipsoidCenter EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
noncomputable section
namespace PackingPolarBits
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

open HMBinPacking
theorem natSize (z : ℕ) : (ExponomialAssortment.FPTAS.encodeNat z).length=2*z.size+1 := by simp [ExponomialAssortment.FPTAS.encodeNat,Nat.size_eq_bits_len]; omega
theorem ratSize (z : ℚ) : (ExponomialAssortment.FPTAS.encodeRat z).length=2*z.num.natAbs.size+2*z.den.size+3 := by
  simp [ExponomialAssortment.FPTAS.encodeRat,ExponomialAssortment.FPTAS.encodeInt,natSize]; omega
theorem polyPower (p : Polynomial ℕ) : ∃ k : ℕ, ∀ s : ℕ, 2 ≤ s → p.eval s ≤ s^k := by
  induction p using Polynomial.induction_on' with
  | monomial i c =>
    refine ⟨c+i,?_⟩; intro s hs
    have hc : c ≤ s^c := (Nat.le_of_lt (Nat.lt_two_pow_self)).trans (Nat.pow_le_pow_left hs _)
    simpa [Polynomial.eval_monomial,pow_add] using Nat.mul_le_mul_right (s^i) hc
  | add p q hp hq =>
    obtain ⟨i,hi⟩:=hp;obtain ⟨j,hj⟩:=hq
    refine ⟨max i j+1,?_⟩; intro s hs
    have a := (hi s hs).trans (Nat.pow_le_pow_right (by omega : 1 ≤ s) (le_max_left i j))
    have b := (hj s hs).trans (Nat.pow_le_pow_right (by omega : 1 ≤ s) (le_max_right i j))
    rw [Polynomial.eval_add,pow_succ]
    exact (Nat.add_le_add a b).trans (by simpa [Nat.mul_two] using Nat.mul_le_mul_left (s^max i j) hs)

end PackingPolarBits
end
end

section
open OAI.ThreeMachine.StackCompiler OAI.ExactQuantumFactoring.BitStackProgram
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RealizerBounds EdgeSublinearMWIS.Main.RawStack PackingPolarBits
noncomputable section
namespace PackingCompiled
abbrev W := List Bool
theorem realizeFrame (controller : W→W) (magnitude : W→ℕ) (ctrlR : Realizer controller)
    (ctrlBound : Expanded ctrlR magnitude) : ∃ (C : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ (x y : W) (S : ℕ),
    (frame x y).length + magnitude (width x y) ≤ S →
    HMBinPacking.OutputsWithin C (frame x y) (controller (width x y)) (p.eval S) ∧ (controller (width x y)).length ≤ p.eval S := by
  obtain ⟨U,hu⟩:=BinaryTM2.run_bitstack_procedure writer
  obtain ⟨P,F,hF,hP⟩:=EdgeSublinearMWIS.Main.realizer_native_program controller ctrlR
  obtain ⟨C,hC⟩:=BinaryTM2.compose_outputs_within U P.machine
  obtain ⟨K,e,hK,hR⟩:=ctrlBound
  let p : Polynomial ℕ := writer.bound+1+
    Polynomial.C F*(Polynomial.C (2*K)*(4*Polynomial.X+2)^e+Polynomial.X+1)+2*(Polynomial.X+1)+Polynomial.C K*(4*Polynomial.X+2)^e
  refine ⟨C,p,?_⟩
  intro x y S hS
  let z:=width x y
  have hlen : z.length=(frame x y).length := (frameLengths x y).symm
  have hs : z.length+magnitude z ≤ S := by rwa [hlen]
  have hlen' : z.length ≤ S := by omega
  have hh:=hu (x,y)
  change HMBinPacking.OutputsWithin U (frame x y) z (writer.bound.eval (frame x y).length+1) at hh
  obtain ⟨out⟩:=hP z
  have bound:=hR z
  have hvol:=BinaryAdder.volume_bits z
  have hp : (volume z+magnitude z+1)^e ≤ (4*S+2)^e := Nat.pow_le_pow_left (by omega) e
  have ht1:=bound.1.trans (Nat.mul_le_mul_left K hp)
  have ht2:=(bits_length_volume _).trans (bound.2.trans (Nat.mul_le_mul_left K hp))
  have htime : ctrlR.time z+z.length+(controller z).length+1 ≤ 2*K*(4*S+2)^e+S+1 := by rw [Nat.mul_assoc]; omega
  have hn : HMBinPacking.OutputsWithin P.machine z (controller z) (F*(2*K*(4*S+2)^e+S+1)) :=
    ⟨{out with steps_le_m:=out.steps_le_m.trans (Nat.mul_le_mul_left F htime)}⟩
  obtain ⟨a⟩:=hC _ _ _ _ _ hh hn
  have hu' := Procedure.eval_nat_mono writer.bound (show (frame x y).length≤S by omega)
  change writer.bound.eval (frame x y).length ≤ writer.bound.eval S at hu'
  refine ⟨⟨{a with steps_le_m:=a.steps_le_m.trans ?_}⟩,?_⟩ <;>
    simp only [p,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_pow]
  · omega
  · change (controller z).length ≤ _
    omega

end PackingCompiled
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits
noncomputable section
namespace PackingInstanceTape
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
abbrev W := List Bool
abbrev en := ExponomialAssortment.FPTAS.encodeNat
abbrev er := ExponomialAssortment.FPTAS.encodeRat
def field := prefixBits
def afterNat (w : W) := (readWord w).2
def skipNs (n : ℕ) (w : W) := afterNat^[n] w
def listP : Fast (fun L : W=>L.length) := ⟨listLength,listLength_polynomial⟩
def readP : Fast readWord := ⟨readWordRealizer,readWord_polynomial⟩
def afterP : Fast afterNat := readP.thenP sndP
def skipP : Fast (fun s : ℕ×W=>skipNs s.1 s.2) :=
  ⟨afterP.machine.iterate,polynomial_iterate afterP.ok 0 (fun x=> by simpa [afterNat] using readWord_rest_volume x)⟩
def atWord (w : W) (i : ℕ) := (readWord (skipNs i w)).1
def atP : Fast (fun x : W×ℕ=>atWord x.1 x.2) :=
  (((sndP.pairP fstP).thenP skipP).thenP readP).thenP fstP
def dropEnd (w rest : W) := (w.reverse.drop rest.length).reverse
def trimSuffixP : Fast (fun x : W×W=>dropEnd x.1 x.2) := by
  let rev : Fast (List.reverse : W→W):=⟨Realizer.reverse,reverse_polynomial⟩
  exact (((fstP.thenP rev).pairP (sndP.thenP listP)).thenP
    (⟨dropList,dropList_polynomial⟩ : Fast (fun x : W×ℕ=>x.1.drop x.2))).thenP rev
theorem dropCorrect (w r : W) : dropEnd (w++r) r=w := by simp [dropEnd,List.reverse_append,List.drop_append]
theorem readOne (n : ℕ) (w : W) : readWord (ExponomialAssortment.FPTAS.encodeNat n++w)=(natBits n,w) := by
  rw [←PackingPolarBits.natEq];exact readWord_encoded _ _
theorem readDim (n : ℕ) (w : W) : readUnboundedNatural (ExponomialAssortment.FPTAS.encodeNat n++w)=(n,w) := by
  rw [←PackingPolarBits.natEq];exact readUnboundedNatural_encoded _ _
theorem skipList (xs : List ℕ) (w : W) : skipNs xs.length (xs.flatMap en++w)=w := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    simp only [List.length_cons,skipNs,Function.iterate_succ_apply,List.flatMap_cons,List.append_assoc,
      afterNat,en,readOne,Prod.snd]
    exact ih
theorem natVecFlat {n : ℕ} (x : Fin n→ℕ) : (List.ofFn x).flatMap en=encodeNatVec x := by
  simp [encodeNatVec,List.flatMap_def,List.map_ofFn,Function.comp_def]
theorem skipNatVec {n : ℕ} (x : Fin n→ℕ) (w : W) : skipNs n (encodeNatVec x++w)=w := by
  simpa [natVecFlat] using skipList (List.ofFn x) w
theorem wordAtList (xs : List ℕ) (w : W) (i : ℕ) (hi : i<xs.length) :
    atWord (xs.flatMap en++w) i=natBits xs[i] := by
  induction xs generalizing i with
  | nil=>simp at hi
  | cons a xs ih=>
    cases i with
    | zero=>simp [atWord,skipNs,List.append_assoc,en,readOne]
    | succ i=>
      simp only [List.flatMap_cons,List.append_assoc,atWord,skipNs,Function.iterate_succ_apply,
        afterNat,en,readOne,Prod.snd,List.getElem_cons_succ]
      exact ih i (by simpa using hi)
theorem wordAtVec {n : ℕ} (x : Fin n→ℕ) (w : W) (i : Fin n) :
    atWord (encodeNatVec x++w) i.val=natBits (x i) := by
  simpa [natVecFlat] using wordAtList (List.ofFn x) w i.val (by simp)

abbrev Header := W×(ℕ×W)
def header (w : W) : Header := let b:=readWord w; (b.1,readUnboundedNatural b.2)
def headerR : Realizer header := (readWordRealizer.comp Realizer.fst).pair
  ((readWordRealizer.comp Realizer.snd).comp readUnboundedNaturalRealizer)
def fieldMagnitude (w : W) := value (readWord (afterNat w)).1
theorem headerBound : Expanded headerR fieldMagnitude := by
  apply expanded_pair (polynomial_expanded (polynomial_comp readWord_polynomial (linear_polynomial linear_fst)) _)
  exact polynomial_comp_expanded (polynomial_comp readWord_polynomial (linear_polynomial linear_snd)) readUnboundedNatural_expanded
abbrev Input := ℕ×(W×(W×(W×(W×(W×W)))))
-- d, binary capacity, start of item sizes, start of item counts, binary bin count, instance prefix, remaining input.
def parts (p : W×Header) : Input :=
  let sz:=p.2.2.2
  let mult:=skipNs p.2.2.1 sz
  let b:=readWord (skipNs p.2.2.1 mult)
  (p.2.2.1,(p.2.1,(sz,(mult,(b.1,(dropEnd p.1 b.2,b.2))))))
def partsP : Fast parts := by
  let n : Fast (fun p : W×Header=>p.2.2.1) := (sndP.thenP sndP).thenP fstP
  let B : Fast (fun p : W×Header=>p.2.1) := sndP.thenP fstP
  let sz : Fast (fun p : W×Header=>p.2.2.2) := (sndP.thenP sndP).thenP sndP
  let mult := (n.pairP sz).thenP skipP
  let b := ((n.pairP mult).thenP skipP).thenP readP
  let inst := (fstP.pairP (b.thenP sndP)).thenP trimSuffixP
  exact n.pairP (B.pairP (sz.pairP (mult.pairP ((b.thenP fstP).pairP (inst.pairP (b.thenP sndP))))))
def parse (w : W) := parts (w,header w)
def parseR : Realizer parse := (Realizer.id.pair headerR).comp partsP.machine
theorem parseBound : Expanded parseR fieldMagnitude :=
  expanded_comp (expanded_pair (polynomial_expanded (linear_polynomial linear_id) _) headerBound) partsP.ok
def expected (I : Instance) (rest : W) : Input :=
  let mult:=encodeNatVec I.a++en I.b++rest
  (I.d,(natBits I.B,(encodeNatVec I.s++mult,(mult,(natBits I.b,(encodeInstance I,rest))))))
theorem headerCorrect (I : Instance) (rest : W) :
    header (encodeInstance I++rest)=(natBits I.B,(I.d,encodeNatVec I.s++encodeNatVec I.a++en I.b++rest)) := by
  simp only [header,encodeInstance,en,List.append_assoc,readOne,readDim]
theorem fieldCost (I : Instance) (rest : W) : fieldMagnitude (encodeInstance I++rest)=I.d := by
  have e:=congrArg (fun h : Header=>h.2.1) (headerCorrect I rest)
  simpa only [header,readUnboundedNatural,afterNat,fieldMagnitude] using e
theorem parseCorrect (I : Instance) (rest : W) : parse (encodeInstance I++rest)=expected I rest := by
  simp only [parse,headerCorrect,parts,expected,List.append_assoc,skipNatVec,en,readOne,Prod.fst,Prod.snd,dropCorrect]

end PackingInstanceTape
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingResidueBits
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

abbrev W := List Bool
def cleanDen (s : SignedWords) :=
  if !(trim s.2.2).isEmpty then s else signedZero
def cleanP : Fast cleanDen := by
  let dn : Fast (fun s : SignedWords=>s.2.2) := sndP.thenP sndP
  let good := (dn.thenP (⟨trimRealizer,trim_polynomial⟩ : Fast trim)).thenP
    (⟨nonemptyBits,linear_polynomial nonempty_linear⟩ : Fast (fun w : W => !w.isEmpty))
  exact (good.pairP idP).thenP (idP.selectP (constP signedZero))
def canon (input : ℕ×W) := serializeRow ((readMany input.1 input.2).1.map cleanDen)
def canonP : Fast canon := ((((⟨readManyRealizer,readMany_polynomial⟩ : Fast (fun s : ℕ×W=>readMany s.1 s.2)).thenP fstP).thenP
  (⟨mapList cleanP.machine,polynomial_mapList cleanP.ok⟩ : Fast (fun v : SignedVector=>v.map cleanDen))).thenP vecW)
theorem cleanValid (s : SignedWords) (hd : 0<value s.2.2) : cleanDen s=s := by
  have h : (trim s.2.2).isEmpty=false := by
    cases h : (trim s.2.2).isEmpty
    · rfl
    · exact False.elim ((Nat.ne_of_gt hd) ((zeroWord_iff _).mp h))
  simp [cleanDen,h]
theorem cleanPos (s : SignedWords) : 0<value (cleanDen s).2.2 := by
  by_cases h : 0<value s.2.2
  · simpa [cleanValid s h] using h
  · have z:=(zeroWord_iff s.2.2).mpr (by omega)
    simpa [cleanDen,z] using zero_denpos
theorem readSize (n : ℕ) (w : W) : (readMany n w).1.length=n := by
  have h (i : ℕ) (s : BatchState) : (batchStep^[i] s).2.length=s.2.length+i := by
    induction i generalizing s with
    | zero=>simp
    | succ j ih=>rw [Function.iterate_succ_apply,ih];simp [batchStep];omega
  simp [readMany,h]
theorem validCanon (n : ℕ) (w : W) : ∃ u : Fin n→ℚ,canon (n,w)=encVec u := by
  let L:=(readMany n w).1.map cleanDen
  have hl : L.length=n := by simp [L,readSize]
  let a:=fun i : Fin n=>L[i.val]'(by rw [hl];exact i.isLt)
  have er : L=List.ofFn a := by apply List.ext_getElem (by simp [hl]);intro i hi hj;simp [a]
  let u:=fun i=>signedFractionValue (a i)
  have rep : Rep L u := by
    refine ⟨a,er,?_,fun i=>rfl⟩
    intro i
    obtain ⟨s,_,hs⟩:=List.mem_map.mp (show a i∈(readMany n w).1.map cleanDen from List.getElem_mem _)
    rw [←hs];exact cleanPos s
  exact ⟨u,(serializeRationalVector_rep _ _ rep).trans (vecEq _)⟩
theorem canonFixed {n : ℕ} (u : Fin n→ℚ) : canon (n,encVec u)=encVec u := by
  have h:=readsVec u [];simp only [List.append_nil] at h
  obtain ⟨ws,he,hd,hv⟩:=rationalWords_rep u
  have cl : (rationalWords u).map cleanDen=rationalWords u := by
    rw [he,List.map_ofFn];congr 1;funext i;exact cleanValid _ (hd i)
  simp only [canon,h,cl]
  exact (serializeRationalVector_rep _ _ (rationalWords_rep u)).trans (vecEq _)

def xWord (d r y : W) : SignedWords := unsignedIntegerWord (sumWords r (multiply d y))
def xWordP : Fast (fun a : W×(W×W)=>xWord a.1 a.2.1 a.2.2) := by
  let prod : Fast (fun a : W×(W×W)=>multiply a.1 a.2.2) :=
    (fstP.pairP (sndP.thenP sndP)).thenP ⟨multiplyRealizer,multiply_polynomial⟩
  let sum := ((sndP.thenP fstP).pairP prod).thenP
    (⟨sumWordsRealizer,sumWords_polynomial⟩ : Fast (fun s : W×W=>sumWords s.1 s.2))
  let pos : Fast unsignedIntegerWord := (constP false).pairP (idP.pairP (constP [true]))
  exact sum.thenP pos
def affineInput (s : W) :=
  let d:=readUnboundedNatural s
  let dword:=(readWord s).1
  let yy:=skipNs d.1 d.2
  (d.1,(dword,(d.2,yy)))
abbrev AffineData := ℕ×(W×(W×W))
def rowValue (s : ℕ×AffineData) :=
  xWord s.2.2.1 (atWord s.2.2.2.1 s.1) (atWord s.2.2.2.2 s.1)
def rowP : Fast rowValue := by
  let d : Fast (fun a : ℕ×AffineData =>a.2.2.1) := (sndP.thenP sndP).thenP fstP
  let r : Fast (fun a : ℕ×AffineData =>a.2.2.2.1) := ((sndP.thenP sndP).thenP sndP).thenP fstP
  let y : Fast (fun a : ℕ×AffineData =>a.2.2.2.2) := ((sndP.thenP sndP).thenP sndP).thenP sndP
  exact (d.pairP (((r.pairP fstP).thenP atP).pairP ((y.pairP fstP).thenP atP))).thenP xWordP
def emitAffine (s : AffineData) := serializeRow ((List.range s.1).map (fun i=>rowValue (i,s)))
def emitP : Fast emitAffine :=
  (((fstP.thenP (⟨Realizer.range,range_polynomial⟩ : Fast List.range)).pairP idP).thenP
    ⟨mapEnvironment rowP.machine,polynomial_mapEnvironment rowP.ok⟩).thenP vecW
theorem affineRep {d : ℕ} (r : Fin d→Fin d) (y : Fin d→ℕ) :
    emitAffine (affineInput (en d++encodeResidue r++encodeNatVec y))=encVec (fun i=>(((r i:ℕ)+d*y i:ℕ):ℚ)) := by
  let z:=fun i : Fin d=> ((r i:ℕ)+d*y i:ℕ)
  let a:=fun i : Fin d=>xWord (natBits d) (natBits (r i)) (natBits (y i))
  have rail : (List.range d).map (fun i=>rowValue (i,affineInput (en d++encodeResidue r++encodeNatVec y)))=List.ofFn a := by
    have hy (i : Fin d) := wordAtVec y [] i
    simp only [List.append_nil] at hy
    apply List.ext_getElem (by simp)
    intro j h1 h2
    let i : Fin d:=⟨j,by simpa using h2⟩
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    have hR : encodeResidue r=encodeNatVec (fun i=>(r i).val) := rfl
    simp only [rowValue,affineInput,List.append_assoc,←PackingPolarBits.natEq,readUnboundedNatural_encoded]
    simp only [PackingPolarBits.natEq,readOne,hR,skipNatVec]
    exact congrArg₂ (xWord (natBits d)) (wordAtVec _ _ i) (hy i)
  have rep : Rep (List.ofFn a) (fun i=>(z i:ℚ)) := by
    refine ⟨a,rfl,fun i=>unsignedInteger_den _,?_⟩
    intro i
    change ((signedFractionValue (unsignedIntegerWord _) : ℚ):ℝ)=_
    simp [a,xWord,unsignedInteger_value,sumWords_value,multiply_value,value_natBits,rationalVector,z]
  have hd : (affineInput (en d++encodeResidue r++encodeNatVec y)).1=d := by simp only [affineInput,en,List.append_assoc,readDim]
  dsimp only [emitAffine];rw [hd,rail]
  exact (serializeRationalVector_rep _ _ rep).trans (vecEq _)


end PackingResidueBits
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingResidueBits
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

abbrev PP := PackingInstanceTape.Input
def dp : Fast (fun z : PP=>z.1) := fstP
def prefixP : Fast (fun z : PP=>z.2.2.2.2.2.1) :=
  (((((sndP.thenP sndP).thenP sndP).thenP sndP).thenP sndP).thenP fstP)
def suffixP : Fast (fun z : PP=>z.2.2.2.2.2.2) :=
  (((((sndP.thenP sndP).thenP sndP).thenP sndP).thenP sndP).thenP sndP)
def dBits (z : PP) := (readWord (afterNat z.2.2.2.2.2.1)).1
def dbitsP : Fast dBits := ((prefixP.thenP PackingInstanceTape.afterP).thenP readP).thenP fstP
def packingResidue (z : PP) := dropEnd z.2.2.2.2.2.2 (skipNs z.1 z.2.2.2.2.2.2)
def pRes : Fast packingResidue :=
  (suffixP.pairP ((dp.pairP suffixP).thenP skipP)).thenP trimSuffixP
def tailOf (z : PP) := skipNs z.1 z.2.2.2.2.2.2
def tailProg : Fast tailOf := (dp.pairP suffixP).thenP skipP
def saved (z : PP) := un z.1++prefixBits (dBits z)++packingResidue z
def savedP : Fast saved := ((dp.thenP unaryP).join (dbitsP.thenP ⟨prefixRealizer,prefix_polynomial⟩)).join pRes
def request (z : PP) := z.2.2.2.2.2.1++packingResidue z++canon (z.1,tailOf z)
def requestP : Fast request := (prefixP.join pRes).join ((dp.pairP tailProg).thenP canonP)
def launch (z : PP) := false::frame (request z) (saved z)
def launchP : Fast launch := ((requestP.thenP quoteP).join savedP).pushBit false

def unaryAffine (w : W) : AffineData :=
  let n:=headU w
  let d:=readWord n.2
  (n.1,(d.1,(d.2,skipNs n.1 d.2)))
def unaryDataP : Fast unaryAffine := by
  let n:=headUProgram.thenP fstP
  let d:=(headUProgram.thenP sndP).thenP readP
  let yy:=(n.pairP (d.thenP sndP)).thenP skipP
  exact n.pairP ((d.thenP fstP).pairP ((d.thenP sndP).pairP yy))
def finish (z : W×W) := true::emitAffine (unaryAffine (z.1++z.2))
def finishP : Fast finish := (((fstP.join sndP).thenP unaryDataP).thenP emitP).pushBit true
def initOnly (z : W×W) := if z.1.isEmpty then z.2 else []
def openOnly : Fast initOnly := availableP
def preArg (w : W) := let z:=readWord w; (z,parse (initOnly z))
def preParam (w : W) := fieldMagnitude (initOnly (readWord w))
def preR : Realizer preArg := readWordRealizer.pair ((readWordRealizer.comp openOnly.machine).comp parseR)
theorem preBound : Expanded preR preParam := by
  exact expanded_pair (polynomial_expanded readWord_polynomial _) (polynomial_comp_expanded
    (polynomial_comp readWord_polynomial openOnly.ok) parseBound)
def solveCtl (w : W) := let a:=preArg w
  if a.1.1.isEmpty then launch a.2 else finish a.1
def afterCtl : Fast (fun a : (W×W)×PP=>if a.1.1.isEmpty then launch a.2 else finish a.1) :=
  ((fstP.thenP flagP).pairP idP).thenP ((sndP.thenP launchP).selectP (fstP.thenP finishP))
def solveR : Realizer solveCtl := preR.comp afterCtl.machine
theorem solveBound : Expanded solveR preParam := expanded_comp preBound afterCtl.ok

def input (I : Instance) (r : Fin I.d→Fin I.d) (w : W) := encodeInstance I++encodeResidue r++w
def context (I : Instance) (r : Fin I.d→Fin I.d) := un I.d++en I.d++encodeResidue r
theorem getDword (I : Instance) : (readWord (afterNat (encodeInstance I))).1=natBits I.d := by
  simp only [afterNat,encodeInstance,List.append_assoc,readOne]
theorem savedOk (I : Instance) (r : Fin I.d→Fin I.d) (w : W) :
    saved (expected I (encodeResidue r++w))=context I r := by
  simp only [saved,expected,dBits,getDword,packingResidue,context,encodeResidue,skipNatVec,dropCorrect,Prod.fst,Prod.snd]
  rw [prefix_natBits,PackingPolarBits.natEq]
theorem solveStart (I : Instance) (r : Fin I.d→Fin I.d) (w : W) :
    solveCtl (width [] (input I r w)) =
      false::frame (input I r (canon (I.d,w))) (context I r) := by
  simp only [solveCtl,preArg,width,readWord_prefix,List.isEmpty_nil,initOnly,if_true,input,List.append_assoc,parseCorrect,launch]
  rw [savedOk]
  simp only [request,packingResidue,tailOf,expected,Prod.fst,Prod.snd,encodeResidue,skipNatVec,dropCorrect,List.append_assoc]
theorem paramStart (I : Instance) (r : Fin I.d→Fin I.d) (w : W) : preParam (width [] (input I r w))=I.d := by
  simp only [preParam,width,readWord_prefix,initOnly,List.isEmpty_nil,if_true,input,List.append_assoc,fieldCost]
theorem ctxNonempty (I : Instance) (r : Fin I.d→Fin I.d) : (context I r).isEmpty=false := by simp [context,un]
theorem paramFinish (I : Instance) (r : Fin I.d→Fin I.d) (w : W) : preParam (width (context I r) w)=0 := by
  simp only [preParam,width,readWord_prefix,initOnly,ctxNonempty,Bool.false_eq_true,if_false]; decide
theorem solveEnd (I : Instance) (r : Fin I.d→Fin I.d) (y : Fin I.d→ℕ) :
    solveCtl (width (context I r) (encodeNatVec y))=true::encVec (fun i=>(((r i:ℕ)+I.d*y i:ℕ):ℚ)) := by
  simp only [solveCtl,preArg,width,readWord_prefix,ctxNonempty,Bool.false_eq_true,if_false,finish]
  congr 1
  rw [←affineRep r y];congr 1
  simp only [unaryAffine,context,affineInput,List.append_assoc,unaryReads,readOne,en,readDim]

end PackingResidueBits
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingResidueBits
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

theorem ratioFromWord (x : ℚ) : signedFractionValue (codeWords (rationalCode x))=x :=
  (signedFractionValue_code _).trans (rationalCode_value _)
theorem vecInj {n : ℕ} : Function.Injective (@encVec n) := by
  intro u v h
  have a:=readsVec u [];have b:=readsVec v [];simp only [List.append_nil] at a b
  rw [h,b] at a
  have he : rationalWords u=rationalWords v := (congrArg Prod.fst a).symm
  funext i
  have hu:=congrArg (fun (L : SignedVector)=>signedFractionValue ((L.drop i.val).headD signedZero)) he
  simpa [rationalWords,List.headD_eq_head?_getD,List.head?_drop,List.getElem?_ofFn,i.isLt,ratioFromWord] using hu
def point {d : ℕ} (r : Fin d→Fin d) (y : Fin d→ℕ) : Fin d→ℚ := fun i=>(((r i:ℕ)+d*y i:ℕ):ℚ)
theorem pointBound (I : Instance) (r : Fin I.d→Fin I.d) (y : Fin I.d→ℕ)
    (h : ∑ i,I.s i*((r i:ℕ)+I.d*y i)≤I.B) :
    (encVec (point r y)).length ≤ I.d*(2*I.B.size+5) ∧ (encodeNatVec y).length ≤ I.d*(2*I.B.size+1) := by
  let x:= fun i=>(r i:ℕ)+I.d*y i
  have bx (i) : x i≤I.B := by
    have hs:=Finset.single_le_sum (f:=fun i=>I.s i*x i) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    exact (Nat.le_mul_of_pos_left _ (I.s_pos i)).trans (hs.trans h)
  have byy (i) : y i≤I.B := (show y i≤x i by
    have h:=Nat.le_mul_of_pos_left (y i) I.d_pos; dsimp [x];omega).trans (bx i)
  have lu : (encVec (point r y)).length = ∑ i,(er ((x i:ℕ):ℚ)).length := by
    simp [encVec,point,x,er,List.sum_ofFn,Function.comp_def]
  have ly : (encodeNatVec y).length=∑ i,(en (y i)).length := by
    simp [encodeNatVec,en,List.sum_ofFn,Function.comp_def]
  have numLen (k : ℕ) : (er ((k:ℕ):ℚ)).length=2*k.size+5 := by
    simp [er,PackingPolarBits.ratSize,Nat.size_one]
  constructor
  · rw [lu]; apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin I.d=>2*I.B.size+5) ?_) (by simp)
    intro i _;rw [numLen];gcongr; exact Nat.size_le_size (bx i)
  · rw [ly];apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin I.d=>2*I.B.size+1) ?_) (by simp)
    intro i _; rw [show (en (y i)).length=_ from PackingPolarBits.natSize (y i)];gcongr;exact Nat.size_le_size (byy i)
theorem optAnswer (I : Instance) (r : Fin I.d→Fin I.d) (y : Fin I.d→ℕ) (u : Fin I.d→ℚ)
    (mem : (fun i=>(((r i:ℕ)+I.d*y i:ℕ):ℝ))∈Pr I r)
    (maxi : IsGreatest ((fun x : Fin I.d→ℝ=>∑ i,(u i:ℝ)*x i) '' Pr I r)
      (∑ i,(u i:ℝ)*(((r i:ℕ)+I.d*y i:ℕ):ℝ))) :
    IsOptAnswer (Pr I r) u (encVec (point r y)) := by
  refine ⟨point r y,rfl,?_,?_⟩
  · have eqn : HMBinPacking.qCast (point r y)=(fun i=>(((r i:ℕ)+I.d*y i:ℕ):ℝ)) := by funext i; simp [HMBinPacking.qCast,point]
    rw [eqn];exact mem
  · intro x hx
    simpa [point] using maxi.2 (Set.mem_image_of_mem _ hx)

end PackingResidueBits
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingResidueBits
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

open OAI.ExactQuantumFactoring.BitStackProgram
def baseCost (I : Instance) (x : ℕ) := 2^(I.d^3)*x
theorem facts (I : Instance) : 2 ≤ inputLength I ∧ I.d ≤ inputLength I ∧ I.B.size ≤ inputLength I := by
  have hs : I.d ≤ (encodeNatVec I.s).length := by
    have e : (encodeNatVec I.s).length=∑ i,(en (I.s i)).length := by simp [encodeNatVec,en,List.sum_ofFn,Function.comp_def]
    rw [e];calc
      I.d=∑ _i : Fin I.d,1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _=>by rw [show (en (I.s i)).length=_ from natSize _];omega
  simp only [inputLength,encodeInstance,List.length_append,natSize];omega
theorem residueLength (I : Instance) (r : Fin I.d→Fin I.d) :
    (encodeResidue r).length ≤ I.d*(2*I.d+1) := by
  have e : (encodeResidue r).length=∑ i,(en ((r i).val)).length := by
    simp [encodeResidue,encodeNatVec,en,List.sum_ofFn,Function.comp_def]
  rw [e]; apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin I.d=>2*I.d+1) ?_) (by simp)
  intro i _;rw [show (en (r i)).length=_ from natSize _]
  have h : (r i).val.size ≤ (r i).val := Nat.size_le.mpr Nat.lt_two_pow_self
  have hi:=(r i).isLt;omega
theorem frameSize (x y : W) : (frame x y).length=2*x.length+1+y.length := by
  rw [frameLengths];simp [width,prefixBits];omega

theorem canonicalSize : ∃ p : Polynomial ℕ,∀ (d : ℕ) (w : W) (x : ℕ), d+w.length ≤ x →
    (canon (d,w)).length ≤ p.eval x := by
  obtain ⟨K,e,hK,h⟩:=canonP.ok
  let p : Polynomial ℕ:=Polynomial.C K*(4*Polynomial.X+4)^e
  refine ⟨p,?_⟩;intro d w x hx
  have hv:=BinaryAdder.volume_bits w
  have dvol : volume (d,w)+1 ≤ 4*x+4 := by simp only [volume_pair,volume_nat];omega
  exact (bits_length_volume _).trans ((h (d,w)).2.trans (by simpa [p] using Nat.mul_le_mul_left K (Nat.pow_le_pow_left dvol e)))

theorem runOne (S : Turing.TM2ComputableAux Bool Bool) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (P : Polynomial ℕ) (a : ℕ),
      ∀ (I : Instance) (r : Fin I.d→Fin I.d) (w : W) (y : Fin I.d→ℕ) (N : ℕ),
        OutputsWithin S (input I r (canon (I.d,w))) (encodeNatVec y) N →
        let q:=input I r (canon (I.d,w))
        let st:=context I r
        let ans:=encodeNatVec y
        let b:=(input I r w).length+I.d+2*st.length+ans.length+3
        OutputsWithin M (input I r w) (encVec (point r y))
          (a*(2*(P.eval b+3*q.length+4*(st.length+ans.length)+12)+2)*(N+q.length+1)) := by
  obtain ⟨C,P,hw⟩:=PackingCompiled.realizeFrame solveCtl preParam solveR solveBound
  obtain ⟨M,a,hm⟩:=BinaryTM2.run_dialogue_with_partial_subroutine C S
  refine ⟨M,P,a,?_⟩
  intro I r w y N hs
  let inp:=input I r w
  let q:=input I r (canon (I.d,w))
  let ans:=encodeNatVec y
  let st:=context I r
  let b:=inp.length+I.d+2*st.length+ans.length+3
  let stmt:=fun i : ℕ=>if i=0 then frame [] inp else frame st ans
  have h1:=hw [] inp b (by rw [frameSize];change 2*0+1+inp.length+preParam (width [] (input I r w)) ≤ b;rw [paramStart];dsimp [b];omega)
  have h2:=hw st ans b (by rw [frameSize];change 2*st.length+1+ans.length+preParam (width (context I r) ans) ≤ b;rw [paramFinish];dsimp [b];omega)
  have he1 : solveCtl (width [] inp)=false::frame q st := solveStart I r w
  have he2 : solveCtl (width st ans)=true::encVec (point r y) := solveEnd I r y
  rw [he1] at h1;rw [he2] at h2
  apply hm (fun _=>ans) inp (encVec (point r y)) 1 (P.eval b) q.length (st.length+ans.length) N stmt (fun _=>q) (fun _=>st) rfl
  · intro i hi;have : i=0 := by omega
    subst i
    refine ⟨?_,le_rfl,by omega,by omega,hs,?_⟩
    · simpa only [stmt,if_true,frame,quote,List.append_assoc,List.singleton_append] using h1.1
    · simp [stmt,frame,quote,List.append_assoc]
  · simpa [stmt] using h2.1

theorem costs (k a : ℕ) (P E : Polynomial ℕ) :
    ∃ c : ℕ, ∀ (I : Instance) (r : Fin I.d→Fin I.d) (w : W) (y : Fin I.d→ℕ),
      let L:=inputLength I
      let U:=canon (I.d,w)
      let q:=input I r U
      let st:=context I r
      let ans:=encodeNatVec y
      let x:=L+w.length
      U.length ≤ E.eval x → ans.length ≤ I.d*(2*I.B.size+1) →
      let n:=2^(k*I.d^3)*(L+U.length)^k
      let b:=(input I r w).length+I.d+2*st.length+ans.length+3
      a*(2*(P.eval b+3*q.length+4*(st.length+ans.length)+12)+2)*(n+q.length+1) ≤ 
        2^(c*I.d^3)*x^c := by
  let X : Polynomial ℕ:=Polynomial.X
  let R:=X*(2*X+1)
  let W0:=X+R+X
  let Q:=X+R+E
  let ctx:=X+1+(2*X+1)+R
  let B:=W0+X+2*ctx+R+3
  let N:=(X*(X+E))^k
  let T:=Polynomial.C a*(2*(P.comp B+3*Q+4*(ctx+R)+12)+2)*(N+Q+1)
  obtain ⟨c,hc⟩:=polyPower T
  refine ⟨c,?_⟩;intro I r w y; dsimp only; intro hU hA
  let x:=inputLength I+w.length
  let z:=baseCost I x
  have fx:=facts I
  have xz : x ≤ z := Nat.le_mul_of_pos_left _ (show 0<2^(I.d^3) by positivity)
  have zz : 2 ≤ z := by dsimp only [x] at xz;omega
  have d : I.d ≤ z := by dsimp only [x] at xz;omega
  have L : inputLength I ≤ z := by dsimp only [x] at xz;omega
  have dB : I.B.size ≤ z := by omega
  have fw : w.length ≤ z := by dsimp only [x] at xz;omega
  have Ru : (encodeResidue r).length ≤ R.eval z := (residueLength I r).trans (by simp [R,X];gcongr)
  have yy : (encodeNatVec y).length ≤ R.eval z := hA.trans (by simp [R,X];gcongr)
  have uu : (canon (I.d,w)).length ≤ E.eval z := hU.trans (Procedure.eval_nat_mono E xz)
  have raw : (input I r w).length ≤ W0.eval z := by simp only [input,List.length_append,W0,X,Polynomial.eval_add,Polynomial.eval_X];change inputLength I+_+_ ≤ _;omega
  have qq : (input I r (canon (I.d,w))).length ≤ Q.eval z := by
    simp only [input,List.length_append,Q,X,Polynomial.eval_add,Polynomial.eval_X];change inputLength I+_+_ ≤ _;omega
  have ss : (context I r).length ≤ ctx.eval z := by
    simp only [context,un,List.length_append,List.length_replicate,List.length_cons,List.length_nil,ctx,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_one,en,natSize]
    have h : I.d.size ≤ I.d := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  let b:=(input I r w).length+I.d+2*(context I r).length+(encodeNatVec y).length+3
  have bb : b ≤ B.eval z := by dsimp only [b];simp only [B,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat];omega
  have cp : P.eval b ≤ (P.comp B).eval z := by simpa [Polynomial.eval_comp] using Procedure.eval_nat_mono P bb
  have f : 2^(I.d^3) ≤ z := Nat.le_mul_of_pos_right _ (show 0<x by dsimp [x];omega)
  have nn : 2^(k*I.d^3)*(inputLength I+(canon (I.d,w)).length)^k ≤ N.eval z := by
    simp only [N,X,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,mul_pow]
    rw [Nat.mul_comm k, pow_mul];gcongr
  have t:=hc z zz
  have he : z^c=2^(c*I.d^3)*x^c := by dsimp [z,baseCost];rw [mul_pow,←pow_mul,Nat.mul_comm (I.d^3)]
  rw [he] at t;apply le_trans _ t
  simp only [T,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_one]
  change a*(2*(P.eval b+3*(input I r (canon (I.d,w))).length+4*((context I r).length+(encodeNatVec y).length)+12)+2)*_ ≤ _
  gcongr

end PackingResidueBits
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
open PackingResidueBits
namespace PackingResidueBranch
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

abbrev W := List Bool
def bitNatVec (s : ℕ×W) : SignedVector :=
  (List.range s.1).map (fun i=>unsignedIntegerWord (atWord s.2 i))
def posP : Fast unsignedIntegerWord := (constP false).pairP (idP.pairP (constP [true]))
def natVecP : Fast bitNatVec := by
  let atnat : Fast (fun a : ℕ×W=>unsignedIntegerWord (atWord a.2 a.1)) :=
    ((sndP.pairP fstP).thenP atP).thenP posP
  exact (((fstP.thenP (⟨_,range_polynomial⟩ : Fast List.range)).pairP sndP).thenP
    ⟨mapEnvironment atnat.machine,polynomial_mapEnvironment atnat.ok⟩)
theorem bitsRep {n : ℕ} (a : Fin n→ℕ) (rest : W) :
    Rep (bitNatVec (n,encodeNatVec a++rest)) (fun i=>(a i:ℚ)) := by
  let ws:=fun i : Fin n=>unsignedIntegerWord (natBits (a i))
  refine ⟨ws,?_,fun i=>unsignedInteger_den _,?_⟩
  · apply List.ext_getElem (by simp [bitNatVec]);intro i h1 h2
    simp only [bitNatVec,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact congrArg unsignedIntegerWord (wordAtVec a rest ⟨i,by simpa using h2⟩)
  · intro i;change ((signedFractionValue (unsignedIntegerWord (natBits (a i))):ℚ):ℝ)=_
    simp [unsignedInteger_value,value_natBits,rationalVector]
def invalid (s : PP) :=
  let a:=bitNatVec (s.1,s.2.2.1)
  let b:=bitNatVec (s.1,s.2.2.2.2.2.2)
  rawLess (unsignedIntegerWord s.2.1,signedDot (a,b))
def invalidP : Fast invalid := by
  let a:=(dp.pairP ((sndP.thenP sndP).thenP fstP)).thenP natVecP
  let b:=(dp.pairP suffixP).thenP natVecP
  let cap : Fast (fun s : PP=>unsignedIntegerWord s.2.1) := (sndP.thenP fstP).thenP posP
  let dot:=(a.pairP b).thenP (⟨signedDotRealizer,signedDot_polynomial⟩ : Fast signedDot)
  exact (cap.pairP dot).thenP ltP
def letter (I : Instance) (r : Fin I.d→Fin I.d) := ∑ i,I.s i*(r i).val
theorem badFlag (I : Instance) (r : Fin I.d→Fin I.d) (w : W) :
    invalid (expected I (encodeResidue r++w))=decide (I.B<letter I r) := by
  let z:=expected I (encodeResidue r++w)
  let a:=bitNatVec (z.1,z.2.2.1)
  let b:=bitNatVec (z.1,z.2.2.2.2.2.2)
  have ha : Rep a (fun i=>(I.s i:ℚ)) := bitsRep I.s _
  have hb : Rep b (fun i=>((r i:ℕ):ℚ)) := bitsRep _ _
  obtain ⟨hd,he⟩:=dotRep ha hb
  have ev : signedFractionValue (signedDot (a,b))=(letter I r:ℚ) := by simpa [letter,dotProduct] using he
  let cap:=unsignedIntegerWord (natBits I.B)
  have hc : 0<value cap.2.2 :=unsignedInteger_den _
  have eqc : signedFractionValue cap=(I.B:ℚ) := by simp [cap,unsignedInteger_value,value_natBits]
  change rationalSign (canonicalSub (cap,signedDot (a,b)))=_
  rw [signOK _ (canonicalSub_denpos _ _ hc hd)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,canonicalSub_value _ _ hc hd,eqc,ev,sub_neg,Nat.cast_lt]

def rho (I : Instance) := I.d*(2*I.B.size+5)
def rnum (z : PP) := z.1*(2*z.2.1.length+5)
def rnumP : Fast rnum :=
  dp.times (((constP 2).times ((sndP.thenP fstP).thenP PackingInstanceTape.listP)).plus (constP 5))
def numP : Fast en := (⟨naturalCodeRealizer,naturalCode_polynomial⟩ : Fast EdgeSublinearMWIS.Main.encodeNat).extP PackingPolarBits.natEq
def supplied (z : PP) := frame (z.2.2.2.2.2.1++packingResidue z) (en z.1++en (rnum z)++tailOf z)
def suppliedP : Fast supplied :=
  (((prefixP.join pRes).thenP quoteP).join (((dp.thenP numP).join (rnumP.thenP numP)).join tailProg))
def fake (n : ℕ) := false::((List.replicate n (er 0)).flatten++er (-1))
def fakeP : Fast fake := by
  let v:=(idP.pairP (constP (er 0))).thenP (⟨replicateList,replicateList_polynomial⟩ : Fast (fun p : ℕ×W=>List.replicate p.1 p.2))
  exact ((v.thenP (⟨flattenList,flattenList_polynomial⟩ : Fast (List.flatten (α:=Bool)))).join (constP (er (-1)))).pushBit false
def start (z : PP) := if invalid z then true::fake z.1 else false::frame (supplied z) [true]
def startP : Fast start := by
  let cut := (dp.thenP fakeP).pushBit true
  let ask := ((suppliedP.thenP quoteP).join (constP [true])).pushBit false
  exact (invalidP.pairP idP).thenP (cut.selectP ask)
def dividing (w : W) := let a:=preArg w
  if a.1.1.isEmpty then start a.2 else true::a.1.2
def afterP' : Fast (fun a : (W×W)×PP=>if a.1.1.isEmpty then start a.2 else true::a.1.2) :=
  ((fstP.thenP flagP).pairP idP).thenP ((sndP.thenP startP).selectP ((fstP.thenP sndP).pushBit true))
def divideR : Realizer dividing := preR.comp afterP'.machine
theorem divideBound : Expanded divideR preParam := expanded_comp preBound afterP'.ok

theorem rnumOK (I : Instance) (w : W) : rnum (expected I w)=rho I := by
  simp only [rnum,expected,rho,Prod.fst,Prod.snd,PackingPolarBits.bitsEq,Nat.size_eq_bits_len]
theorem fakeOK (I : Instance) : fake I.d=false::(encVec (fun _ : Fin I.d=>(0:ℚ))++er (-1)) := by
  simp [fake,encVec,er,List.ofFn_const]
def callInput (I : Instance) (r : Fin I.d→Fin I.d) (y : Fin I.d→ℚ) := frame (encodeInstance I++encodeResidue r)
  (en I.d++en (rho I)++encVec y)
theorem suppliedOK (I : Instance) (r : Fin I.d→Fin I.d) (y : Fin I.d→ℚ) :
    supplied (expected I (encodeResidue r++encVec y))=callInput I r y := by
  dsimp only [supplied];rw [rnumOK];simp only [packingResidue,tailOf,expected,callInput,Prod.fst,Prod.snd,encodeResidue,skipNatVec,dropCorrect]
theorem chooseBranch (I : Instance) (r : Fin I.d→Fin I.d) (y : Fin I.d→ℚ) :
    dividing (width [] (input I r (encVec y)))=
    if I.B<letter I r then true::fake I.d else false::frame (callInput I r y) [true] := by
  simp only [dividing,preArg,width,readWord_prefix,initOnly,List.isEmpty_nil,if_true,input,List.append_assoc,parseCorrect,start]
  rw [badFlag,suppliedOK];simp [expected]
theorem finished (v : W) : dividing (width [true] v)=true::v := by simp [dividing,preArg,width,readWord_prefix]

end PackingResidueBranch
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingFlatMachine
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
abbrev W := List Bool
abbrev Triple := ℕ×(ℕ×ℕ)
def bStep (s : Triple) : Triple := (s.1,(s.2.1,min s.2.1 (s.1*s.2.2)))
def bStepP : Fast bStep := by
  let cap : Fast (fun s : Triple=>s.2.1) := sndP.thenP fstP
  let a : Fast (fun s : Triple=>s.2.2) := sndP.thenP sndP
  let n : Fast (fun s : Triple=>s.1) := fstP
  exact n.pairP (cap.pairP ((cap.pairP (n.times a)).thenP ⟨minRealizer,min_polynomial⟩))
def rowCount (s : ℕ×ℕ) := (bStep^[s.1] (s.1,(s.2,1))).2.2
def powP : Fast rowCount := by
  have exactStep (s : Triple) (i : ℕ) : (bStep^[i] s).1=s.1 ∧ (bStep^[i] s).2.1=s.2.1 ∧
      (bStep^[i] s).2.2 ≤ s.2.1+s.2.2 := by
    induction i with
    | zero=>simp
    | succ i ih=>rw [Function.iterate_succ_apply'];simp only [bStep,Prod.fst,Prod.snd,ih.1,ih.2.1,true_and];exact (Nat.min_le_left _ _).trans (by omega)
  have bound (s : Triple) (i : ℕ) : volume (bStep^[i] s) ≤ 3*(volume s+1) := by
    have h:=exactStep s i
    rcases q:bStep^[i] s with ⟨d,c,a⟩;rw [q] at h; rcases s with ⟨j,z,w⟩
    simp only [Prod.fst,Prod.snd,volume_pair,volume_nat] at h ⊢;omega
  let repeatP : Fast (fun p : ℕ×Triple=>bStep^[p.1] p.2) :=
    ⟨bStepP.machine.iterate,polynomial_iterate_bounded bStepP.ok 3 bound⟩
  let work : Fast (fun s : ℕ×ℕ=> (s.1,(s.1,(s.2,(1:ℕ))))) := fstP.pairP (fstP.pairP (sndP.pairP (constP 1)))
  exact ((work.thenP repeatP).thenP sndP).thenP sndP
theorem countOK (d cap : ℕ) (hd : 0<d) (hc : d^d ≤ cap) : rowCount (d,cap)=d^d := by
  have iter (j : ℕ) (hj : j ≤ d) : bStep^[j] (d,(cap,1))=(d,(cap,d^j)) := by
    induction j with
    | zero=>simp
    | succ j ih=>
      rw [Function.iterate_succ_apply',ih (by omega)]
      have h := (Nat.pow_le_pow_right hd hj).trans hc
      simp [bStep,pow_succ',Nat.min_eq_right (by simpa [pow_succ'] using h)]
  exact congrArg (fun s : Triple=>s.2.2) (iter d le_rfl)

def remStep (s : Triple) : Triple := if s.1 ≤ s.2.2+1 then (s.1,(s.2.1+1,0)) else (s.1,(s.2.1,s.2.2+1))
def remStepP : Fast remStep := by
  let m : Fast (fun s : Triple=>s.1) := fstP
  let q : Fast (fun s : Triple=>s.2.1) := sndP.thenP fstP
  let r : Fast (fun s : Triple=>s.2.2+1) := (sndP.thenP sndP).thenP ⟨Realizer.succ,linear_polynomial succ_linear⟩
  let test := (m.pairP r).thenP (⟨Realizer.le,nat_le_polynomial⟩ : Fast (fun p : ℕ×ℕ=>decide (p.1 ≤ p.2)))
  let a:=m.pairP ((q.thenP (⟨Realizer.succ,linear_polynomial succ_linear⟩ : Fast Nat.succ)).pairP (constP 0))
  let b:=m.pairP (q.pairP r)
  exact ((test.pairP idP).thenP (a.selectP b)).extP (by intro s;simp [remStep,Function.comp_def])
def qr (s : ℕ×ℕ) := (remStep^[s.2] (s.1,(0,0))).2
def qrP : Fast qr := by
  have bound (s : Triple) : volume (remStep s) ≤ volume s+2 := by
    rcases s with ⟨m,q,r⟩;dsimp [remStep];split <;> simp only [volume_pair,volume_nat] <;> omega
  let p : Fast (fun x : ℕ×Triple=>remStep^[x.1] x.2) :=⟨remStepP.machine.iterate,polynomial_iterate remStepP.ok 2 bound⟩
  exact (((sndP.pairP (fstP.pairP (constP ((0,0):ℕ×ℕ)))).thenP p).thenP sndP)
theorem qrCorrect (d i : ℕ) (hd : 0<d) : qr (d,i)=(i/d,i%d) := by
  have iter (j : ℕ) : remStep^[j] (d,(0,0))=(d,(j/d,j%d)) := by
    induction j with
    | zero=>simp
    | succ j ih=>
      rw [Function.iterate_succ_apply',ih]
      have hm:=Nat.mod_lt j hd
      have he:=Nat.mod_add_div j d
      by_cases h : d ≤ j%d+1
      · have eq : j+1=(j/d+1)*d := by nlinarith
        simp [remStep,h,eq,Nat.mul_div_cancel _ hd,Nat.mul_mod_left]
      · have eq : j+1=(j/d)*d+(j%d+1) := by nlinarith
        have hr : j%d+1<d := by omega
        simp [remStep,h,eq,Nat.mul_comm (j/d) d,Nat.mul_add_div hd,Nat.add_comm (d*(j/d)) (j%d+1),Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr]
  exact congrArg Prod.snd (iter i)

def divOnce (p : ℕ×ℕ) := (p.1,(qr p).1)
def divOnceP : Fast divOnce := fstP.pairP (qrP.thenP fstP)
theorem qrSmall (d i : ℕ) : (qr (d,i)).1 ≤ i := by
  cases d with
  | succ d=>rw [qrCorrect _ _ (by omega)];exact Nat.div_le_self _ _
  | zero=>
    have h (j : ℕ) : remStep^[j] (0,(0,0))=(0,(j,0)) := by
      induction j with | zero=>rfl | succ j ih=>rw [Function.iterate_succ_apply',ih];simp [remStep]
    simp [qr,h]
def dig (s : ℕ×(ℕ×ℕ)) := (qr (divOnce^[s.2.2] (s.1,s.2.1))).2
def digP : Fast dig := by
  have bound (x : ℕ×ℕ) : volume (divOnce x) ≤ volume x+0 := by
    rcases x with ⟨m,a⟩;simp only [divOnce,volume_pair,volume_nat];have h:=qrSmall m a;omega
  let run : Fast (fun z : ℕ×(ℕ×ℕ)=>divOnce^[z.1] z.2) :=
    ⟨divOnceP.machine.iterate,polynomial_iterate divOnceP.ok 0 bound⟩
  let data : Fast (fun s : Triple=> (s.2.2,(s.1,s.2.1))) := (sndP.thenP sndP).pairP (fstP.pairP (sndP.thenP fstP))
  exact ((data.thenP run).thenP qrP).thenP sndP
theorem digitEq (d i j : ℕ) (hd : 0<d) : dig (d,(i,j))=(i/d^j)%d := by
  have iter (k : ℕ) : divOnce^[k] (d,i)=(d,i/d^k) := by
    induction k with
    | zero=>simp
    | succ k ih=>rw [Function.iterate_succ_apply',ih];simp [divOnce,qrCorrect _ _ hd,pow_succ,Nat.div_div_eq_div_mul]
  simp [dig,iter,qrCorrect _ _ hd]
def indexCode (p : ℕ×ℕ) := ((List.range p.1).map (fun i=>en (dig (p.1,(p.2,i))))).flatten
def indexP : Fast indexCode := by
  let a : Fast (fun s : ℕ×(ℕ×ℕ)=> (s.2.1,(s.2.2,s.1))) := (sndP.thenP fstP).pairP ((sndP.thenP sndP).pairP fstP)
  let f := (a.thenP digP).thenP PackingResidueBranch.numP
  exact ((((fstP.thenP (⟨_,range_polynomial⟩ : Fast List.range)).pairP idP).thenP
    (⟨mapEnvironment f.machine,polynomial_mapEnvironment f.ok⟩ : Fast (fun s : List ℕ×(ℕ×ℕ)=>s.1.map (fun i=>en (dig (s.2.1,(s.2.2,i))))))).thenP
    ⟨flattenList,flattenList_polynomial⟩)
theorem indexOK {d : ℕ} (hd : 0<d) (r : Fin d→Fin d) : indexCode (d,(finFunctionFinEquiv r).val)=encodeResidue r := by
  simp only [indexCode,encodeResidue,encodeNatVec]
  congr 1;apply List.ext_getElem (by simp);intro i hi hj
  let j : Fin d:=⟨i,by simpa using hj⟩
  have e:=congrFun (finFunctionFinEquiv.symm_apply_apply r) j
  have eh : ((finFunctionFinEquiv r).val/d^i)%d=(r j).val := congrArg Fin.val e
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,en,digitEq _ _ _ hd]
  rw [eh]
end PackingFlatMachine
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingFlatMachine
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

def mapRange {A B : Type} [Coding A] [Coding B] {n : A→ℕ} {f : ℕ×A→B}
    (pn : Fast n) (pf : Fast f) : Fast (fun a=>(List.range (n a)).map (fun i=>f (i,a))) :=
  ((pn.thenP (⟨Realizer.range,range_polynomial⟩ : Fast List.range)).pairP idP).thenP
    ⟨mapEnvironment pf.machine,polynomial_mapEnvironment pf.ok⟩
def look {A : Type} [Coding A] (fallback : A) : Fast (fun p : List A×ℕ=>(p.1.drop p.2).headD fallback) :=
  ⟨lookupList fallback,lookupList_polynomial fallback⟩
def branchP {A B : Type} [Coding A] [Coding B] {c : A→Bool} {f g : A→B} (t : Fast c) (yes : Fast f) (no : Fast g) :
    Fast (fun x=>if c x then f x else g x) := (t.pairP idP).thenP (yes.selectP no)
def natLeP : Fast (fun p : ℕ×ℕ=>decide (p.1 ≤ p.2)) := ⟨Realizer.le,nat_le_polynomial⟩
def andP : Fast (fun p : Bool×Bool=>p.1 && p.2) := ⟨Realizer.and,linear_polynomial linear_and⟩
def eqN : Fast (fun p : ℕ×ℕ=>decide (p.1=p.2)) :=
  ((natLeP.pairP ((sndP.pairP fstP).thenP natLeP)).thenP andP).extP (by intro p;apply Bool.eq_iff_iff.mpr;simp [le_antisymm_iff])
def succP : Fast Nat.succ := ⟨Realizer.succ,linear_polynomial succ_linear⟩
def wzero : SignedWords := codeWords (rationalCode 0)
def word (x : ℚ) : SignedWords := codeWords (rationalCode x)
def negWord : Fast signedFractionNeg := ⟨signedFractionNegRealizer,signedFractionNeg_polynomial⟩
def repr (s : SignedWords) (v : ℚ) : Prop := 0<value s.2.2 ∧ signedFractionValue s=v
theorem reprWord (q : ℚ) : repr (word q) q := by simpa [repr,word,←ratRead] using wordOK q
theorem reprNeg {q : ℚ} {s : SignedWords} (h : repr s q) : repr (signedFractionNeg s) (-q) :=
  ⟨h.1,(signedFractionNeg_value s).trans (congrArg Neg.neg h.2)⟩
theorem reprLook {n : ℕ} {v : Fin n→ℚ} {V : SignedVector} (h : Rep V v) (i : Fin n) :
    repr ((V.drop i.val).headD wzero) (v i) := by
  have a:=represents_lookup V (rationalVector v) h i wzero
  exact ⟨a.1,Rat.cast_injective (α:=ℝ) a.2⟩
theorem repRange {n : ℕ} (F : ℕ→SignedWords) (v : Fin n→ℚ) (h : ∀ i : Fin n,repr (F i.val) (v i)) :
    Rep ((List.range n).map F) v := by
  refine ⟨fun i=>F i.val,?_,fun i=>(h i).1,?_⟩
  · apply List.ext_getElem (by simp);intro i hi hj;simp
  · intro i;exact congrArg Rat.cast (h i).2
abbrev Strip := ℕ×(ℕ×(Bool×(ℕ×SignedVector)))
def cell (p : ℕ×Strip) : SignedWords :=
  let ij:=qr (p.2.2.1,p.1)
  if p.2.2.2.1 then (p.2.2.2.2.2.drop ij.1).headD wzero else
    if ij.2=p.2.2.2.2.1 then (p.2.2.2.2.2.drop ij.1).headD wzero else wzero
def cellP : Fast cell := by
  let data : Fast (fun p : ℕ×Strip=>p.2.2.2) := (sndP.thenP sndP).thenP sndP
  let mask :=data.thenP fstP
  let ix :=(data.thenP sndP).thenP fstP
  let a:=(data.thenP sndP).thenP sndP
  let ij : Fast (fun p : ℕ×Strip=>qr (p.2.2.1,p.1)) :=(((sndP.thenP sndP).thenP fstP).pairP fstP).thenP qrP
  let val:=(a.pairP (ij.thenP fstP)).thenP (look wzero)
  let same:=((ij.thenP sndP).pairP ix).thenP eqN
  exact (branchP mask val (branchP same val (constP wzero))).extP (by intro p;simp [cell,Function.comp_def])
def expand (s : Strip) := (List.range (s.1*s.2.1)).map (fun t=>cell (t,s))
def expandP : Fast expand := mapRange (fstP.times (sndP.thenP fstP)) cellP
def matrixRow {d m : ℕ} (a : Fin d→ℚ) (all : Bool) (k : ℕ) (t : Fin (d*m)) : ℚ :=
  let ij:=finProdFinEquiv.symm t
  if all then a ij.1 else if ij.2.val=k then a ij.1 else 0
theorem expandOK {d m : ℕ} (hm : 0 < m) (a : Fin d→ℚ) (v : SignedVector) (h : Rep v a)
    (all : Bool) (k : ℕ) : Rep (expand (d,(m,(all,(k,v))))) (matrixRow (m:=m) a all k) := by
  apply repRange;intro i
  obtain ⟨⟨j,r⟩,rfl⟩:=finProdFinEquiv.surjective i
  have hq : qr (m,(finProdFinEquiv (j,r)).val)=(j.val,r.val) := by
    rw [qrCorrect _ _ hm]
    simp [finProdFinEquiv,Fin.divNat,Fin.modNat,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt r.isLt,Nat.mod_eq_of_lt r.isLt]
  simp only [cell,hq,Prod.fst,Prod.snd,matrixRow,Equiv.symm_apply_apply]
  cases all <;> simp only [Bool.false_eq_true,if_false,if_true]
  · split <;> first | exact reprLook h j | exact reprWord 0
  · exact reprLook h j

def gridEval {d m : ℕ} (a : Fin d→ℚ) (all : Bool) (k : ℕ) (y : Fin (d*m)→ℝ) :=
  ∑ j : Fin d, (a j:ℝ)* ∑ u : Fin m, (if all || decide (u.val=k) then y (finProdFinEquiv (j,u)) else 0)
theorem matrixDot {d m : ℕ} (a : Fin d→ℚ) (all : Bool) (k : ℕ) (y : Fin (d*m)→ℝ) :
    ∑ i, (matrixRow a all k i:ℝ)*y i = gridEval a all k y := by
  rw [←Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro u _
  cases all <;> by_cases h : u.val=k <;> simp [matrixRow,h]
theorem gridAll {d m : ℕ} (a : Fin d→ℚ) (k : ℕ) (y : Fin (d*m)→ℝ) :
    gridEval a true k y=∑ j : Fin d,(a j:ℝ)* ∑ u : Fin m,y (finProdFinEquiv (j,u)) := by simp [gridEval]
theorem gridSingle {d m : ℕ} (a : Fin d→ℚ) (k : Fin m) (y : Fin (d*m)→ℝ) :
    gridEval a false k.val y=∑ j : Fin d,(a j:ℝ)*y (finProdFinEquiv (j,k)) := by
  simp [gridEval,show ∀ u : Fin m,u.val=k.val ↔ u=k by intro u;exact Fin.val_inj]

end PackingFlatMachine
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingFlatMachine
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

abbrev Desc := (Bool×ℕ)×(SignedVector×SignedWords)
abbrev Data := ℕ×(ℕ×SignedVector)
abbrev Check := Desc×Data
def dense (p : Check) := expand (p.2.1,(p.2.2.1,(p.1.1.1,(p.1.1.2,p.1.2.1))))
def denseP : Fast dense := by
  let d : Fast (fun p : Check=>p.2.1) := sndP.thenP fstP
  let m : Fast (fun p : Check=>p.2.2.1) := (sndP.thenP sndP).thenP fstP
  let all : Fast (fun p : Check=>p.1.1.1) := (fstP.thenP fstP).thenP fstP
  let k : Fast (fun p : Check=>p.1.1.2) := (fstP.thenP fstP).thenP sndP
  let a : Fast (fun p : Check=>p.1.2.1) := (fstP.thenP sndP).thenP fstP
  exact (d.pairP (m.pairP (all.pairP (k.pairP a)))).thenP expandP
def cutOrNil (p : Check) :=
  let row:=dense p
  let rhs:=p.1.2.2
  if rawLess (rhs,signedDot (row,p.2.2.2)) then false::(serializeRow row++rationalBits rhs) else []
def testP : Fast cutOrNil := by
  let vec : Fast (fun p : Check=>p.2.2.2) := (sndP.thenP sndP).thenP sndP
  let beta : Fast (fun p : Check=>p.1.2.2) := (fstP.thenP sndP).thenP sndP
  let dot:=(denseP.pairP vec).thenP (⟨signedDotRealizer,signedDot_polynomial⟩ : Fast signedDot)
  let rhs:=beta.thenP (⟨rationalBitsRealizer,rationalBits_polynomial⟩ : Fast rationalBits)
  exact branchP ((beta.pairP dot).thenP ltP) (((denseP.thenP vecW).join rhs).pushBit false) (constP [])
def representsDesc {d : ℕ} (c : Desc) (a : Fin d→ℚ) (b : ℚ) : Prop := Rep c.2.1 a ∧ repr c.2.2 b
theorem wordOutput {s : SignedWords} {q : ℚ} (h : repr s q) : rationalBits s=er q := by
  rcases s with ⟨f,N,D⟩
  exact ((rationalBits_correct f N D h.1).trans (ratEq _)).trans (congrArg er h.2)
theorem oneCut {d m : ℕ} (hm : 0 < m) (y : Fin (d*m)→ℚ) (Y : SignedVector) (hy : Rep Y y)
    (a : Fin d→ℚ) (b : ℚ) (c : Desc) (h : representsDesc c a b) :
    cutOrNil (c,(d,(m,Y))) =
      if (b:ℝ)<gridEval a c.1.1 c.1.2 (qCast y) then false::(encVec (matrixRow (m:=m) a c.1.1 c.1.2)++er b) else [] := by
  have rr:=expandOK hm a c.2.1 h.1 c.1.1 c.1.2
  have dot:=dotRep rr hy
  have flag : rawLess (c.2.2,signedDot (dense (c,(d,(m,Y))),Y))=decide ((b:ℝ)<gridEval a c.1.1 c.1.2 (qCast y)) := by
    change rationalSign (canonicalSub (c.2.2,_))=_
    dsimp only [dense,Prod.fst,Prod.snd]
    rw [signOK _ (canonicalSub_denpos _ _ h.2.1 dot.1)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,canonicalSub_value _ _ h.2.1 dot.1,h.2.2,dot.2,sub_neg]
    rw [←matrixDot]
    change b<∑ i,matrixRow a c.1.1 c.1.2 i*y i ↔ _
    simp only [qCast];norm_cast
  have rrw:=(serializeRationalVector_rep _ _ rr).trans (vecEq _)
  have hb : rationalBits c.2.2=er b := wordOutput h.2
  simp only [cutOrNil,flag,decide_eq_true_eq]
  split <;> simp only [dense,rrw,hb]
def firstNonempty (s : List W) := (s.filter (fun w=> !w.isEmpty)).headD []
def firstP : Fast firstNonempty := by
  let test : Fast (fun z : W×Bool=> !z.1.isEmpty) := fstP.thenP ⟨nonemptyBits,linear_polynomial nonempty_linear⟩
  let f:= (idP.pairP (constP false)).thenP (⟨filterEnvironment test.machine,filterEnvironment_polynomial test.ok⟩ :
    Fast (fun s : List W×Bool=>s.1.filter (fun w=> !w.isEmpty)))
  exact ((f.pairP (constP 0)).thenP (look ([]:W))).extP (by intro s;change ((s.filter _).drop 0).headD []=(s.filter _).headD [];rw [List.drop_zero])
theorem firstNone (s : List W) : firstNonempty s=[] ↔ ∀ w∈s,w=[] := by
  induction s with
  | nil=>simp [firstNonempty]
  | cons w l ih=>by_cases h : w=[] <;> simp [firstNonempty] at ih ⊢ <;> simp_all
theorem firstMem (s : List W) (h : firstNonempty s≠[]) : firstNonempty s∈s := by
  induction s with
  | nil=>simp [firstNonempty] at h
  | cons w l ih=>
    by_cases e : w=[]
    · subst w;simpa [firstNonempty,List.headD_eq_head?_getD] using (Or.inr (ih (by simpa [firstNonempty] using h)) : firstNonempty l=[] ∨ firstNonempty l∈l)
    · simp [firstNonempty,e]
def evaluate (s : List Desc×Data) := firstNonempty (s.1.map (fun c=>cutOrNil (c,s.2)))
def evaluateP : Fast evaluate := (⟨mapEnvironment testP.machine,polynomial_mapEnvironment testP.ok⟩ :
  Fast (fun z : List Desc×Data=>z.1.map (fun c=>cutOrNil (c,z.2)))).thenP firstP

end PackingFlatMachine
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingFlatMachine
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

def plusList {A B : Type} [Coding A] [Coding B] {f g : A→List B} (p : Fast f) (q : Fast g) :
    Fast (fun x=>f x++g x) := (p.pairP q).thenP ⟨appendList,appendList_polynomial⟩
abbrev Two := ℕ×((ℕ×SignedWords)×(ℕ×SignedWords))
def sparseAt (p : ℕ×Two) := if p.1=p.2.2.1.1 then p.2.2.1.2 else if p.1=p.2.2.2.1 then p.2.2.2.2 else wzero
def sparseP : Fast (fun s : Two=>(List.range s.1).map (fun j=>sparseAt (j,s))) := by
  let A : Fast (fun p : ℕ×Two=>p.2.2.1) := (sndP.thenP sndP).thenP fstP
  let B : Fast (fun p : ℕ×Two=>p.2.2.2) := (sndP.thenP sndP).thenP sndP
  let one:=(fstP.pairP (A.thenP fstP)).thenP eqN
  let two:=(fstP.pairP (B.thenP fstP)).thenP eqN
  have a : Fast sparseAt := (branchP one (A.thenP sndP) (branchP two (B.thenP sndP) (constP wzero))).extP (by intro p;simp [sparseAt,Function.comp_def])
  exact mapRange fstP a
def twice (n j : ℕ) (v : SignedWords) (k : ℕ) (w : SignedWords) := (List.range n).map (fun i=>sparseAt (i,(n,((j,v),(k,w)))))
def coef {n : ℕ} (j : ℕ) (v : ℚ) (k : ℕ) (w : ℚ) (i : Fin n) := if i.val=j then v else if i.val=k then w else 0
theorem twiceOK (n j k : ℕ) {a b : SignedWords} {v w : ℚ} (ha : repr a v) (hb : repr b w) :
    Rep (twice n j a k b) (coef (n:=n) j v k w) := by
  apply repRange;intro i
  change repr (if i.val=j then a else if i.val=k then b else wzero) (if i.val=j then v else if i.val=k then w else 0)
  by_cases A : i.val=j
  · simpa only [if_pos A] using ha
  · simp only [if_neg A];split <;> first | exact hb | exact reprWord 0
end PackingFlatMachine
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingFlatMachine
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

theorem reprLT {a b : SignedWords} {s t : ℚ} (ha : repr a s) (hb : repr b t) : rawLess (a,b)=decide (s<t) := by
  change rationalSign (canonicalSub (a,b))=_
  rw [signOK _ (canonicalSub_denpos _ _ ha.1 hb.1)]
  simp [canonicalSub_value _ _ ha.1 hb.1,ha.2,hb.2]
def consOne {A : Type} [Coding A] : Fast (fun a : A=>[a]) :=
  (idP.pairP (constP [])).thenP ⟨Realizer.cons,linear_polynomial linear_cons⟩
end PackingFlatMachine
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingFlatMachine
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

open PackingResidueBits
open PackingResidueBranch (bitNatVec natVecP posP)
theorem natRepr (n : ℕ) : repr (unsignedIntegerWord (natBits n)) (n:ℚ) :=
  ⟨unsignedInteger_den _,by simp [unsignedInteger_value,value_natBits]⟩
end PackingFlatMachine
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingFlatMachine
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
open Finset
theorem natLength (a : ℕ) : (ExponomialAssortment.FPTAS.encodeNat a).length = 2*a.size+1 := by
  simp [ExponomialAssortment.FPTAS.encodeNat,Nat.size_eq_bits_len]; omega

theorem encLength (a : ℚ) : HMBinPacking.enc a = 2*a.num.natAbs.size+2*a.den.size+3 := by
  simp [HMBinPacking.enc,ExponomialAssortment.FPTAS.encodeRat,ExponomialAssortment.FPTAS.encodeInt,natLength]; omega

theorem vecLength {n : ℕ} (f : Fin n → ℚ) : (encVec f).length = ∑ i, HMBinPacking.enc (f i) := by
  simp [encVec,HMBinPacking.enc,List.sum_ofFn,Function.comp_def]

theorem component {n : ℕ} (f : Fin n → ℚ) (i : Fin n) : HMBinPacking.enc (f i) ≤ (encVec f).length := by
  rw [vecLength]
  exact Finset.single_le_sum (f := fun j => HMBinPacking.enc (f j)) (fun _ _ => Nat.zero_le _) (mem_univ i)

end PackingFlatMachine
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingRowIP
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
abbrev W := List Bool

open PackingFlatMachine (mapRange look branchP firstNonempty firstP firstNone firstMem reprLT)
abbrev Row (n : ℕ) := (Fin n→ℚ)×ℚ
def code {n : ℕ} (r : Row n) :=encVec r.1++er r.2
def listBody (xs : List W) :=xs.flatMap prefixBits
def header (n : ℕ) (xs : List W) :=un n++un xs.length++listBody xs
def region {n : ℕ} (R : List (Row n)) := {x : Fin n→ℝ | ∀ row∈R, ∑ i,(row.1 i:ℝ)*x i ≤ (row.2:ℝ)}
abbrev Cells := ℕ×(SignedVector×W)
def cellTest (p : ℕ×Cells) :=
  let raw:=atWord p.2.2.2 p.1
  let coeff:=readMany p.2.1 raw
  let rhs:=firstRat coeff.2
  if rawLess (rhs,signedDot (coeff.1,p.2.2.1)) then false::raw else []
def cellP : Fast cellTest := by
  let near : Fast (fun z : ℕ×Cells=>atWord z.2.2.2 z.1) := (((sndP.thenP sndP).thenP sndP).pairP fstP).thenP atP
  let n : Fast (fun z : ℕ×Cells=>z.2.1) :=sndP.thenP fstP
  let yy : Fast (fun z : ℕ×Cells=>z.2.2.1) :=(sndP.thenP sndP).thenP fstP
  let coeff:=(n.pairP near).thenP (⟨readManyRealizer,readMany_polynomial⟩ : Fast (fun x : ℕ×W=>readMany x.1 x.2))
  let rhs:=(coeff.thenP sndP).thenP readRatP
  let dot:=((coeff.thenP fstP).pairP yy).thenP (⟨signedDotRealizer,signedDot_polynomial⟩ : Fast signedDot)
  exact branchP ((rhs.pairP dot).thenP ltP) (near.pushBit false) (constP [])
def rowsArgs (p : W×W) :=
  let n:=headU p.1
  let m:=headU n.2
  (m.1,(n.1,((readMany n.1 p.2).1,m.2)))
def rowsArgsP : Fast rowsArgs := by
  let n : Fast (fun s : W×W=>headU s.1) :=fstP.thenP headUProgram
  let m:=(n.thenP sndP).thenP headUProgram
  let yy:=(((n.thenP fstP).pairP sndP).thenP (⟨readManyRealizer,readMany_polynomial⟩ : Fast (fun x : ℕ×W=>readMany x.1 x.2))).thenP fstP
  exact (m.thenP fstP).pairP ((n.thenP fstP).pairP (yy.pairP (m.thenP sndP)))
def rejectRow (p : ℕ×Cells) :=firstNonempty ((List.range p.1).map (fun j=>cellTest (j,p.2)))
def rejectP : Fast rejectRow := (mapRange fstP ((fstP.pairP (sndP.thenP sndP)).thenP cellP)).thenP firstP
def acceptEmpty (w : W) :=if w.isEmpty then [true] else w
def acceptP : Fast acceptEmpty :=branchP ((idP.pairP (constP ([]:W))).thenP flagP) (constP [true]) idP
def separator (p : W×W) :=acceptEmpty (rejectRow (rowsArgs p))
def sepP : Fast separator := (rowsArgsP.thenP rejectP).thenP acceptP
theorem atCell (xs : List W) (i : ℕ) (hi : i<xs.length) : atWord (listBody xs) i=xs[i] :=by
  induction xs generalizing i with
  | nil=>simp at hi
  | cons w rest ih=>
    cases i with
    | zero=>simp [listBody,atWord,skipNs,readWord_prefix]
    | succ i=>
      simp only [listBody,List.flatMap_cons,atWord,skipNs,Function.iterate_succ_apply,afterNat,readWord_prefix,Prod.snd,List.getElem_cons_succ]
      exact ih i (by simpa using hi)
theorem outerArgs (n : ℕ) (xs : List W) (q : W) :
    rowsArgs (header n xs,q)=(xs.length,(n,((readMany n q).1,listBody xs))) :=by simp [rowsArgs,header,List.append_assoc,unaryReads]
theorem exactCell {n : ℕ} (R : List (Row n)) (y : Fin n→ℚ) (j : ℕ) (hj : j<R.length) :
    cellTest (j,(n,(rationalWords y,listBody (R.map code)))) =
      if (R[j].2:ℝ)<∑ i,(R[j].1 i:ℝ)*(y i:ℝ) then false::code R[j] else [] :=by
  have h:=atCell (R.map code) j (by simpa using hj)
  simp only [List.getElem_map] at h
  let a:=R[j]
  simp only [cellTest,Prod.fst,Prod.snd,h,code,readsVec]
  have dot:=dotRep (rationalWords_rep a.1) (rationalWords_rep y)
  have flag:=reprLT (wordOK a.2) dot
  have c : (a.2<a.1 ⬝ᵥ y) ↔ (a.2:ℝ)<∑ i,(a.1 i:ℝ)*(y i:ℝ) := by simp only [dotProduct];norm_cast
  simp only [flag,decide_eq_true_eq,c,a]
theorem rowAnswer {n : ℕ} (R : List (Row n)) (y : Fin n→ℚ) :
    IsSepAnswer (region R) y (separator (header n (R.map code),encVec y)) :=by
  classical
  let f:=fun j=>cellTest (j,(n,(rationalWords y,listBody (R.map code))))
  let z:=firstNonempty ((List.range R.length).map f)
  have rd:=readsVec y [];simp only [List.append_nil] at rd
  have eq : separator (header n (R.map code),encVec y)=acceptEmpty z :=by
    simp only [separator,outerArgs,List.length_map,rd,Prod.fst,Prod.snd,rejectRow,z,f]
  rw [eq]
  by_cases hz : z=[]
  · refine Or.inl ⟨by simp [acceptEmpty,hz],?_⟩
    intro row hr
    obtain ⟨j,hj,eqr⟩:=List.mem_iff_getElem.mp hr
    have h0:=((firstNone _).mp hz) (f j) (List.mem_map_of_mem (List.mem_range.mpr hj))
    change cellTest _=[] at h0
    rw [exactCell R y j hj] at h0
    by_contra bad
    have b : (R[j].2:ℝ)<∑ i,(R[j].1 i:ℝ)*(y i:ℝ) :=lt_of_not_ge (eqr.symm ▸ bad)
    simp [b] at h0
  · have nz : z.isEmpty=false :=by simp [hz]
    obtain ⟨j,hj,hz'⟩:=List.mem_map.mp (firstMem _ hz)
    change f j=z at hz'
    have jr:=List.mem_range.mp hj
    have h:=exactCell R y j jr
    change f j=_ at h
    by_cases bad : (R[j].2:ℝ)<∑ i,(R[j].1 i:ℝ)*(y i:ℝ)
    · rw [if_pos bad] at h
      exact Or.inr ⟨R[j].1,R[j].2,by change (if z.isEmpty then [true] else z)=_;rw [nz];exact hz'.symm.trans h,
        fun x hx=>hx _ (List.getElem_mem _),bad⟩
    · rw [if_neg bad] at h;exact False.elim (hz (hz'.symm.trans h))

end PackingRowIP
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingRowIP
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
local notation "W" => List Bool

open PackingFlatMachine (firstNonempty firstMem)
theorem bodyLen (xs : List W) (j : ℕ) (hj : j<xs.length) : xs[j].length+1 ≤ (listBody xs).length :=by
  induction xs generalizing j with
  | nil=>simp at hj
  | cons x xs ih=>
    simp only [listBody,List.flatMap_cons,List.length_append,prefixBits,List.length_append,List.length_replicate,List.length_cons] at *
    cases j with
    | zero=>simp;omega
    | succ j=>have h:=ih j (by simpa using hj);simpa using h.trans (Nat.le_add_left _ _)
theorem answerLength (n : ℕ) (xs : List W) (q : W) :
    (separator (header n xs,q)).length ≤ (header n xs).length+1 :=by
  let Y:=(readMany n q).1
  let f:=fun i=>cellTest (i,(n,(Y,listBody xs)))
  let z:=firstNonempty ((List.range xs.length).map f)
  change (acceptEmpty (rejectRow (rowsArgs (header n xs,q)))).length ≤ _
  rw [outerArgs]
  change (acceptEmpty z).length ≤ _
  by_cases hz : z=[]
  · simp [acceptEmpty,hz]
  · obtain ⟨j,hj,he⟩:=List.mem_map.mp (firstMem _ hz)
    change f j=z at he
    have hi:=List.mem_range.mp hj
    have use : f j=[] ∨ f j=false::xs[j] :=by
      simp only [f,cellTest,Prod.fst,Prod.snd,atCell xs j hi];split <;> simp
    obtain h|h:=use
    · exact False.elim (hz (he.symm.trans h))
    · have nz : z.isEmpty=false :=by simp [hz]
      rw [acceptEmpty,nz];simp only [Bool.false_eq_true,if_false,←he,h,List.length_cons]
      have b:=bodyLen xs j hi
      simp only [header,List.length_append];omega
theorem closedRegion {n : ℕ} (R : List (Row n)) : IsClosed (region R) := by
  have e : region R=⋂ row : {r // r∈R}, {x : Fin n→ℝ | ∑ i,(row.val.1 i:ℝ)*x i ≤ (row.val.2:ℝ)} := by
    ext x;simp [region]
  rw [e];apply isClosed_iInter;intro row;exact isClosed_le (by fun_prop) continuous_const
theorem convexRegion {n : ℕ} (R : List (Row n)) : Convex ℝ (region R) :=by
  intro x hx y hy a b ha hb ab row hr
  have p:=mul_le_mul_of_nonneg_left (hx row hr) ha
  have q:=mul_le_mul_of_nonneg_left (hy row hr) hb
  have z:=add_le_add p q
  have eq : ∑ i,(row.1 i:ℝ)*(a*x i+b*y i)=a*(∑ i,(row.1 i:ℝ)*x i)+b*(∑ i,(row.1 i:ℝ)*y i) :=by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intros;ring
  change ∑ i,(row.1 i:ℝ)*(a*x i+b*y i) ≤ _
  rw [eq]
  calc
    _ ≤ _ := z
    _ = (row.2:ℝ) :=by rw [←add_mul,ab,one_mul]
theorem literal (f : W→W) (prog : Fast f) :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ w : W,
      OutputsWithin M w (f w) (p.eval w.length) ∧ (f w).length ≤ p.eval w.length :=by
  obtain ⟨P,F,_,hP⟩:=EdgeSublinearMWIS.Main.realizer_native_program f prog.machine
  obtain ⟨K,e,_,bounds⟩:=prog.ok
  let X:=Polynomial.X (R:=ℕ)
  let poly:=Polynomial.C K*(4*X+2)^e
  let p:=Polynomial.C F*(2*poly+X+1)+poly
  refine ⟨P.machine,p,?_⟩;intro w
  have h:=bounds w
  have vol:=BinaryAdder.volume_bits w
  have hp : (volume w+1)^e ≤ (4*w.length+2)^e := Nat.pow_le_pow_left (by omega) _
  have wt:=h.1.trans (Nat.mul_le_mul_left K hp)
  have wo:=(bits_length_volume _).trans (h.2.trans (Nat.mul_le_mul_left K hp))
  have eq : poly.eval w.length=K*(4*w.length+2)^e :=by simp [poly,X]
  have t : prog.machine.time w+w.length+(f w).length+1 ≤ 2*poly.eval w.length+w.length+1 :=by omega
  have hit:=hP w
  obtain ⟨v⟩:=hit
  refine ⟨⟨{v with steps_le_m:=v.steps_le_m.trans ?_}⟩,?_⟩
  · simp only [p,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
    exact (Nat.mul_le_mul_left F t).trans (Nat.le_add_right _ _)
  · simp only [p,Polynomial.eval_add];omega
def problem {n : ℕ} (T : ℚ) (R : List (Row n)) := un n++er T++un R.length++listBody (R.map code)
def rowPrefix {n : ℕ} (R : List (Row n)) :=header n (R.map code)
def sigma {n : ℕ} (T : ℚ) (R : List (Row n)) :=n+(er T).length+(rowPrefix R).length+3
def prepare (w : W) :=
  let n:=headU w
  let rest:=(readRational n.2).2
  let t:=dropEnd n.2 rest
  let hd:=un n.1++rest
  let k:=n.1+t.length+hd.length+3
  frame (quote hd) (en n.1++t++en k)
def prepareP : Fast prepare :=by
  let n : Fast (fun w : W=>(headU w).1) :=headUProgram.thenP fstP
  let suffix : Fast (fun w : W=>(headU w).2) :=headUProgram.thenP sndP
  let rat:=suffix.thenP (⟨readRationalRealizer,readRational_polynomial⟩ : Fast readRational)
  let rest:=rat.thenP sndP
  let t:=(suffix.pairP rest).thenP trimSuffixP
  let h:=(n.thenP unaryP).join rest
  let k:=((n.plus (t.thenP PackingInstanceTape.listP)).plus (h.thenP PackingInstanceTape.listP)).plus (constP 3)
  exact ((h.thenP quoteP).thenP quoteP).join (((n.thenP PackingResidueBranch.numP).join t).join (k.thenP PackingResidueBranch.numP))
theorem prepared {n : ℕ} (T : ℚ) (R : List (Row n)) : prepare (problem T R)=
    frame (quote (rowPrefix R)) (en n++er T++en (sigma T R)) :=by
  have h (w : W) : (readRational (er T++w)).2=w := by
    have p:=readRational_code (rationalCode T) w
    simpa only [rationalCode_bits,ratEq,er] using congrArg Prod.snd p
  simp only [prepare,problem,List.append_assoc,unaryReads,Prod.fst,Prod.snd,h,dropCorrect,rowPrefix,header,List.length_map,sigma]

end PackingRowIP
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingRowIP
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
local notation "W" => List Bool

open OAI.ExactQuantumFactoring.BitStackProgram
abbrev TM:=Turing.TM2ComputableAux Bool Bool
abbrev Witness {n : ℕ} (R : List (Row n)) (w : W) := (∃ z : Fin n→ℤ,w=true::encodeIntVec z ∧ zCast z∈region R) ∨
  (w=[false] ∧ ∀ z : Fin n→ℤ,zCast z∉region R)
theorem relax {M : TM} {x y : W} {a b : ℕ} (run : OutputsWithin M x y a) (h : a ≤ b) : OutputsWithin M x y b :=by
  obtain ⟨r⟩:=run;exact ⟨{r with steps_le_m:=r.steps_le_m.trans h}⟩
def tcap {n : ℕ} (T : ℚ) (R : List (Row n)) (e : ℕ) := 2^(e*n^3)*(sigma T R)^e
def subclock {n : ℕ} (T : ℚ) (R : List (Row n)) (e : ℕ) :=2*(rowPrefix R).length+1+tcap T R e
def solveClock {n : ℕ} (T : ℚ) (R : List (Row n)) (P F : Polynomial ℕ) (a e : ℕ) :=
  let x:=(problem T R).length
  let t:=tcap T R e
  F.eval x + a*(t+1)*(P.eval (subclock T R e)+t+(quote (rowPrefix R)).length+1)+2*(F.eval x+1)
theorem boundedRows :
    ∃ (M : TM) (P F : Polynomial ℕ) (a e : ℕ),∀ {n : ℕ},1 ≤ n→∀ (T : ℚ),1 ≤ T→∀ (R : List (Row n)),
      (∀ x∈region R,∀ i,|x i| ≤ (T:ℝ)) → ∃ w,OutputsWithin M (problem T R) w (solveClock T R P F a e) ∧ Witness R w :=by
  obtain ⟨e,A,hA⟩:=HMBinPacking.lemma_5 1
  let sep := (⟨readWordRealizer,readWord_polynomial⟩ : Fast readWord).thenP sepP
  obtain ⟨S,P,hP⟩:=PackingCompiled.realizeFrame (separator ∘ readWord) (fun _=>0) sep.machine (polynomial_expanded sep.ok _)
  obtain ⟨M,a,hm⟩:=BinaryTM2.inline_oracle_with_prefix A S
  obtain ⟨U,F,hF⟩:=literal prepare prepareP
  obtain ⟨N,hn⟩:=BinaryTM2.compose_outputs_within U M
  refine ⟨N,P,F,a,e,?_⟩;intro n hdim T hT R hbound
  let s:=rowPrefix R
  let t:=tcap T R e
  let sig:=sigma T R
  let x:=problem T R
  let O:=fun w : W=>separator (s,w)
  have seed : n+HMBinPacking.enc T ≤ sig :=by change n+(er T).length ≤ n+(er T).length+_+3;omega
  have sepok (y : Fin n→ℚ) : IsSepAnswer (region R) y (O (encVec y)) ∧ (O (encVec y)).length ≤ (sig+(encVec y).length)^1 :=by
    refine ⟨rowAnswer R y,?_⟩;rw [pow_one]
    have h:=answerLength n (R.map code) (encVec y)
    change (O (encVec y)).length ≤ s.length+1 at h
    dsimp only [sig,sigma];change _ ≤ n+(er T).length+s.length+3+_;omega
  obtain ⟨w,rc,hw⟩:=hA n hdim T hT sig seed (region R) (closedRegion R) (convexRegion R) hbound O sepok
  have localRun (q : W) (hq : q.length ≤ t) :
      OutputsWithin S (quote s++q) (O q) (P.eval (subclock T R e)) :=by
    have h:=hP s q (subclock T R e) (by rw [PackingResidueBits.frameSize];change 2*s.length+1+q.length+0 ≤ 2*s.length+1+t;omega)
    simpa only [Function.comp_apply,width,readWord_prefix,frame,O] using h.1
  have ran:=hm O (quote s) (en n++er T++en sig) w t t (P.eval (subclock T R e)) rc localRun
  have pre:=hF x
  have wire : prepare x=frame (quote s) (en n++er T++en sig) :=prepared T R
  have ie : (quote s).flatMap (fun b=>[true,b])++false::(en n++er T++en sig)=frame (quote s) (en n++er T++en sig) :=by
    simp only [frame,quote,List.append_assoc,List.singleton_append]
  rw [ie,←wire] at ran
  have both:=hn _ _ _ _ _ pre.1 ran
  refine ⟨w,relax both ?_,hw⟩
  unfold solveClock
  change F.eval x.length+_+2*((prepare x).length+1) ≤ F.eval x.length+_+2*(F.eval x.length+1)
  gcongr;exact pre.2
theorem sizeParts {n : ℕ} (T : ℚ) (R : List (Row n)) : (problem T R).length=(rowPrefix R).length+(er T).length ∧
    n+2 ≤ (problem T R).length :=by
  simp [problem,rowPrefix,header,un];omega
theorem quoteLength (s : W) : (quote s).length=2*s.length+1 :=by
  have h:=PackingResidueBits.frameSize s []
  simpa [frame] using h
theorem exponent (P F : Polynomial ℕ) (a e : ℕ) : ∃ c : ℕ,∀ {n : ℕ} (T : ℚ) (R : List (Row n)),
    solveClock T R P F a e ≤ 2^(c*n^3)*(problem T R).length^c :=by
  let X:=Polynomial.X (R:=ℕ)
  let B:=(X*(X+X+3))^e
  let J:=2*X+1+B
  let A:=F+Polynomial.C a*(B+1)*(P.comp J+B+(2*X+1)+1)+2*(F+1)
  obtain ⟨c,hc⟩:=polyPower A
  refine ⟨c,?_⟩;intro n T R
  let x:=(problem T R).length
  let z:=2^(n^3)*x
  have data:=sizeParts T R
  change x=_ ∧ n+2 ≤ x at data
  have xx : 2 ≤ x :=by omega
  have xz : x ≤ z :=Nat.le_mul_of_pos_left _ (by positivity)
  have big : 2^(n^3) ≤ z :=Nat.le_mul_of_pos_right _ (by omega)
  have body : (rowPrefix R).length ≤ z :=by omega
  have sig : sigma T R ≤ z+z+3 :=by unfold sigma;omega
  have bound : tcap T R e ≤ B.eval z :=by
    simp only [tcap,B,X,Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat,mul_pow]
    rw [Nat.mul_comm e,pow_mul];gcongr
  have jb : subclock T R e ≤ J.eval z :=by simp only [subclock,J,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat];omega
  have pj:=Procedure.eval_nat_mono P jb
  have fx:=Procedure.eval_nat_mono F xz
  have h:=hc z (by omega)
  have ez : z^c=2^(c*n^3)*x^c :=by dsimp [z];rw [mul_pow,←pow_mul,Nat.mul_comm (n^3)]
  rw [ez] at h
  refine le_trans ?_ h
  simp only [solveClock,A,X,quoteLength,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_one,Polynomial.eval_ofNat,
    Polynomial.eval_X,Polynomial.eval_comp]
  change F.eval x+_+2*(F.eval x+1) ≤ _;gcongr
theorem solver :
    ∃ (M : TM) (c : ℕ),∀ {n : ℕ},1 ≤ n→∀ (T : ℚ),1 ≤ T→∀ (R : List (Row n)),(∀ x∈region R,∀ i,|x i| ≤ (T:ℝ)) →
      ∃ w,OutputsWithin M (problem T R) w (2^(c*n^3)*(problem T R).length^c) ∧ Witness R w :=by
  obtain ⟨M,P,F,a,e,hM⟩:=boundedRows
  obtain ⟨c,hc⟩:=exponent P F a e
  exact ⟨M,c,fun hn T ht R b=>by obtain ⟨w,run,h⟩:=hM hn T ht R b;exact ⟨w,relax run (hc T R),h⟩⟩

end PackingRowIP
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingThreshold
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
abbrev W := List Bool

open PackingFlatMachine (branchP)
abbrev State := ℕ×(W×W)
def zeros (n : ℕ) : W :=List.replicate n false
def zeroP : Fast zeros :=(idP.pairP (constP false)).thenP ⟨replicateList,replicateList_polynomial⟩
def trial (i : ℕ) (h : W) := zeros i++true::h
def poke (s : State) :=
  if s.1=0 then false::frame (frame s.2.2 s.2.1) [true]
  else let rem:=s.1.pred
       false::frame (frame s.2.2 (trial rem s.2.1)) (false::(un rem++prefixBits s.2.1++s.2.2))
def pokeP : Fast poke :=by
  let h : Fast (fun s : State=>s.2.1) := sndP.thenP fstP
  let x : Fast (fun s : State=>s.2.2) := sndP.thenP sndP
  let rem : Fast (fun s : State=>s.1.pred) := fstP.thenP ⟨Realizer.pred,linear_polynomial natPred_linear⟩
  let req0:=((x.thenP quoteP).join h).thenP quoteP
  let last:=(req0.join (constP [true])).pushBit false
  let v:=(rem.thenP zeroP).join (h.pushBit true)
  let req:=((x.thenP quoteP).join v).thenP quoteP
  let save:=(((rem.thenP unaryP).join (h.thenP (⟨prefixRealizer,prefix_polynomial⟩ : Fast prefixBits))).join x).pushBit false
  let test : Fast (fun s : State=>decide (s.1=0)) :=(fstP.pairP (constP 0)).thenP (PackingFlatMachine.eqN)
  exact (branchP test last ((req.join save).pushBit false)).extP (by intro s;simp [poke,frame,trial,Function.comp_def])
def makeStep (p : W×W) :=
  let a:=headU p.1.tail
  let b:=readWord a.2
  (a.1,(p.2.headD false::b.1,b.2))
def stepP : Fast makeStep :=by
  let a : Fast (fun p : W×W=>headU p.1.tail) := (fstP.thenP tailP).thenP headUProgram
  let b:=(a.thenP sndP).thenP (⟨readWordRealizer,readWord_polynomial⟩ : Fast readWord)
  let bit : Fast (fun p : W×W=>p.2.headD false) :=sndP.thenP getFlag
  let h:=(bit.pairP (b.thenP fstP)).thenP (⟨Realizer.cons,linear_polynomial linear_cons⟩ : Fast (fun p : Bool×W=>p.1::p.2))
  exact (a.thenP fstP).pairP (h.pairP (b.thenP sndP))
def controller (s : W×W) :=
  if s.1.isEmpty then let p:=headU s.2;poke (p.1,([],p.2))
  else if s.1.headD false then true::s.2 else poke (makeStep s)
def controllerP : Fast controller :=by
  let n : Fast (fun s : W×W=>headU s.2) :=sndP.thenP headUProgram
  let start:=((n.thenP fstP).pairP ((constP ([]:W)).pairP (n.thenP sndP))).thenP pokeP
  exact branchP flagP start (branchP (fstP.thenP getFlag) (sndP.pushBit true) (stepP.thenP pokeP))
def ctl (w : W) :=controller (readWord w)
def ctlP : Fast ctl :=(⟨readWordRealizer,readWord_polynomial⟩ : Fast readWord).thenP controllerP
def pack (i : ℕ) (h x : W) :=false::(un i++prefixBits h++x)
theorem headStart (R : ℕ) (x : W) : ctl (width [] (un R++x))=poke (R,([],x)) :=by
  simp only [ctl,width,readWord_prefix,controller,List.isEmpty_nil,if_true,unaryReads]
theorem onTrial (i : ℕ) (h x reply : W) : ctl (width (pack i h x) reply)=poke (i,(reply.headD false::h,x)) :=by
  simp only [ctl,width,readWord_prefix,controller,pack,List.isEmpty_cons,Bool.false_eq_true,if_false,List.headD_cons,
    makeStep,List.tail_cons,List.append_assoc,unaryReads,readWord_prefix,Prod.fst,Prod.snd]
theorem onLast (reply : W) : ctl (width [true] reply)=true::reply :=by simp [ctl,width,readWord_prefix,controller]
def history (R best : ℕ) : ℕ→W
  | 0=>[]
  | i+1=>let h:=history R best i
         decide (value (trial (R-(i+1)) h) ≤ best)::h
theorem histLength (R best i : ℕ) : (history R best i).length=i :=by induction i with | zero=>rfl | succ i ih=>simp [history,ih]
theorem valueTrial (i : ℕ) (h : W) : value (trial i h)=2^i*(2*value h+1) :=by
  induction i with
  | zero=>simp [trial,zeros,value];omega
  | succ i ih=>
    change value (List.replicate (i+1) false++true::h)=_
    rw [List.replicate_succ,List.cons_append]
    change 0+2*value (trial i h)=_
    rw [ih,pow_succ'];ring
theorem brackets {R best : ℕ} (hb : best<2^R) (i : ℕ) (hi : i ≤ R) :
    value (history R best i)*2^(R-i) ≤ best ∧ best<(value (history R best i)+1)*2^(R-i) :=by
  induction i with
  | zero=>simpa [history,value] using hb
  | succ i ih=>
    obtain ⟨lo,up⟩:=ih (by omega)
    have e : R-i=(R-(i+1))+1 :=by omega
    rw [e,pow_succ] at lo up
    simp only [history,valueTrial]
    by_cases bit : 2^(R-(i+1))*(2*value (history R best i)+1) ≤ best
    · simp only [bit,decide_true];change (1+2*value (history R best i))*2^(R-(i+1)) ≤ best ∧ _
      change _ ∧ best<(1+2*value (history R best i)+1)*2^(R-(i+1))
      constructor <;> nlinarith
    · simp only [bit,decide_false];change (0+2*value (history R best i))*2^(R-(i+1)) ≤ best ∧ _
      change _ ∧ best<(0+2*value (history R best i)+1)*2^(R-(i+1))
      constructor <;> nlinarith
theorem recovered {R best : ℕ} (hb : best<2^R) : value (history R best R)=best :=by
  have h:=brackets hb R le_rfl;simp only [Nat.sub_self,pow_zero,mul_one] at h;omega

end PackingThreshold
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingThreshold
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
local notation "W" => List Bool

open OAI.ExactQuantumFactoring.BitStackProgram
abbrev TM:=Turing.TM2ComputableAux Bool Bool
def widthBound (x : W) (R L : ℕ) := 6*R+3*x.length+L+15
theorem machine :
    ∀ S : TM,∃ (M : TM) (c : ℕ),∀ (x : W) (R best T L : ℕ) (A : ℕ→W),
      best<2^R → (∀ v : W,v.length=R → OutputsWithin S (frame x v) (A (value v)) T ∧ (A (value v)).length ≤ L) →
      (∀ t : ℕ,t<2^R → (A t).headD false=decide (t ≤ best)) →
      OutputsWithin M (un R++x) (A best) ((x.length+R+T+L+2)^c) :=by
  intro S
  obtain ⟨C,p,prog⟩:=PackingCompiled.realizeFrame ctl (fun _=>0) ctlP.machine (polynomial_expanded ctlP.ok _)
  obtain ⟨M,a,hm⟩:=BinaryTM2.run_dialogue_with_partial_subroutine C S
  let X:=Polynomial.X (R:=ℕ)
  let P:=Polynomial.C a*((X+2)*(p.comp (10*X+15)+3*(3*X+1)+4*(3*X+3)+12)+2)*(X+(3*X+1)+1)
  obtain ⟨c,hc⟩:=polyPower P
  refine ⟨M,c,?_⟩;intro x R best T L A hb sub bits
  let h:=history R best
  let v:=fun i=>if i<R then trial (R-(i+1)) (h i) else h R
  let q:=fun i=>frame x (v i)
  let st:=fun i=>if i<R then pack (R-(i+1)) (h i) x else [true]
  let O:=fun w : W=>A (value (w.drop (quote x).length))
  let base:=widthBound x R L
  let time:=p.eval base
  let Q:=2*x.length+1+R
  let Z:=2*R+x.length+L+4
  let raw:=un R++x
  let seq : ℕ→W:=fun i=>match i with | 0=>frame [] raw | k+1=>frame (st k) (O (q k))
  have hlen (i : ℕ) : (h i).length=i :=histLength _ _ _
  have vl (i : ℕ) (hi : i ≤ R) : (v i).length=R :=by
    dsimp [v];split
    · simp [trial,zeros,hlen];omega
    · exact hlen R
  have Oeq (i : ℕ) : O (q i)=A (value (v i)) :=by simp [O,q,frame,List.drop_append]
  have eqFinal : O (q R)=A best :=by rw [Oeq];simp [v,h,recovered hb]
  have sl (i : ℕ) (hi : i ≤ R) : (st i).length ≤ 2*R+x.length+4 :=by
    dsimp [st];split
    · simp only [pack,un,prefixBits,List.length_cons,List.length_append,List.length_replicate,List.length_nil,hlen];omega
    · simp
  have size (i : ℕ) (hi : i ≤ R) : (q i).length ≤ Q :=by simp only [q,PackingResidueBits.frameSize,vl i hi,Q,le_refl]
  have bound (i : ℕ) (hi : i ≤ R) : (frame (st i) (O (q i))).length+0 ≤ base :=by
    rw [PackingResidueBits.frameSize];have a:=sl i hi;have b:=(sub (v i) (vl i hi)).2
    rw [Oeq];unfold base widthBound;omega
  have pose (i : ℕ) (hi : i ≤ R) : poke (R-i,(h i,x))=false::frame (q i) (st i) :=by
    by_cases sm : i<R
    · have b : (R-i).pred=R-(i+1) :=by simp only [Nat.pred_eq_sub_one];omega
      simp only [poke,show R-i≠0 by omega,if_false,b,q,st,v,if_pos sm,pack]
    · have eq : i=R :=by omega
      subst i;simp only [Nat.sub_self,poke,if_true,q,st,v,lt_self_iff_false,if_false]
  have perform (i : ℕ) (hi : i<R+1) : OutputsWithin C (seq i) (false::frame (q i) (st i)) time :=by
    cases i with
    | zero=>
      have run:=prog [] raw base (by rw [PackingResidueBits.frameSize];simp [raw,un,base,widthBound];omega)
      rw [show raw=un R++x from rfl,headStart] at run
      have p:=pose 0 (Nat.zero_le R);simp only [Nat.sub_zero,h,history] at p
      rw [p] at run;exact run.1
    | succ i=>
      have small : i<R :=by omega
      have run:=prog (st i) (O (q i)) base (bound i (by omega))
      have flag : (O (q i)).headD false=decide (value (v i) ≤ best) :=by
        rw [Oeq,bits]
        simpa [vl i (by omega)] using value_lt (v i)
      have next : (O (q i)).headD false::h i=h (i+1) := by simp only [flag,v,if_pos small,h,history]
      have save : st i=pack (R-(i+1)) (h i) x :=if_pos small
      rw [save,onTrial,next,pose _ (by omega)] at run
      change OutputsWithin C (frame (st i) (O (q i))) _ time
      rw [save];exact run.1
  have stop:=prog (st R) (O (q R)) base (bound R le_rfl)
  have final : OutputsWithin C (seq (R+1)) (true::A best) time :=by
    change OutputsWithin C (frame (st R) (O (q R))) _ time
    have stR : st R=[true] :=if_neg (lt_irrefl R)
    rw [stR,eqFinal,onLast] at stop
    rw [stR,eqFinal];exact stop.1
  have hs (i : ℕ) (hi : i<R+1) : OutputsWithin C (seq i) (false::frame (q i) (st i)) time ∧
      (q i).length ≤ Q ∧ (st i).length ≤ Z ∧ (O (q i)).length ≤ Z ∧ OutputsWithin S (q i) (O (q i)) T ∧
      seq (i+1)=frame (st i) (O (q i)) :=by
    have il : i ≤ R :=by omega
    have sm:=sl i il
    have sp:=sub (v i) (vl i il)
    refine ⟨perform i hi,size i il,by dsimp [Z];omega,?_,?_,rfl⟩
    · rw [Oeq];dsimp [Z];omega
    · rw [Oeq];exact sp.1
  have ran:=hm O raw (A best) (R+1) time Q Z T seq q st rfl (by simpa [frame,quote,List.append_assoc] using hs) final
  obtain ⟨state⟩:=ran;refine ⟨{state with steps_le_m:=state.steps_le_m.trans ?_}⟩
  let z:=x.length+R+T+L+2
  have hx : x.length ≤ z :=by dsimp [z];omega
  have hr : R ≤ z :=by dsimp [z];omega
  have ht : T ≤ z :=by dsimp [z];omega
  have bb : base ≤ 10*z+15 :=by dsimp [base,widthBound,z];omega
  have pt:=Procedure.eval_nat_mono p bb
  have qq : Q ≤ 3*z+1 :=by dsimp [Q,z];omega
  have zz : Z ≤ 3*z+3 :=by dsimp [Z,z];omega
  have h:=hc z (by dsimp [z];omega)
  refine le_trans ?_ h
  simp only [P,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_comp]
  change a*((R+1+1)*(p.eval base+3*Q+4*Z+12)+2)*(T+Q+1) ≤ _;gcongr <;> omega

end PackingThreshold
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingKnapsack
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
abbrev W := List Bool

open PackingRowIP
def lower {n : ℕ} (i : Fin n) : Row n :=(fun j=>if j=i then -1 else 0,0)
def upper {n : ℕ} (b : ℕ) (i : Fin n) : Row n :=(fun j=>if j=i then 1 else 0,(b:ℚ))
def capacity (I : Instance) (r : Fin I.d→Fin I.d) : Row I.d :=
  (fun j=>(I.s j*I.d:ℕ),(I.B:ℚ)-(PackingResidueBranch.letter I r:ℚ))
def objective {n : ℕ} (u : Fin n→ℚ) (t : ℚ) : Row n :=(fun j=> -u j,-t)
def system (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) (t : ℚ) :=
  List.ofFn (lower (n:=I.d))++List.ofFn (upper I.B)++[capacity I r,objective u t]
def weight (I : Instance) (r : Fin I.d→Fin I.d) (y : Fin I.d→ℕ) :=∑ i,I.s i*((r i).val+I.d*y i)
def score {n : ℕ} (u : Fin n→ℚ) (y : Fin n→ℕ) :=∑ i,u i*(y i:ℚ)
def meets {n : ℕ} (x : Fin n→ℝ) (p : Row n) :=∑ i,(p.1 i:ℝ)*x i ≤ (p.2:ℝ)
theorem testLower {n : ℕ} (i : Fin n) (x : Fin n→ℝ) : meets x (lower i) ↔ 0 ≤ x i :=by
  simp [meets,lower,apply_ite Rat.cast,ite_mul]
theorem testUpper {n : ℕ} (b : ℕ) (i : Fin n) (x : Fin n→ℝ) : meets x (upper b i) ↔ x i ≤ (b:ℝ) :=by
  simp [meets,upper,apply_ite Rat.cast,ite_mul]
theorem testObjective {n : ℕ} (t : ℚ) (u : Fin n→ℚ) (x : Fin n→ℝ) :
    meets x (objective u t) ↔ (t:ℝ) ≤ ∑ i,(u i:ℝ)*x i :=by
  simp [meets,objective,Finset.sum_neg_distrib]
theorem systemSpec (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) (t : ℚ) (x : Fin I.d→ℝ) :
    x∈region (system I r u t) ↔ (∀ i,0 ≤ x i) ∧ (∀ i,x i ≤ I.B) ∧
      (∑ i,(((I.s i*I.d:ℕ):ℝ))*x i ≤ (I.B:ℝ)-(PackingResidueBranch.letter I r:ℝ)) ∧
      (t:ℝ) ≤ ∑ i,(u i:ℝ)*x i :=by
  change (∀ row∈system I r u t,meets x row) ↔ _
  simp [system,List.mem_append,List.mem_ofFn,or_imp,forall_and,meets] at *
  -- The two unit rows and the last two dense rows are tested independently.
  all_goals first | rfl | simp [lower,upper,capacity,objective,apply_ite Rat.cast,ite_mul,Finset.sum_neg_distrib,and_assoc]
theorem bounded (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) (t : ℚ) :
    ∀ x∈region (system I r u t),∀ i,|x i| ≤ (I.B:ℝ) :=by
  intro x hx i
  have a:=(systemSpec I r u t x).mp hx;simpa only [abs_of_nonneg (a.1 i)] using a.2.1 i
theorem itemBound (I : Instance) (r : Fin I.d→Fin I.d) (z : Fin I.d→ℕ) (hz : weight I r z ≤ I.B) (i : Fin I.d) : z i ≤ I.B :=by
  have f:=Finset.single_le_sum (f:=fun j=>I.s j*((r j).val+I.d*z j)) (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
  have a:=I.s_pos i;have d:=I.d_pos
  have h1:=Nat.le_mul_of_pos_left (z i) d
  have h2:=Nat.le_mul_of_pos_left ((r i).val+I.d*z i) a
  unfold weight at hz;omega
theorem weightEq (I : Instance) (r : Fin I.d→Fin I.d) (z : Fin I.d→ℕ) :
    weight I r z=PackingResidueBranch.letter I r+∑ i,(I.s i*I.d)*z i :=by
  simp [weight,PackingResidueBranch.letter,Nat.mul_add,Finset.sum_add_distrib,Nat.mul_assoc]
theorem naturalMember (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) (t : ℚ) (z : Fin I.d→ℕ) :
    (fun i=>(z i:ℝ))∈region (system I r u t) ↔ weight I r z ≤ I.B ∧ t ≤ score u z :=by
  rw [systemSpec]
  have cap : (∑ i,((I.s i*I.d:ℕ):ℝ)*(z i:ℝ)) ≤ (I.B:ℝ)-(PackingResidueBranch.letter I r:ℝ) ↔ weight I r z ≤ I.B := by
    rw [le_sub_iff_add_le,weightEq,Nat.add_comm]
    norm_cast
  have sc : (t:ℝ) ≤ ∑ i,(u i:ℝ)*(z i:ℝ) ↔ t ≤ score u z := by unfold score;norm_cast
  rw [cap,sc]
  exact ⟨fun h=>h.2.2,fun h=>⟨fun _=>by positivity,fun i=>by exact_mod_cast itemBound I r z h.1 i,h⟩⟩
theorem integerMember (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) (t : ℚ) (z : Fin I.d→ℤ)
    (hz : zCast z∈region (system I r u t)) :
    (∀ i,0 ≤ z i) ∧ weight I r (fun i=>(z i).toNat) ≤ I.B ∧ t ≤ score u (fun i=>(z i).toNat) :=by
  have pos (i : Fin I.d) : 0 ≤ z i :=by have h:=((systemSpec _ _ _ _ _).mp hz).1 i;change (0:ℝ) ≤ (z i:ℝ) at h;exact_mod_cast h
  have eq : (fun i=>((z i).toNat:ℝ))=zCast z :=by funext i;change ((z i).toNat:ℝ)=(z i:ℝ);exact_mod_cast Int.toNat_of_nonneg (pos i)
  exact ⟨pos,(naturalMember I r u t _).mp (eq.symm ▸ hz)⟩

end PackingKnapsack
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingKnapsack
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
local notation "W" => List Bool

open PackingFlatMachine (mapRange branchP)
abbrev ei:=ExponomialAssortment.FPTAS.encodeInt
def nextInt (w : W) :=(readWord w.tail).2
def nextIntP : Fast nextInt := (tailP.thenP (⟨readWordRealizer,readWord_polynomial⟩ : Fast readWord)).thenP sndP
def iterateP : Fast (fun p : ℕ×W=>nextInt^[p.1] p.2) :=by
  have h (w : W) : volume (nextInt w) ≤ volume w+0 :=by
    have a:=readWord_rest_volume w.tail
    have b :=tailList_volume w
    exact a.trans (by omega)
  exact ⟨nextIntP.machine.iterate,polynomial_iterate nextIntP.ok 0 h⟩
def piece (w : W) :=if w.isEmpty then [] else prefixBits (readWord w.tail).1
def pieceP : Fast piece :=by
  let nz:=(idP.pairP (constP ([]:W))).thenP flagP
  let b:=((tailP.thenP (⟨readWordRealizer,readWord_polynomial⟩ : Fast readWord)).thenP fstP).thenP (⟨prefixRealizer,prefix_polynomial⟩ : Fast prefixBits)
  exact branchP nz (constP []) b
def unsigned (n : ℕ) (w : W) :=(List.range n).flatMap (fun i=>piece (nextInt^[i] w))
def finish (w : W) :=unsigned w.tail.length w.tail
def finishP : Fast finish :=by
  let part:=((fstP.pairP (sndP.thenP tailP)).thenP iterateP).thenP pieceP
  exact ((mapRange (tailP.thenP PackingInstanceTape.listP) part).thenP (⟨flattenList,flattenList_polynomial⟩ : Fast (List.flatten (α:=Bool)))).extP
    (by intro w;simp only [finish,unsigned,List.flatMap_def,Function.comp_apply])
theorem recurrence (n : ℕ) (w : W) : unsigned (n+1) w=piece w++unsigned n (nextInt w) :=by
  simp only [unsigned,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,Function.iterate_zero_apply]
  congr 1
theorem strip (xs : List ℤ) (k : ℕ) (hk : xs.length ≤ k) :
    unsigned k (xs.flatMap ei)=xs.flatMap (fun z=>en z.natAbs) :=by
  induction xs generalizing k with
  | nil=>simp [unsigned,piece,nextInt,show ∀i:ℕ,nextInt^[i] []=[] by intro i;exact Function.iterate_fixed (by decide : nextInt []=[]) i]
  | cons z xs ih=>
    cases k with
    | zero=>simp at hk
    | succ k=>
      rw [recurrence]
      simp only [List.flatMap_cons,ei,ExponomialAssortment.FPTAS.encodeInt,List.cons_append,piece,List.isEmpty_cons,Bool.false_eq_true,
        if_false,List.tail_cons,readOne,Prod.fst,Prod.snd,prefix_natBits,PackingPolarBits.natEq,nextInt]
      rw [ih _ (by simpa using hk)]
theorem finalEncoding {d : ℕ} (z : Fin d→ℤ) (hz : ∀ i,0 ≤ z i) :
    finish (true::encodeIntVec z)=encodeNatVec (fun i=>(z i).toNat) :=by
  have code : (List.ofFn z).flatMap ei=encodeIntVec z :=by simp [encodeIntVec,ei,List.flatMap_def,List.map_ofFn,Function.comp_def]
  have lg : d ≤ (encodeIntVec z).length :=by
    simp only [encodeIntVec,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]
    calc
      d=∑ _i : Fin d,1 :=by simp
      _ ≤ _:=Finset.sum_le_sum fun i _=>by simp [ExponomialAssortment.FPTAS.encodeInt]
  have h:=strip (List.ofFn z) (encodeIntVec z).length (by simpa using lg)
  rw [code] at h
  change unsigned _ _=_
  refine h.trans ?_
  have eq (i : Fin d) : (z i).natAbs=(z i).toNat :=by have h:=hz i;omega
  simp only [List.flatMap_def,List.map_ofFn,Function.comp_def,eq,en,encodeNatVec]

end PackingKnapsack
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingKnapsack
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
local notation "W" => List Bool

open PackingFlatMachine (repr reprWord word wzero mapRange consOne plusList branchP reprNeg)
open PackingRowIP
open PackingResidueBits (PP dp suffixP prefixP)
abbrev RawR:=SignedVector×SignedWords
abbrev RowData:=ℕ×(SignedWords×(SignedVector×(SignedVector×(SignedWords×SignedWords))))
-- Dimension, capacity, size row multiplied by the dimension, objective coefficients, and the two right hand sides.
def K (n : ℕ) :=4*(n+1)^2
def rounds (n : ℕ) :=2*K n+1
def scaleP : Fast K := by
  let add:= idP.plus (constP 1)
  exact ((constP 4).times (add.times add)).extP (by intro n;simp [K,pow_two])
def roundsP : Fast rounds := ((constP 2).times scaleP).plus (constP 1)
def denominator (k : ℕ) :=List.replicate k false++[true]
def denomP : Fast denominator :=PackingThreshold.zeroP.join (constP [true])
theorem valDen (k : ℕ) : value (denominator k)=2^k :=by
  induction k with
  | zero=>rfl
  | succ k ih=>change value (List.replicate (k+1) false++[true])=_;rw [List.replicate_succ,List.cons_append];change 0+2*value (denominator k)=_;rw [ih,pow_succ'];omega
def level (n t : ℕ) : ℚ :=(t:ℚ)/(2:ℚ)^K n
def dyadic (s : W×W) : SignedWords :=(false,(s.2,denominator (K s.1.length)))
def dyadicP : Fast dyadic := (constP false).pairP (sndP.pairP (((fstP.thenP PackingInstanceTape.listP).thenP scaleP).thenP denomP))
theorem dyadicOK (x v : W) : repr (dyadic (x,v)) (level x.length (value v)) :=by
  refine ⟨by change 0<value (denominator _);rw [valDen];positivity,?_⟩
  simp [dyadic,level,signedFractionValue,signedValue,valDen]
def rowWire (p : RawR) :=serializeRow p.1++rationalBits p.2
def rowWireP : Fast rowWire :=(fstP.thenP vecW).join (sndP.thenP (⟨rationalBitsRealizer,rationalBits_polynomial⟩ : Fast rationalBits))
theorem wireOK {n : ℕ} (s : RawR) (r : Row n) (a : Rep s.1 r.1) (b : repr s.2 r.2) : rowWire s=code r :=by
  exact congrArg₂ List.append ((serializeRationalVector_rep _ _ a).trans (vecEq _)) (PackingFlatMachine.wordOutput b)
def unitRow (negative : Bool) (s : ℕ×RowData) : RawR :=
  (PackingFlatMachine.twice s.2.1 s.1 (word (if negative then -1 else 1)) s.1 wzero,if negative then wzero else s.2.2.1)
def unitP (negative : Bool) : Fast (unitRow negative) :=by
  let n : Fast (fun p : ℕ×RowData=>p.2.1) :=sndP.thenP fstP
  let v : Fast (fun p : ℕ×RowData=>((p.1,word (if negative then -1 else 1)),(p.1,wzero))) :=(fstP.pairP (constP (word (if negative then -1 else 1)))).pairP (fstP.pairP (constP wzero))
  let a:=(n.pairP v).thenP PackingFlatMachine.sparseP
  cases negative
  · exact a.pairP ((sndP.thenP sndP).thenP fstP)
  · exact a.pairP (constP wzero)
def capRow (s : RowData) : RawR :=(s.2.2.1,s.2.2.2.2.1)
def capRowP : Fast capRow :=
  ((sndP.thenP sndP).thenP fstP).pairP ((((sndP.thenP sndP).thenP sndP).thenP sndP).thenP fstP)
def profitRow (s : RowData) : RawR := (s.2.2.2.1.map signedFractionNeg,signedFractionNeg s.2.2.2.2.2)
def profitP : Fast profitRow :=
  ((((sndP.thenP sndP).thenP sndP).thenP fstP).thenP (⟨mapList signedFractionNegRealizer,polynomial_mapList signedFractionNeg_polynomial⟩ :
    Fast (fun v : SignedVector=>v.map signedFractionNeg))).pairP
    (((((sndP.thenP sndP).thenP sndP).thenP sndP).thenP sndP).thenP PackingFlatMachine.negWord)
def words (s : RowData) := (List.range s.1).map (fun i=>rowWire (unitRow true (i,s)))++
  (List.range s.1).map (fun i=>rowWire (unitRow false (i,s)))++[rowWire (capRow s),rowWire (profitRow s)]
def wordsP : Fast words :=by
  let bounds:=plusList (mapRange fstP ((unitP true).thenP rowWireP)) (mapRange fstP ((unitP false).thenP rowWireP))
  let tail:=((capRowP.thenP rowWireP).thenP consOne)
  exact plusList bounds (plusList tail ((profitP.thenP rowWireP).thenP consOne))
def emit (s : RowData) :=
  let xs:=words s
  un s.1++rationalBits s.2.1++un xs.length++listBody xs
def emitP : Fast emit :=by
  let hd : Fast (fun s : RowData=>un s.1++rationalBits s.2.1) :=(fstP.thenP unaryP).join ((sndP.thenP fstP).thenP (⟨rationalBitsRealizer,rationalBits_polynomial⟩ : Fast rationalBits))
  let ls:=(wordsP.thenP (⟨listLength,listLength_polynomial⟩ : Fast (List.length (α:=W)))).thenP unaryP
  let qp : Fast prefixBits :=⟨prefixRealizer,prefix_polynomial⟩
  let rows:=((wordsP.thenP (⟨mapList qp.machine,polynomial_mapList qp.ok⟩ : Fast (fun l : List W=>l.map prefixBits))).thenP
    (⟨flattenList,flattenList_polynomial⟩ : Fast (List.flatten (α:=Bool))))
  exact (((hd.join ls).join rows)).extP (by intro x;simp only [emit,listBody,List.flatMap_def,Function.comp_apply])
abbrev Param:=PP×(W×W)
def dataRow (p : Param) : RowData :=
  let s:=p.1
  let size:=PackingResidueBranch.bitNatVec (s.1,s.2.2.1)
  let d:=unsignedIntegerWord (PackingResidueBits.dBits s)
  let R:=PackingResidueBranch.bitNatVec (s.1,s.2.2.2.2.2.2)
  let B:=unsignedIntegerWord s.2.1
  let u:=(readMany s.1 (PackingResidueBits.tailOf s)).1
  (s.1,(B,(size.map (fun a=>canonicalMul (a,d)),(u,(canonicalSub (B,signedDot (size,R)),dyadic p.2)))))
def dataP : Fast dataRow :=by
  let d : Fast (fun s : Param=>s.1.1) :=fstP.thenP dp
  let sBits : Fast (fun s : Param=>s.1.2.2.1) :=((fstP.thenP sndP).thenP sndP).thenP fstP
  let size:=(d.pairP sBits).thenP PackingResidueBranch.natVecP
  let D : Fast (fun s : Param=>unsignedIntegerWord (PackingResidueBits.dBits s.1)) :=(fstP.thenP PackingResidueBits.dbitsP).thenP PackingResidueBranch.posP
  let A:=(size.pairP D).thenP (⟨mapEnvironment canonicalMulRealizer,polynomial_mapEnvironment canonicalMul_polynomial⟩ :
    Fast (fun p : SignedVector×SignedWords=>p.1.map (fun a=>canonicalMul (a,p.2))))
  let res:=(d.pairP (fstP.thenP suffixP)).thenP PackingResidueBranch.natVecP
  let B : Fast (fun s : Param=>unsignedIntegerWord s.1.2.1) :=((fstP.thenP sndP).thenP fstP).thenP PackingResidueBranch.posP
  let dot:=(size.pairP res).thenP (⟨signedDotRealizer,signedDot_polynomial⟩ : Fast signedDot)
  let rhs:=(B.pairP dot).thenP (⟨canonicalSubRealizer,canonicalSub_polynomial⟩ : Fast canonicalSub)
  let ob:=((d.pairP (fstP.thenP PackingResidueBits.tailProg)).thenP (⟨readManyRealizer,readMany_polynomial⟩ : Fast (fun z : ℕ×W=>readMany z.1 z.2))).thenP fstP
  exact d.pairP (B.pairP (A.pairP (ob.pairP (rhs.pairP (sndP.thenP dyadicP)))))
def preQuery (w : W) :=let p:=readWord w;emit (dataRow (parse p.1,p))
def field (w : W) :=fieldMagnitude (readWord w).1
def preR : Realizer preQuery :=
  (((readWordRealizer.comp Realizer.fst).comp parseR).pair readWordRealizer).comp (dataP.thenP emitP).machine
theorem preBound : Expanded preR field :=
  expanded_comp (expanded_pair (polynomial_comp_expanded (polynomial_comp readWord_polynomial (linear_polynomial linear_fst)) parseBound)
    (polynomial_expanded readWord_polynomial _)) (dataP.thenP emitP).ok

end PackingKnapsack
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingKnapsack
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
local notation "W" => List Bool

open PackingRowIP PackingFlatMachine
open PackingResidueBits (PP)
def original (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) :=encodeInstance I++encodeResidue r++encVec u
def Bs (I : Instance) := unsignedIntegerWord (natBits I.B)
theorem wordD (I : Instance) (extra : W) : PackingResidueBits.dBits (expected I extra)=natBits I.d :=
  PackingResidueBits.getDword I
theorem productRep {n : ℕ} (a : Fin n→ℚ) (A : SignedVector) (ha : Rep A a) (d : ℚ) (D : SignedWords) (hd : repr D d) :
    Rep (A.map (fun w=>canonicalMul (w,D))) (fun i=>a i*d) :=by
  obtain ⟨cs,rfl,hc,hv⟩:=ha
  refine ⟨fun i=>canonicalMul (cs i,D),by simp [List.map_ofFn,Function.comp_def],fun i=>canonicalMul_denpos _ _ (hc i) hd.1,?_⟩
  intro i
  have eq : signedFractionValue (cs i)=a i :=Rat.cast_injective (α:=ℝ) (hv i)
  change ((signedFractionValue (canonicalMul (cs i,D)):ℚ):ℝ)=_
  rw [canonicalMul_value _ _ (hc i) hd.1,eq,hd.2];rfl
theorem negRep {n : ℕ} (a : Fin n→ℚ) (A : SignedVector) (ha : Rep A a) :
    Rep (A.map signedFractionNeg) (fun i=> -a i) :=by
  obtain ⟨cs,rfl,hc,hv⟩:=ha
  refine ⟨fun i=>signedFractionNeg (cs i),by simp [List.map_ofFn,Function.comp_def],fun i=>hc i,?_⟩
  intro i;change ((signedFractionValue (signedFractionNeg (cs i)):ℚ):ℝ)=_
  rw [signedFractionNeg_value,Rat.cast_neg,hv i];simp [rationalVector]
theorem unitOK (I : Instance) (s : RowData) (nd : s.1=I.d) (hb : repr s.2.1 (I.B:ℚ)) (i : Fin I.d) (neg : Bool) :
    rowWire (unitRow neg (i.val,s))=code (if neg then lower i else upper I.B i) :=by
  have eq (v : ℚ) : (coef (n:=I.d) i.val v i.val 0)=(fun j=>if j=i then v else 0) :=by
    funext j;simp [coef,Fin.val_inj]
  cases neg
  · apply wireOK _ _ _ hb
    dsimp only [unitRow,upper,Prod.fst,Prod.snd,Bool.false_eq_true,if_false];rw [nd,←eq]
    exact twiceOK _ _ _ (reprWord 1) (reprWord 0)
  · apply wireOK _ _ _ (reprWord 0)
    dsimp only [unitRow,lower,Prod.fst,Prod.snd,if_true];rw [nd,←eq]
    exact twiceOK _ _ _ (reprWord (-1)) (reprWord 0)
def correct (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) (t : ℚ) (s : RowData) : Prop :=
  s.1=I.d ∧ repr s.2.1 (I.B:ℚ) ∧ Rep s.2.2.1 (capacity I r).1 ∧ Rep s.2.2.2.1 u ∧
  repr s.2.2.2.2.1 (capacity I r).2 ∧ repr s.2.2.2.2.2 t
theorem dataCorrect (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) (v : W) :
    correct I r u (level (original I r u).length (value v))
    (dataRow (expected I (encodeResidue r++encVec u),(original I r u,v))) :=by
  let pp:=expected I (encodeResidue r++encVec u)
  let sz:=PackingResidueBranch.bitNatVec (pp.1,pp.2.2.1)
  let rv:=PackingResidueBranch.bitNatVec (pp.1,pp.2.2.2.2.2.2)
  have ha : Rep sz (fun i=>(I.s i:ℚ)) :=PackingResidueBranch.bitsRep I.s _
  have hr : Rep rv (fun i=>((r i:ℕ):ℚ)) :=PackingResidueBranch.bitsRep _ _
  have hc:=dotRep ha hr
  have cap:=natRepr I.B
  have intDot : signedFractionValue (signedDot (sz,rv))=(PackingResidueBranch.letter I r:ℚ) :=by simpa [PackingResidueBranch.letter,dotProduct] using hc.2
  have dv : repr (unsignedIntegerWord (PackingResidueBits.dBits pp)) (I.d:ℚ) :=by rw [wordD];exact natRepr _
  have hv:=readsVec u [];simp only [List.append_nil] at hv
  have tail : PackingResidueBits.tailOf pp=encVec u :=by simp only [PackingResidueBits.tailOf,pp,expected,encodeResidue,skipNatVec,Prod.snd,Prod.fst]
  refine ⟨rfl,natRepr _,?_,?_,?_,dyadicOK _ _⟩
  · have rep:=productRep _ _ ha _ _ dv
    have e : (fun i : Fin I.d=>(I.s i:ℚ)*(I.d:ℚ))=(capacity I r).1 :=by funext i;simp [capacity]
    rw [e] at rep;exact rep
  · change Rep (readMany I.d (PackingResidueBits.tailOf pp)).1 u;rw [tail,hv];exact rationalWords_rep _
  · refine ⟨canonicalSub_denpos _ _ cap.1 hc.1,?_⟩
    change signedFractionValue (canonicalSub (unsignedIntegerWord (natBits I.B),signedDot (sz,rv)))=_
    rw [canonicalSub_value _ _ cap.1 hc.1,cap.2,intDot];rfl
theorem written (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) (t : ℚ) (s : RowData) (h : correct I r u t s) :
    emit s=PackingRowIP.problem (I.B:ℚ) (system I r u t) :=by
  have both (n : Bool) : (List.range s.1).map (fun i=>rowWire (unitRow n (i,s))) =
      List.ofFn (fun i : Fin I.d=>code (if n then lower i else upper I.B i)) :=by
    apply List.ext_getElem (by simp [h.1]);intro i hi hj
    let j : Fin I.d:=⟨i,by simpa using hj⟩
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact unitOK I s h.1 h.2.1 j n
  have wa:=wireOK (capRow s) (capacity I r) h.2.2.1 h.2.2.2.2.1
  have wb:=wireOK (profitRow s) (objective u t) (negRep u _ h.2.2.2.1) (reprNeg h.2.2.2.2.2)
  have w : words s=(system I r u t).map code :=by simp only [words,both,wa,wb,if_true,Bool.false_eq_true,if_false,system,
    List.map_append,List.map_ofFn,List.map_cons,List.map_nil,Function.comp_def]
  simp only [emit,w,PackingRowIP.problem,h.1,List.length_map,wordOutput h.2.1]
theorem exactRequest (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) (v : W) :
    preQuery (width (original I r u) v)=PackingRowIP.problem (I.B:ℚ) (system I r u (level (original I r u).length (value v))) :=by
  have eq : original I r u=encodeInstance I++(encodeResidue r++encVec u) :=by simp [original,List.append_assoc]
  have parseO : parse (original I r u)=expected I (encodeResidue r++encVec u) :=by rw [eq,parseCorrect]
  simp only [preQuery,width,readWord_prefix,Prod.fst,Prod.snd,parseO]
  apply written _ _ _ _ _ (dataCorrect I r u v)
theorem exactField (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) (v : W) :
    field (width (original I r u) v)=I.d :=by simp only [field,width,readWord_prefix,Prod.fst,original,List.append_assoc,fieldCost]

end PackingKnapsack
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingKnapsack
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
local notation "W" => List Bool

open Finset
open HMBinPacking
def jac {n : ℕ} (u : Fin n→ℚ) :=∏ i,(u i).den
theorem scaled {n : ℕ} (u : Fin n→ℚ) (y : Fin n→ℕ) : ∃ z : ℤ,(jac u:ℚ)*score u y=(z:ℚ) :=by
  classical
  let v:=fun i : Fin n=>(u i).num*((∏ j∈univ.erase i,(u j).den):ℕ)
  have one (i : Fin n) : (jac u:ℚ)*u i=(v i:ℚ) :=by
    let t:=∏ j∈univ.erase i,(u j).den
    have e : (u i).den*t=jac u :=Finset.mul_prod_erase Finset.univ (fun j => (u j).den) (Finset.mem_univ i)
    have hh:= (div_eq_iff (show ((u i).den:ℚ)≠0 by exact_mod_cast (u i).den_ne_zero)).mp (u i).num_div_den
    rw [←e,Nat.cast_mul];simp only [v,Int.cast_mul,Int.cast_natCast]
    change ((u i).den:ℚ)*(t:ℚ)*u i= (u i).num*(t:ℚ)
    linear_combination -(t:ℚ)*hh
  refine ⟨∑ i,v i*(y i:ℤ),?_⟩
  simp only [score,Finset.mul_sum,Int.cast_sum,Int.cast_mul,Int.cast_natCast,←mul_assoc,one]
theorem jacBound {n : ℕ} (u : Fin n→ℚ) : jac u ≤ 2^(encVec u).length :=by
  have h : jac u ≤ ∏ i,2^(u i).den.size :=Finset.prod_le_prod' fun i _=>(Nat.lt_size_self _).le
  rw [Finset.prod_pow_eq_pow_sum] at h
  refine h.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [PackingFlatMachine.vecLength]
  exact Finset.sum_le_sum fun i _=>by rw [PackingFlatMachine.encLength];omega
theorem gap {n : ℕ} (u : Fin n→ℚ) (y z : Fin n→ℕ) (K : ℕ) (hK : (encVec u).length ≤ K) (lt : score u y<score u z) :
    1 ≤ (2:ℚ)^K*(score u z-score u y) :=by
  obtain ⟨a,ha⟩:=scaled u y;obtain ⟨b,hb⟩:=scaled u z
  have J : 0<jac u :=Finset.prod_pos fun i _=>(u i).den_pos
  have ilt : a<b :=by exact_mod_cast (show (a:ℚ)<(b:ℚ) by rw [←ha,←hb];exact mul_lt_mul_of_pos_left lt (by exact_mod_cast J))
  have sub : (1:ℚ) ≤ (b:ℚ)-(a:ℚ) :=by exact_mod_cast (show (1:ℤ) ≤ b-a by omega)
  have ub : (jac u:ℚ) ≤ (2:ℚ)^K :=by exact_mod_cast (jacBound u).trans (Nat.pow_le_pow_right (by decide) hK)
  rw [←ha,←hb,←mul_sub] at sub;exact sub.trans (mul_le_mul_of_nonneg_right ub (sub_pos.mpr lt).le)
theorem affine (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) (y : Fin I.d→ℕ) :
    (∑ i,(u i:ℝ)*(((r i).val+I.d*y i:ℕ):ℝ)) =
    (∑ i,(u i:ℝ)*((r i).val:ℝ))+(I.d:ℝ)*(score u y:ℝ) :=by
  simp only [score,Nat.cast_add,Nat.cast_mul,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;ring
theorem initialFacts (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) :
    I.d ≤ (original I r u).length ∧ I.B.size ≤ (original I r u).length ∧ (encVec u).length ≤ (original I r u).length :=by
  have h:=PackingResidueBits.facts I
  simp only [original,List.length_append];change I.d ≤ inputLength I+_+_ ∧ I.B.size ≤ inputLength I+_+_ ∧ _;omega
theorem scoreUpper (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) (y : Fin I.d→ℕ) (hy : weight I r y ≤ I.B) :
    score u y ≤ (2:ℚ)^K (original I r u).length :=by
  let l:=(original I r u).length
  obtain ⟨d,b,ell⟩:=initialFacts I r u
  have ht : I.B ≤ 2^l :=(Nat.lt_size_self I.B).le.trans (Nat.pow_le_pow_right (by decide) b)
  have hd : I.d ≤ 2^l :=d.trans (Nat.lt_two_pow_self.le)
  have num (i : Fin I.d) : u i ≤ (2:ℚ)^l :=by
    have h0:=PackingFlatMachine.component u i
    rw [PackingFlatMachine.encLength] at h0
    have h1 : (u i).num.natAbs.size ≤ l :=by dsimp [l];omega
    have he:=(Nat.lt_size_self (u i).num.natAbs).le.trans (Nat.pow_le_pow_right (by decide) h1)
    have a : (u i).num ≤ ((2^l:ℕ):ℤ) :=Int.le_natAbs.trans (by exact_mod_cast he)
    have den : (1:ℚ) ≤ (u i).den :=by exact_mod_cast (u i).den_pos
    rw [←(u i).num_div_den]
    apply (div_le_iff₀ (by positivity)).2
    exact (show ((u i).num:ℚ) ≤ (2:ℚ)^l by exact_mod_cast a).trans (le_mul_of_one_le_right (by positivity) den)
  have sm : score u y ≤ (I.d:ℚ)*((2:ℚ)^l*I.B) :=by
    have h:=Finset.sum_le_sum (s:=univ) fun i _=>mul_le_mul (num i) (show (y i:ℚ) ≤ (I.B:ℚ) by exact_mod_cast itemBound I r y hy i) (by positivity) (by positivity)
    simpa [score,mul_comm,mul_left_comm,mul_assoc] using h
  have hf : (I.d:ℚ) ≤ (2:ℚ)^l :=by exact_mod_cast hd
  have hb : (I.B:ℚ) ≤ (2:ℚ)^l :=by exact_mod_cast ht
  calc
    _ ≤ _ :=sm
    _ ≤ (2:ℚ)^l*((2:ℚ)^l*2^l) :=by gcongr
    _ = (2:ℚ)^(l+l+l) :=by rw [pow_add,pow_add];ring
    _ ≤ _ :=pow_le_pow_right₀ (by norm_num) (by change l+l+l ≤ 4*(l+1)^2;nlinarith)
def criter (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) (y : Fin I.d→ℕ) : Prop :=
  weight I r y ≤ I.B ∧ (fun i=>(((r i).val+I.d*y i:ℕ):ℝ))∈Pr I r ∧
    IsGreatest ((fun x : Fin I.d→ℝ=>∑ i,(u i:ℝ)*x i) '' Pr I r) (∑ i,(u i:ℝ)*(((r i).val+I.d*y i:ℕ):ℝ)) ∧
    IsGreatest ((fun z : Fin I.d→ℕ=>∑ i,(u i:ℝ)*(((r i).val+I.d*z i:ℕ):ℝ)) '' {z | weight I r z ≤ I.B})
      (∑ i,(u i:ℝ)*(((r i).val+I.d*y i:ℕ):ℝ))
theorem largeK (l : ℕ) : l ≤ K l :=by change l ≤ 4*(l+1)^2;nlinarith
theorem thresholdChoice (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) (hr : PackingResidueBranch.letter I r ≤ I.B) :
    let l:=(original I r u).length
    ∃ b : ℕ,b<2^rounds l ∧ (∀ t : ℕ,(∃ z : Fin I.d→ℤ,zCast z∈PackingRowIP.region (system I r u (level l t))) ↔ t ≤ b) ∧
    ∀ z : Fin I.d→ℕ,weight I r z ≤ I.B → level l b ≤ score u z → criter I r u z :=by
  let l:=(original I r u).length
  let Z:=(2:ℚ)^K l
  have zp : 0<Z :=by dsimp [Z];positivity
  have data:=HMBinPacking.lenstra_residue_optimization I r hr
  obtain ⟨y,fy,mem,maxP,maxZ⟩:=data.2.2.2 u
  have bound (z : Fin I.d→ℕ) (fz : weight I r z ≤ I.B) : score u z ≤ score u y :=by
    have le:=maxZ.2 (Set.mem_image_of_mem _ fz)
    rw [affine,affine] at le
    have d : (0:ℝ)<I.d :=by exact_mod_cast I.d_pos
    by_contra! h
    have hr : (score u y:ℝ)<(score u z:ℝ) :=by exact_mod_cast h
    have bad:=mul_lt_mul_of_pos_left hr d
    linarith only [le,bad]
  have zero : weight I r (fun _=>0) ≤ I.B :=by simpa [weight,PackingResidueBranch.letter] using hr
  have nonneg : 0 ≤ score u y :=by simpa [score] using bound _ zero
  let b:=⌊score u y*Z⌋₊
  have prod : 0 ≤ score u y*Z :=mul_nonneg nonneg zp.le
  have check (t : ℕ) : level l t ≤ score u y ↔ t ≤ b :=by
    rw [Nat.le_floor_iff prod];exact div_le_iff₀ zp
  have upper : b<2^rounds l :=by
    apply (Nat.floor_lt prod).mpr
    change score u y*Z<((2^rounds l:ℕ):ℚ)
    simp only [rounds,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,show 2*K l=K l+K l by omega,pow_add]
    have s:=scoreUpper I r u y fy
    change score u y*Z<Z*Z*2
    exact (mul_le_mul_of_nonneg_right s zp.le).trans_lt (by nlinarith only [mul_pos zp zp])
  refine ⟨b,upper,?_,?_⟩
  · intro t;constructor
    · rintro ⟨z,hz⟩
      obtain ⟨_,fz,sz⟩:=integerMember I r u _ z hz
      exact (check t).mp (sz.trans (bound _ fz))
    · intro h;refine ⟨fun i=>(y i:ℤ),?_⟩
      exact (naturalMember I r u _ y).mpr ⟨fy,(check t).mpr h⟩
  · intro z fz sz
    have eq : score u z=score u y :=by
      apply le_antisymm (bound _ fz)
      by_contra! lt
      have ee:=(initialFacts I r u).2.2
      have k : (encVec u).length ≤ K l :=ee.trans (largeK l)
      have g:=gap u z y (K l) k lt
      have lo : (b:ℚ) ≤ score u z*Z :=(div_le_iff₀ zp).mp sz
      have hi:=Nat.lt_floor_add_one (score u y*Z)
      change score u y*Z<(b:ℚ)+1 at hi
      change 1 ≤ Z*(score u y-score u z) at g;nlinarith only [lo,hi,g]
    have e : (∑ i,(u i:ℝ)*(((r i).val+I.d*z i:ℕ):ℝ))=(∑ i,(u i:ℝ)*(((r i).val+I.d*y i:ℕ):ℝ)) :=by rw [affine,affine,eq]
    refine ⟨fz,data.2.2.1 z fz,?_,?_⟩ <;> rw [e]
    · exact maxP
    · exact maxZ

end PackingKnapsack
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingKnapsack
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
local notation "W" => List Bool

open PackingRowIP
open OAI.ExactQuantumFactoring.BitStackProgram
abbrev TM:=Turing.TM2ComputableAux Bool Bool
def askBudget (n : ℕ) :=3*n+rounds n+1
def oracleTime (P : Polynomial ℕ) (e d l : ℕ) :=
  let b:=P.eval (askBudget l)
  b+2^(e*d^3)*b^e+2*(b+1)
theorem thresholdSolver :
    ∃ (S : TM) (P : Polynomial ℕ) (e : ℕ),∀ (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) (v : W),
      v.length=rounds (original I r u).length → ∃ out : W,
      OutputsWithin S (frame (original I r u) v) out (oracleTime P e I.d (original I r u).length) ∧
      Witness (system I r u (level (original I r u).length (value v))) out :=by
  obtain ⟨prep,P,hp⟩:=PackingCompiled.realizeFrame preQuery field preR preBound
  obtain ⟨ip,e,hi⟩:=PackingRowIP.solver
  obtain ⟨S,run⟩:=BinaryTM2.compose_outputs_within prep ip
  refine ⟨S,P,e,?_⟩;intro I r u v hv
  let x:=original I r u
  let m:=system I r u (level x.length (value v))
  let B:=askBudget x.length
  have db : I.d ≤ x.length :=(initialFacts I r u).1
  have start:=hp x v B (by rw [PackingResidueBits.frameSize,exactField,hv];change 2*x.length+1+rounds x.length+I.d ≤ 3*x.length+rounds x.length+1;omega)
  rw [exactRequest] at start
  obtain ⟨w,hw,ok⟩:=hi (n:=I.d) I.d_pos (I.B:ℚ) (by exact_mod_cast I.B_pos) m (bounded I r u _)
  have exec:=run _ _ _ _ _ start.1 hw
  refine ⟨w,PackingRowIP.relax exec ?_,ok⟩
  change P.eval B+2^(e*I.d^3)*(PackingRowIP.problem (I.B:ℚ) m).length^e+2*((PackingRowIP.problem (I.B:ℚ) m).length+1) ≤ 
    P.eval B+2^(e*I.d^3)*(P.eval B)^e+2*(P.eval B+1)
  have cap : (PackingRowIP.problem (I.B:ℚ) m).length ≤ P.eval B :=start.2
  gcongr
def retBound (l : ℕ) :=1+l*(2*l+2)
theorem witnessLength (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ) (t : ℚ) (w : W)
    (hw : Witness (system I r u t) w) : w.length ≤ retBound (original I r u).length :=by
  obtain ⟨d,B,_⟩:=initialFacts I r u
  rcases hw with ⟨z,rfl,mem⟩|⟨rfl,_⟩
  · have base:=bounded I r u t _ mem
    have len : (encodeIntVec z).length=∑ i,(ExponomialAssortment.FPTAS.encodeInt (z i)).length :=by simp [encodeIntVec,List.sum_ofFn,Function.comp_def]
    have elem (i : Fin I.d) : (ExponomialAssortment.FPTAS.encodeInt (z i)).length ≤ 2*(original I r u).length+2 :=by
      have val :=base i
      change |(z i:ℝ)| ≤ (I.B:ℝ) at val
      have abs : (z i).natAbs ≤ I.B :=by exact_mod_cast (show ((z i).natAbs:ℝ) ≤ (I.B:ℝ) by simpa using val)
      have s:=Nat.size_le_size abs
      simp only [ExponomialAssortment.FPTAS.encodeInt,List.length_cons,PackingPolarBits.natSize];omega
    have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>elem i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at sum
    rw [List.length_cons,len];unfold retBound
    have h:=Nat.mul_le_mul_right (2*(original I r u).length+2) d;omega
  · simp [retBound]
theorem sameWord (v w : W) (n : v.length=w.length) (h : value v=value w) : v=w :=by
  induction v generalizing w with
  | nil=>simpa using n.symm
  | cons b v ih=>
    cases w with
    | nil=>simp at n
    | cons a w=>
      have l : v.length=w.length :=by simpa using n
      cases b <;> cases a <;> simp only [value,Bool.toNat_false,Bool.toNat_true] at h <;>
        first | omega | exact congrArg (List.cons _) (ih _ l (by omega))
open scoped Classical in
theorem tagged {n : ℕ} (R : List (Row n)) (w : W) (hw : Witness R w) :
    w.headD false=decide (∃ z : Fin n→ℤ,zCast z∈region R) :=by
  classical
  rcases hw with ⟨z,rfl,h⟩|⟨rfl,h⟩
  · simp [show ∃z : Fin n→ℤ,zCast z∈region R from ⟨z,h⟩]
  · simp [show ¬∃z : Fin n→ℤ,zCast z∈region R by simpa using h]

end PackingKnapsack
end
end

section
open OAI.ThreeMachine.StackCompiler
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open HMBinPacking PackingPolarBits PackingInstanceTape
noncomputable section
namespace PackingKnapsack
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
local notation "W" => List Bool

open PackingRowIP
open OAI.ExactQuantumFactoring.BitStackProgram
def startTape (x : W) :=un (rounds x.length)++x
def startTapeP : Fast startTape :=((PackingInstanceTape.listP.thenP roundsP).thenP unaryP).join idP
def finalTime (P F G : Polynomial ℕ) (e h d l : ℕ) :=
  let T:=oracleTime P e d l
  let Z:=retBound l
  let R:=rounds l
  F.eval l+(l+R+T+Z+2)^h+2*(F.eval l+1)+G.eval Z+2*(Z+1)
theorem optimized :
    ∃ (M : TM) (P F G : Polynomial ℕ) (e h : ℕ),
    ∀ (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ),PackingResidueBranch.letter I r ≤ I.B →
    ∃ z,OutputsWithin M (original I r u) (encodeNatVec z) (finalTime P F G e h I.d (original I r u).length) ∧ criter I r u z :=by
  classical
  obtain ⟨S,P,e,hS⟩:=thresholdSolver
  obtain ⟨V,h,hV⟩:=PackingThreshold.machine S
  obtain ⟨U,F,hU⟩:=literal startTape startTapeP
  obtain ⟨E,G,hE⟩:=literal finish finishP
  obtain ⟨N,hN⟩:=BinaryTM2.compose_outputs_within U V
  obtain ⟨M,hM⟩:=BinaryTM2.compose_outputs_within N E
  refine ⟨M,P,F,G,e,h,?_⟩;intro I r u hr
  let x:=original I r u
  let R:=rounds x.length
  let T:=oracleTime P e I.d x.length
  let Z:=retBound x.length
  obtain ⟨best,hbest,criterion,maximal⟩:=thresholdChoice I r u hr
  let pad:=fun t=>PackingThreshold.history R t R
  have len (t : ℕ) : (pad t).length=R :=PackingThreshold.histLength _ _ _
  have val (t : ℕ) (hb : t<2^R) : value (pad t)=t :=PackingThreshold.recovered hb
  choose A runs ok using (fun t=>hS I r u (pad t) (len t))
  have spec (t : ℕ) (ht : t<2^R) : Witness (system I r u (level x.length t)) (A t) :=by
    have a:=ok t;rw [val t ht] at a;exact a
  have eval (v : W) (hv : v.length=R) : OutputsWithin S (frame x v) (A (value v)) T ∧ (A (value v)).length ≤ Z :=by
    have lt : value v<2^R :=by simpa [hv] using value_lt v
    have eq : pad (value v)=v :=sameWord _ _ ((len _).trans hv.symm) (val _ lt)
    have seen:=runs (value v);rw [eq] at seen
    exact ⟨seen,witnessLength I r u _ _ (spec _ lt)⟩
  have flag (t : ℕ) (ht : t<2^R) : (A t).headD false=decide (t ≤ best) :=by
    have a:=tagged _ _ (spec t ht);rw [criterion t] at a;by_cases yes : t ≤ best <;> simpa [yes] using a
  have search:=hV x R best T Z A hbest eval flag
  have sol:=spec best hbest
  obtain ⟨intz,reply,member⟩ : ∃ z : Fin I.d→ℤ,A best=true::encodeIntVec z ∧ zCast z∈region (system I r u (level x.length best)) :=by
    rcases sol with h|⟨_,hn⟩
    · exact h
    · obtain ⟨z,hz⟩:=(criterion best).2 le_rfl
      exact False.elim (hn z hz)
  obtain ⟨pos,feasible,gain⟩:=integerMember I r u _ intz member
  let z:=fun i=>(intz i).toNat
  have out:=hE (A best)
  have eo : finish (A best)=encodeNatVec z :=by rw [reply,finalEncoding _ pos]
  have finalLen : (A best).length ≤ Z :=witnessLength I r u _ _ (spec best hbest)
  have pre:=hU x
  have chain:=hN _ _ _ _ _ pre.1 search
  have run:=hM _ _ _ _ _ chain out.1
  rw [eo] at run
  refine ⟨z,PackingRowIP.relax run ?_,maximal z feasible gain⟩
  have gg : G.eval (A best).length ≤ G.eval Z :=Procedure.eval_nat_mono G finalLen
  change F.eval x.length+(x.length+R+T+Z+2)^h+2*((startTape x).length+1)+G.eval (A best).length+2*((A best).length+1) ≤ 
    F.eval x.length+(x.length+R+T+Z+2)^h+2*(F.eval x.length+1)+G.eval Z+2*(Z+1)
  have a:=pre.2;omega
theorem exponentBound (P F G : Polynomial ℕ) (e h : ℕ) : ∃ c : ℕ,2 ≤ c ∧ ∀ (I : Instance) (r : Fin I.d→Fin I.d) (u : Fin I.d→ℚ),
    finalTime P F G e h I.d (original I r u).length ≤ 2^(c*I.d^3)*(inputLength I+(encVec u).length)^c :=by
  let X:=Polynomial.X (R:=ℕ)
  let raw:=X+X*(2*X+1)
  let R:=2*(4*(raw+1)^2)+1
  let Z:=1+raw*(2*raw+2)
  let B:=P.comp (3*raw+R+1)
  let A:=B+(X*B)^e+2*(B+1)
  let Cl:=F.comp raw+(raw+R+A+Z+2)^h+2*(F.comp raw+1)+G.comp Z+2*(Z+1)
  obtain ⟨v,hv⟩:=polyPower Cl
  let c:=max 2 v
  refine ⟨c,le_max_left _ _,?_⟩;intro I r u
  let l:=(original I r u).length
  let x:=inputLength I+(encVec u).length
  let z:=2^(I.d^3)*x
  have hf:=PackingResidueBits.facts I
  have xx : 2 ≤ x :=by dsimp [x];omega
  have xz : x ≤ z :=Nat.le_mul_of_pos_left _ (by positivity)
  have dz : I.d ≤ z :=by dsimp [x] at xz;omega
  have big : 2^(I.d^3) ≤ z :=Nat.le_mul_of_pos_right _ (by omega)
  have rl : (encodeResidue r).length ≤ z*(2*z+1) :=(PackingResidueBits.residueLength I r).trans (by gcongr)
  have ll : l ≤ raw.eval z :=by
    simp only [raw,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat]
    dsimp only [l,original];simp only [List.length_append];change inputLength I+_+_ ≤ _;dsimp [x] at xz;omega
  have rr : rounds l ≤ R.eval z :=by simp only [rounds,K,R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_one,Polynomial.eval_ofNat];gcongr
  have zz : retBound l ≤ Z.eval z :=by simp only [retBound,Z,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_ofNat];gcongr
  have bb : P.eval (askBudget l) ≤ B.eval z :=by
    dsimp only [B];rw [Polynomial.eval_comp];apply Procedure.eval_nat_mono
    simp only [askBudget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one];gcongr
  have aa : oracleTime P e I.d l ≤ A.eval z :=by
    simp only [oracleTime,A,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_pow,mul_pow]
    rw [Nat.mul_comm e,pow_mul];gcongr
  have ff:=Procedure.eval_nat_mono F ll
  have gg:=Procedure.eval_nat_mono G zz
  have t : finalTime P F G e h I.d l ≤ Cl.eval z :=by
    simp only [finalTime,Cl,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_comp];gcongr
  have b:=hv z (xx.trans xz)
  have eq : z^c=2^(c*I.d^3)*x^c :=by dsimp [z];rw [mul_pow,←pow_mul,Nat.mul_comm (I.d^3)]
  change _ ≤ 2^(c*I.d^3)*x^c;rw [←eq];exact (t.trans b).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

end PackingKnapsack
end
end

section
open HMBinPacking
open ExponomialAssortment.FPTAS (encodeNat)
namespace PackingKnapsack
theorem optimizationStep :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (c : ℕ),
      ∀ (I : Instance) (r : Fin I.d → Fin I.d), ∑ i, I.s i * (r i : ℕ) ≤ I.B →
      (fun i => ((r i : ℕ) : ℤ)) ∈ Sr I r ∧
      {y' : Fin I.d → ℕ | ∑ i, I.s i * ((r i : ℕ) + I.d * y' i) ≤ I.B}.Finite ∧
      ∀ u : Fin I.d → ℚ,
      (∃ (q : ℕ) (w : Fin I.d → ℤ), 0 < q ∧ (∀ i, (q : ℚ) * u i = (w i : ℚ)) ∧
        (encodeNat I.d ++ encodeNatVec I.s ++ encodeNat I.B ++ encodeResidue r ++
          encodeIntVec w).length ≤ (I.d + inputLength I + (encVec u).length) ^ c) ∧
      ∃ y : Fin I.d → ℕ,
        OutputsWithin M (encodeInstance I ++ encodeResidue r ++ encVec u) (encodeNatVec y)
          (2 ^ (c * I.d ^ 3) * (inputLength I + (encVec u).length) ^ c) ∧
        ∑ i, I.s i * ((r i : ℕ) + I.d * y i) ≤ I.B ∧
        (fun i => (((r i : ℕ) + I.d * y i : ℕ) : ℝ)) ∈ Pr I r ∧
        IsGreatest ((fun x : Fin I.d → ℝ => ∑ i, (u i : ℝ) * x i) '' Pr I r)
          (∑ i, (u i : ℝ) * (((r i : ℕ) + I.d * y i : ℕ) : ℝ)) ∧
        IsGreatest ((fun y' : Fin I.d → ℕ => ∑ i, (u i : ℝ) * (((r i : ℕ) + I.d * y' i : ℕ) : ℝ)) ''
            {y' | ∑ i, I.s i * ((r i : ℕ) + I.d * y' i) ≤ I.B})
          (∑ i, (u i : ℝ) * (((r i : ℕ) + I.d * y i : ℕ) : ℝ)) :=by

  obtain ⟨M,P,F,G,e,h,hm⟩:=PackingKnapsack.optimized
  obtain ⟨c,two,hc⟩:=PackingKnapsack.exponentBound P F G e h
  refine ⟨M,c,?_⟩;intro I r hr
  have ge:=HMBinPacking.lenstra_residue_optimization I r hr
  refine ⟨ge.1,ge.2.1,?_⟩;intro u
  obtain ⟨q,w,hq,hu,len⟩:=HMBinPacking.lenstra_clear_denominators I r u
  refine ⟨⟨q,w,hq,hu,len.trans (Nat.pow_le_pow_right (by have z:=I.d_pos;omega) two)⟩,?_⟩
  obtain ⟨z,run,valid⟩:=hm I r u hr
  exact ⟨z,PackingRowIP.relax run (hc I r u),valid⟩
end PackingKnapsack
end

open HMBinPacking
open ExponomialAssortment.FPTAS (encodeNat)
theorem solution :
    ∃ (M : Turing.TM2ComputableAux Bool Bool) (c : ℕ),
      ∀ (I : Instance) (r : Fin I.d → Fin I.d), ∑ i, I.s i * (r i : ℕ) ≤ I.B →
      (fun i => ((r i : ℕ) : ℤ)) ∈ Sr I r ∧
      {y' : Fin I.d → ℕ | ∑ i, I.s i * ((r i : ℕ) + I.d * y' i) ≤ I.B}.Finite ∧
      ∀ u : Fin I.d → ℚ,
      (∃ (q : ℕ) (w : Fin I.d → ℤ), 0 < q ∧ (∀ i, (q : ℚ) * u i = (w i : ℚ)) ∧
        (encodeNat I.d ++ encodeNatVec I.s ++ encodeNat I.B ++ encodeResidue r ++
          encodeIntVec w).length ≤ (I.d + inputLength I + (encVec u).length) ^ c) ∧
      ∃ y : Fin I.d → ℕ,
        OutputsWithin M (encodeInstance I ++ encodeResidue r ++ encVec u) (encodeNatVec y)
          (2 ^ (c * I.d ^ 3) * (inputLength I + (encVec u).length) ^ c) ∧
        ∑ i, I.s i * ((r i : ℕ) + I.d * y i) ≤ I.B ∧
        (fun i => (((r i : ℕ) + I.d * y i : ℕ) : ℝ)) ∈ Pr I r ∧
        IsGreatest ((fun x : Fin I.d → ℝ => ∑ i, (u i : ℝ) * x i) '' Pr I r)
          (∑ i, (u i : ℝ) * (((r i : ℕ) + I.d * y i : ℕ) : ℝ)) ∧
        IsGreatest ((fun y' : Fin I.d → ℕ => ∑ i, (u i : ℝ) * (((r i : ℕ) + I.d * y' i : ℕ) : ℝ)) ''
            {y' | ∑ i, I.s i * ((r i : ℕ) + I.d * y' i) ≤ I.B})
          (∑ i, (u i : ℝ) * (((r i : ℕ) + I.d * y i : ℕ) : ℝ)) := PackingKnapsack.optimizationStep
