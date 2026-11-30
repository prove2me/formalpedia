-- Prove2me | solution 1 for IntegerLattice.bounded_search_section_invariants
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T21:06:02.250948+00:00
-- url     : https://prove2.me/submissions/dc5dd705-1458-47de-9020-bd5c9237eb4a

import Definitions.hex_20.hex_b9.Def_IntegerLattice_BoundedSearchSections
import Theorems.hex_75.hex_38.Thm_RationalEllipsoid_rounded_cut_at_nearby_point
import Theorems.hex_a9.hex_2b.Thm_RationalEllipsoid_canonical_update_realizer

/-! Correctness, completeness, and strict decrease for a bounded integer section. Arithmetic compatibility uses the Apache-2.0 bit realizers from the public EdgeSublinearMWIS development. -/

section
/-! Parsing and exact rational serialization use the checked raw-stack lemmas in
the public proof of EdgeSublinearMWIS.Main.exact_binary_oracle_feasibility
(Prove2Me, Apache-2.0). Natural and rational field compatibility, framing the
matrix update, and the end-to-end Boolean tape bound are proved here. -/

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open RawStack

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack

 theorem value_lt (L : List Bool) : value L<2^L.length := by
   induction L with
   | nil => simp [value]
   | cons b L ih => cases b <;> simp [value,pow_succ] <;> omega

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

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.BinaryAdder
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.BinaryAdder
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.BinarySubtract
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.BinarySubtract
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.BinarySubtract
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.BinarySubtract
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {β : Type} [Coding β]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack.BinaryGcd
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack.BinaryGcd
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators
open EdgeSublinearMWIS.Main
set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.EncodingBounds

end EdgeSublinearMWIS.Main.EncodingBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack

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

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack

end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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

 theorem canonicalAdd_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (canonicalAdd (a,b)).2.2 := signedReduced_denpos _ (signedFractionAdd_denpos a b ha hb)
 theorem canonicalAdd_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     signedFractionValue (canonicalAdd (a,b))=signedFractionValue a+signedFractionValue b := by
   rw [canonicalAdd,signedReduced_value _ (signedFractionAdd_denpos a b ha hb),signedFractionAdd_value a b ha hb]

 theorem canonicalMul_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (canonicalMul (a,b)).2.2 := signedReduced_denpos _ (signedFractionMul_denpos a b ha hb)
 theorem canonicalMul_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     signedFractionValue (canonicalMul (a,b))=signedFractionValue a*signedFractionValue b := by
   rw [canonicalMul,signedReduced_value _ (signedFractionMul_denpos a b ha hb),signedFractionMul_value]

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

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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

 theorem canonicalSub_denpos (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     0< value (canonicalSub (a,b)).2.2 := canonicalAdd_denpos a _ ha hb
 theorem canonicalSub_value (a b : SignedWords) (ha : 0< value a.2.2) (hb : 0< value b.2.2) :
     signedFractionValue (canonicalSub (a,b))=signedFractionValue a-signedFractionValue b := by
   change signedFractionValue (canonicalAdd (a,signedFractionNeg b))=_
   rw [canonicalAdd_value a (signedFractionNeg b) ha hb,signedFractionNeg_value,sub_eq_add_neg]

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLFactor.RedBasis

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]
end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds LLLBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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
end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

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

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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

end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]
end EdgeSublinearMWIS.Main.RealizerBounds

namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]
end EdgeSublinearMWIS.Main.RealizerBounds
end

noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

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

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical BigOperators
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack

end EdgeSublinearMWIS.Main.RawStack
end

noncomputable section

open scoped Classical BigOperators
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack

 theorem rationalVectorCode_bits {n : ℕ} (a : Fin n → ℚ) :
     (List.ofFn (fun i => rationalCode (a i))).flatMap RationalCode.bits=vectorBits a := by
   simp only [List.flatMap_def,List.map_ofFn,Function.comp_def,rationalCode_bits,vectorBits]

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
abbrev Rep {n : ℕ} (a : SignedVector) (q : Fin n→ℚ) := RepresentsVector a (rationalVector q)

theorem dotRep {n : ℕ} {C P : SignedVector} {c p : Fin n→ℚ} (hc : Rep C c) (hp : Rep P p) :
    0 < value (signedDot (C,P)).2.2 ∧ signedFractionValue (signedDot (C,P)) = c ⬝ᵥ p := by
  obtain ⟨a,rfl,ha,va⟩:=hc
  obtain ⟨b,rfl,hb,vb⟩:=hp
  have hh:=signedDot_ofFn a b ha hb
  refine ⟨hh.1,hh.2.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg₂ (· * ·) (Rat.cast_injective (α:=ℝ) (va i)) (Rat.cast_injective (α:=ℝ) (vb i))

theorem signOK (a : SignedWords) (h : 0<value a.2.2) :
    rationalSign a=decide (signedFractionValue a<0) := by
  obtain ⟨b,N,D⟩:=a
  apply Bool.eq_iff_iff.mpr
  rw [rational_sign b N D h]
  simp [signedFractionValue,Rat.num_neg] <;> constructor
  · intro hneg; exact decide_eq_true hneg
  · intro hneg; exact of_decide_eq_true hneg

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
lemma bitsEq (n : ℕ) : natBits n = n.bits := by
  have h : (fun b : Bool => (cond b (1:ℕ) 0 == 1)) = id := by funext b; cases b <;> rfl
  simp [natBits,Nat.digits_two_eq_bits,List.map_map,Function.comp_def,h]
lemma ratEq (x : ℚ) : EdgeSublinearMWIS.Main.encodeRat x = ExponomialAssortment.FPTAS.encodeRat x := by
  simp [EdgeSublinearMWIS.Main.encodeRat,EdgeSublinearMWIS.Main.encodeInt,EdgeSublinearMWIS.Main.encodeNat,
    ExponomialAssortment.FPTAS.encodeRat,ExponomialAssortment.FPTAS.encodeInt,ExponomialAssortment.FPTAS.encodeNat,bitsEq]
lemma vecEq {n : ℕ} (z : Fin n→ℚ) : vectorBits z = HMBinPacking.encVec z := by
  simp [vectorBits,HMBinPacking.encVec,ratEq]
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
end PackingPolarBits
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
abbrev er := ExponomialAssortment.FPTAS.encodeRat
end PackingInstanceTape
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

def repr (s : SignedWords) (v : ℚ) : Prop := 0<value s.2.2 ∧ signedFractionValue s=v
theorem reprWord (q : ℚ) : repr (word q) q := by simpa [repr,word,←ratRead] using wordOK q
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

theorem wordOutput {s : SignedWords} {q : ℚ} (h : repr s q) : rationalBits s=er q := by
  rcases s with ⟨f,N,D⟩
  exact ((rationalBits_correct f N D h.1).trans (ratEq _)).trans (congrArg er h.2)
end PackingFlatMachine
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

-- Solutions.GLSRationalRounding
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/RationalRounding.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-!
Computable rational rounding primitives with real error guarantees and grid
encoding bounds. These do not yet supply a RAM implementation.
-/

namespace EdgeSublinearMWIS.Main.GLS.RationalRounding

/- Reducing a grid rational can only reduce its numerator and denominator. -/
theorem grid_num_den_bound (k : ℤ) (D : ℕ) (hD : 0 < D) :
    ((k : ℚ) / D).num.natAbs ≤ k.natAbs ∧ ((k : ℚ) / D).den ≤ D := by
  obtain ⟨c, hnum, hden⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den k
    (d := (D : ℤ)) (by exact_mod_cast ne_of_gt hD)
  have hc : c ≠ 0 := by
    intro h
    rw [h, zero_mul] at hden
    have hDn : (D : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hD
    exact hDn hden
  have hcpos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have hnumAbs : k.natAbs = c.natAbs * ((k : ℚ) / D).num.natAbs := by
    simpa only [Int.natAbs_mul, Int.cast_natCast] using congrArg Int.natAbs hnum
  have hdenAbs : D = c.natAbs * ((k : ℚ) / D).den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.cast_natCast] using
      congrArg Int.natAbs hden
  constructor
  · calc
      _ ≤ c.natAbs * ((k : ℚ) / D).num.natAbs := Nat.le_mul_of_pos_left _ hcpos
      _ = _ := hnumAbs.symm
  · calc
      _ ≤ c.natAbs * ((k : ℚ) / D).den := Nat.le_mul_of_pos_left _ hcpos
      _ = _ := hdenAbs.symm

theorem roundDown_le (q : ℚ) (D : ℕ) (hD : 0 < D) : roundDown q D ≤ q := by
  unfold roundDown
  apply (div_le_iff₀ (by exact_mod_cast hD)).mpr
  exact Int.floor_le _

theorem lt_roundDown_add (q : ℚ) (D : ℕ) (hD : 0 < D) :
    q < roundDown q D + 1 / D := by
  have hp : (0 : ℚ) < D := by exact_mod_cast hD
  unfold roundDown
  rw [← add_div, lt_div_iff₀ hp]
  exact Int.lt_floor_add_one _

/- The grid error is less than one grid spacing, including negative inputs. -/
theorem roundDown_error (q : ℚ) (D : ℕ) (hD : 0 < D) :
    0 ≤ (q : ℝ) - (roundDown q D : ℝ) ∧
      (q : ℝ) - (roundDown q D : ℝ) < 1 / (D : ℝ) := by
  have h₁ : (roundDown q D : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast roundDown_le q D hD
  have h₂ : (q : ℝ) < (roundDown q D : ℝ) + 1 / (D : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (lt_roundDown_add q D hD)
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using h
  constructor <;> linarith

/- Coordinatewise grid rounding has a dimension-controlled squared error. -/
end EdgeSublinearMWIS.Main.GLS.RationalRounding
end

-- Solutions.GLSCast
noncomputable section

namespace EdgeSublinearMWIS.Main.GLS.Cast

end EdgeSublinearMWIS.Main.GLS.Cast
end

-- Solutions.GLSDeterminantBounds
noncomputable section
-- Adapted from EdouardBonnet/lax-109476, commit0a042604c7ae1ef4cd9a4c7d82eb902f313d4864.
-- Apache-2.0; original license retained in external-lp/LICENSE.

open scoped BigOperators Matrix

namespace EdgeSublinearMWIS.Main.GLS.DeterminantBounds

/- Cancellation in an integer quotient never enlarges numerator or denominator. -/
end EdgeSublinearMWIS.Main.GLS.DeterminantBounds
end

-- Solutions.GLSEllipsoidStep
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidStep.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-!
Internal lemmas for the ellipsoid algorithm. These establish the normalized
central-cut matrix update, containment, and determinant shrink factor. They do not yet
establish a rounded rational algorithm or a RAM runtime bound.
-/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidStep

/- The updated ellipsoid contains the cut half of the original unit ball. -/
open Matrix

/- A rank-one contraction of the identity stays positive definite below unit weight. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidStep
end

-- Solutions.GLSEllipsoidRounding
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidRounding.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-!
Internal shape-rounding lemmas. Entrywise rounding needs a diagonal enlargement:
entrywise inequalities alone do not imply containment of ellipsoids.
-/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidRounding

open Matrix

/- Symmetry permits exchanging the arguments of the associated bilinear form. -/
theorem symmetric_form {ι : Type} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (u v : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  have ht : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA).eq
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, dotProduct_comm]

/- Uniform entrywise error controls the error in every quadratic form. -/
theorem quadratic_error_bound {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (hE : ∀ i j, |E i j| ≤ ε) (x : Fin n → ℝ) :
    |x ⬝ᵥ (E *ᵥ x)| ≤ (n : ℝ) * ε * (x ⬝ᵥ x) := by
  have hcs : (∑ i, |x i|) ^ 2 ≤ (n : ℝ) * (x ⬝ᵥ x) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1 : ℝ)) (fun i => |x i|)
    simpa [dotProduct, sq_abs, pow_two] using h
  calc
    _ = |∑ i, ∑ j, x i * E i j * x j| := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i, ∑ j, |x i * E i j * x j| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, ε * |x i| * |x j| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [abs_mul]
      calc
        _ ≤ |x i| * ε * |x j| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hE i j) (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by ring
    _ = ε * (∑ i, |x i|) ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul, pow_two]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ε * ((n : ℝ) * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hcs hε
    _ = _ := by ring

/- Quadratic-form domination preserves positive definiteness. -/
theorem posDef_of_quadratic_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.IsHermitian)
    (hAB : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) : B.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hB
  intro x hx
  have hpos : 0 < x ⬝ᵥ (A *ᵥ x) := by
    simpa using hA.dotProduct_mulVec_pos hx
  simpa using hpos.trans_le (hAB x)

/- Completing the square gives a variational upper bound for the inverse form. -/
theorem inverse_variational_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (x y : ι → ℝ) :
    2 * (x ⬝ᵥ y) - y ⬝ᵥ (A *ᵥ y) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by
  have hcancel : A *ᵥ (A⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A
      ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
  have hnonneg : 0 ≤ (y - A⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ (y - A⁻¹ *ᵥ x)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (y - A⁻¹ *ᵥ x)
  rw [Matrix.mulVec_sub, hcancel, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, symmetric_form hA.1 (A⁻¹ *ᵥ x) y, hcancel,
    dotProduct_comm y x, dotProduct_comm (A⁻¹ *ᵥ x) x] at hnonneg
  linarith

/- Enlarging a positive definite shape decreases its inverse quadratic form. -/
theorem inverse_quadratic_antitone {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : ∀ y, y ⬝ᵥ (A *ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y)) (x : ι → ℝ) :
    x ⬝ᵥ (B⁻¹ *ᵥ x) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by
  have hcancel : B *ᵥ (B⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B
      ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit), Matrix.one_mulVec]
  have hvar := inverse_variational_bound hA x (B⁻¹ *ᵥ x)
  have hle := hAB (B⁻¹ *ᵥ x)
  rw [hcancel, dotProduct_comm (B⁻¹ *ᵥ x) x] at hle
  linarith

/- The diagonal allowance dominates all entrywise rounding errors. -/
theorem enlargement_sandwich {n : ℕ} (A R : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (herr : ∀ i j, |R i j - A i j| ≤ ε)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ ((R + ((n : ℝ) * ε) • 1) *ᵥ x) ∧
      x ⬝ᵥ ((R + ((n : ℝ) * ε) • 1) *ᵥ x) ≤
        x ⬝ᵥ (A *ᵥ x) + 2 * (n : ℝ) * ε * (x ⬝ᵥ x) := by
  have h := quadratic_error_bound (R - A) ε hε herr x
  rw [Matrix.sub_mulVec, dotProduct_sub] at h
  have hh := abs_le.mp h
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor <;> linarith [hh.1, hh.2]

/- Entrywise rational rounding with a diagonal allowance bounds every form. -/
theorem roundedShape_sandwich {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (D : ℕ) (hD : 0 < D) (x : Fin n → ℝ) :
    x ⬝ᵥ (realShape A *ᵥ x) ≤ x ⬝ᵥ (realShape (roundedShape A D) *ᵥ x) ∧
      x ⬝ᵥ (realShape (roundedShape A D) *ᵥ x) ≤
        x ⬝ᵥ (realShape A *ᵥ x) + (2 * (n : ℝ) / D) * (x ⬝ᵥ x) := by
  let R : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => (RationalRounding.roundDown (A i j) D : ℝ)
  have herr : ∀ i j, |R i j - realShape A i j| ≤ 1 / (D : ℝ) := by
    intro i j
    have h := RationalRounding.roundDown_error (A i j) D hD
    dsimp [R, realShape]
    rw [abs_of_nonpos (by linarith [h.1])]
    linarith [h.2]
  have hid : realShape (roundedShape A D) = R + ((n : ℝ) * (1 / D)) • 1 := by
    ext i j
    change ((RationalRounding.roundDown (A i j) D +
      ((n : ℚ) / D) * (if i = j then 1 else 0) : ℚ) : ℝ) =
      (RationalRounding.roundDown (A i j) D : ℝ) +
        ((n : ℝ) * (1 / D)) * (if i = j then 1 else 0)
    split_ifs <;> simp [div_eq_mul_inv]
  rw [hid]
  simpa only [mul_one_div] using
    enlargement_sandwich (realShape A) R (1 / D) (by positivity) herr x

/- Rounding a symmetric rational matrix preserves symmetry. -/
theorem roundedShape_relative_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (D : ℕ) (hD : 0 < D) (lowerBound η : ℝ) (hη : 0 ≤ η)
    (hlower : ∀ x : Fin n → ℝ, lowerBound * (x ⬝ᵥ x) ≤ x ⬝ᵥ (realShape A *ᵥ x))
    (hprecision : 2 * (n : ℝ) / D ≤ η * lowerBound) (x : Fin n → ℝ) :
    x ⬝ᵥ (realShape (roundedShape A D) *ᵥ x) ≤
      (1 + η) * (x ⬝ᵥ (realShape A *ᵥ x)) := by
  have hxx : 0 ≤ x ⬝ᵥ x := by
    simpa using dotProduct_star_self_nonneg x
  have herror := mul_le_mul_of_nonneg_right hprecision hxx
  have hrelative := mul_le_mul_of_nonneg_left (hlower x) hη
  have hround := (roundedShape_sandwich A D hD x).2
  nlinarith only [herror, hrelative, hround]

/- The inverse of a nonzero scalar enlargement is the reciprocal enlargement. -/
theorem inverse_smul {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (k : ℝ) (hk : k ≠ 0) :
    (k • A)⁻¹ = k⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
    inv_mul_cancel₀ hk, one_smul]

/- A lower shape bound supplies an upper bound for its inverse quadratic form. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidRounding
end

-- Solutions.GLSEllipsoidBounds
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidBounds.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! Internal conditioning and precision bounds for general central-cut shapes. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidBounds

open Matrix EllipsoidRounding

/- Cauchy–Schwarz for the bilinear form of a positive definite real matrix. -/
theorem form_cauchy_schwarz {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (a x : ι → ℝ) (ha : a ≠ 0) :
    (x ⬝ᵥ (A *ᵥ a)) ^ 2 ≤ (a ⬝ᵥ (A *ᵥ a)) * (x ⬝ᵥ (A *ᵥ x)) := by
  let q := a ⬝ᵥ (A *ᵥ a)
  let t := x ⬝ᵥ (A *ᵥ a)
  have hq : 0 < q := by simpa [q] using hA.dotProduct_mulVec_pos ha
  have hnonneg : 0 ≤ (q • x - t • a) ⬝ᵥ (A *ᵥ (q • x - t • a)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (q • x - t • a)
  have hid : (q • x - t • a) ⬝ᵥ (A *ᵥ (q • x - t • a)) =
      q * (q * (x ⬝ᵥ (A *ᵥ x)) - t ^ 2) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
      dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      symmetric_form hA.1 a x]
    dsimp [q, t]
    ring
  rw [hid] at hnonneg
  have h := nonneg_of_mul_nonneg_right hnonneg hq
  change t ^ 2 ≤ q * (x ⬝ᵥ (A *ᵥ x))
  linarith

/- Casting commutes with the rational shape update. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidBounds
end

-- Solutions.GLSEllipsoidCenter
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidCenter.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! Computable center updates and their error in the new ellipsoid's metric. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidCenter

open Matrix EllipsoidRounding EllipsoidBounds
open EdgeSublinearMWIS.Main.GLS.Cast

/- The inverse-form length of the direction in which the center is moved. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidCenter
end

-- Solutions.GLSEllipsoidPrecision
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidPrecision.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! A uniform dyadic grid for both parts of the rational center update. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision

open Matrix EllipsoidRounding EllipsoidBounds EllipsoidCenter
open EdgeSublinearMWIS.Main.GLS.Cast

theorem gridDenominator_pos (l s n : ℕ) : 0 < gridDenominator l s n := by
  unfold gridDenominator
  positivity

end EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision
end

-- Solutions.GLSEllipsoidDeterminant
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidDeterminant.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! Determinant bounds from quadratic-form comparison, used for rounded updates. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidDeterminant

open Matrix EllipsoidRounding

/- A uniform form upper bound bounds each eigenvalue, without choosing coordinates. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidDeterminant
end

-- Solutions.GLSEllipsoidIteration
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidIteration.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! Conditioning and determinant shrinkage of the same rational stored update. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidIteration

open Matrix EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidPrecision
open EllipsoidDeterminant EdgeSublinearMWIS.Main.GLS.Cast

theorem stepAccuracy_pos (n : ℕ) : 0 < stepAccuracy n := by
  unfold stepAccuracy
  positivity

/- The chosen accuracy leaves enough determinant contraction for rounding. -/
end EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine
noncomputable section
namespace PackingNativeMetric
set_option maxHeartbeats 800000
theorem normalizeEq {a : SignedWords} {q : ℚ} (h : repr a q) : normalize a=word q :=by
  unfold normalize;rw [wordOutput h];exact ratRead q
theorem mulEq (a b : ℚ) : mulQ (word a,word b)=word (a*b) :=by
  apply normalizeEq
  have ha:=reprWord a;have hb:=reprWord b
  exact ⟨canonicalMul_denpos _ _ ha.1 hb.1,by rw [canonicalMul_value _ _ ha.1 hb.1,ha.2,hb.2]⟩
theorem subEq (a b : ℚ) : subQ (word a,word b)=word (a-b) :=by
  apply normalizeEq
  have ha:=reprWord a;have hb:=reprWord b
  exact ⟨canonicalSub_denpos _ _ ha.1 hb.1,by rw [canonicalSub_value _ _ ha.1 hb.1,ha.2,hb.2]⟩
theorem divEq (a b : ℚ) (h : 0 < b) : divQ (word a,word b)=word (a/b) :=by
  apply normalizeEq
  have ha:=reprWord a;have hb:=reprWord b
  have nz : 0 < value (word b).2.1 :=by
    change 0 < value (natBits b.num.natAbs)
    rw [value_natBits];exact Int.natAbs_pos.mpr (Rat.num_pos.mpr h).ne'
  exact ⟨canonicalDiv_denpos _ _ ha.1 nz,by rw [canonicalDiv_value _ _ ha.1 nz,ha.2,hb.2]⟩

end PackingNativeMetric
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
end PackingFlatMachine
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingRationalMetric
noncomputable section
namespace PackingNativeMetric
set_option maxHeartbeats 700000
attribute [local irreducible] mulQ subQ divQ
theorem fromRange {n : ℕ} {α : Type} (f : ℕ→α) (g : Fin n→α) (h : ∀ i : Fin n,f i=g i) :
    (List.range n).map f=List.ofFn g :=by
  apply List.ext_getElem (by simp);intro i hi hj;simp [h ⟨i,by simpa using hj⟩]
end PackingNativeMetric
end
end

section
-- Solutions.PolynomialFoldPower
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

end EdgeSublinearMWIS.Main.RealizerBounds
end

-- Solutions.BinaryWordProduct
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

theorem wordProduct_value (xs : List (List Bool)) : value (wordProduct xs)=(xs.map value).prod := by
   have h (xs : List (List Bool)) (b : List Bool) :
       value (xs.foldl (fun b a => productWordStep (a,b)) b)=value b*(xs.map value).prod := by
     induction xs generalizing b with
     | nil => simp
     | cons a xs ih =>
       rw [List.foldl_cons,ih]
       simp only [productWordStep,multiply_value,List.map_cons,List.prod_cons]
       ring
   simpa [wordProduct,value] using h xs [true]

end EdgeSublinearMWIS.Main.RawStack
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric
noncomputable section
namespace PackingNativeMatrices
theorem repVec {k : ℕ} (v : Fin k→ℚ) : Rep (vec v) v :=
  ⟨_,rfl,fun i=>(reprWord _).1,fun i=>congrArg (fun r : ℚ => (r : ℝ)) (reprWord (v i)).2⟩
theorem repMatrix {k : ℕ} (A : Matrix (Fin k) (Fin k) ℚ) : RepresentsMatrix (rectangle A) A :=
  ⟨_,rfl,fun i=>repVec (A i)⟩
theorem normVec {n : ℕ} (row : SignedVector) (v : Fin n→ℚ) (rep : Rep row v) : row.map normalize=vec v :=by
  obtain ⟨a,rfl,pos,val'⟩:=rep;rw [List.map_ofFn];congr 1;funext j
  exact normalizeEq ⟨pos j,Rat.cast_injective (α:=ℝ) (val' j)⟩
theorem normMat {n : ℕ} (rows : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ) (rep : RepresentsMatrix rows A) :
    normalized rows=rectangle A :=by
  obtain ⟨r,rfl,h⟩:=rep
  unfold normalized;rw [List.map_ofFn];congr 1;funext j;exact normVec _ _ (h j)
theorem transEq {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) : transpose (k,rectangle A)=rectangle A.transpose :=by
  unfold transpose;apply fromRange;intro j
  simp [column,rectangle,List.headD_eq_head?_getD,List.head?_drop,Function.comp_def,Matrix.transpose_apply]
theorem dotEq {n : ℕ} (a b : Fin n→ℚ) : dot (vec a,vec b)=word (a ⬝ᵥ b) :=normalizeEq (dotRep (repVec a) (repVec b))
theorem mulEq {n k j : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) (B : Matrix (Fin k) (Fin j) ℚ) :
    mul (j,rectangle A,rectangle B)=rectangle (A*B) :=by
  unfold mul;rw [transEq];unfold cross rectangle;rw [List.map_ofFn]
  congr 1;funext i;dsimp only [Function.comp_def];rw [List.map_ofFn]
  congr 1;funext j;exact dotEq _ _
theorem naturalEq (w : List Bool) : naturalWord w=word (value w:ℚ) :=normalizeEq ⟨unsignedInteger_den _,unsignedInteger_value _⟩
theorem scaleEq {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℚ) (v : ℚ) : scale (rectangle A,word v)=rectangle (v • A) :=by
  unfold scale rectangle;rw [List.map_ofFn];congr 1;funext i;dsimp only [Function.comp_def];rw [List.map_ofFn];congr 1;funext j
  change PackingNativeMetric.mulQ (word (A i j),word v)=word (v*(A i j))
  rw [PackingNativeMetric.mulEq];exact congrArg word (mul_comm _ _)
end PackingNativeMatrices
end
end

section
noncomputable section
open EdgeSublinearMWIS.Main.GLS.RationalRounding
namespace PackingRationalMetric
theorem widen {s t : ℕ} {q : ℚ} (h : Fits s q) (st : s ≤ t) : Fits t q :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) st),h.2.trans (Nat.pow_le_pow_right (by decide) st)⟩
theorem quotientFits (s : ℕ) (z : ℤ) (d : ℕ) (hd : 0 < d) (hn : z.natAbs ≤ 2^s) (hb : d ≤ 2^s) :
    Fits s ((z:ℚ)/(d:ℚ)) :=by
  have h:=grid_num_den_bound z d hd
  exact ⟨h.1.trans hn,h.2.trans hb⟩
theorem productFits {s t : ℕ} {q r : ℚ} (hq : Fits s q) (hr : Fits t r) : Fits (s+t) (q*r) :=by
  let D:=q.den*r.den
  have e : (q.num*r.num:ℤ)/((D:ℕ):ℚ)=q*r :=by
    push_cast;dsimp [D];push_cast;rw [←div_mul_div_comm,q.num_div_den,r.num_div_den]
  rw [←e]
  apply quotientFits _ _ _ (Nat.mul_pos q.den_pos r.den_pos)
  · rw [Int.natAbs_mul,pow_add];exact Nat.mul_le_mul hq.1 hr.1
  · rw [pow_add];exact Nat.mul_le_mul hq.2 hr.2
theorem minusFits {s t : ℕ} {q r : ℚ} (hq : Fits s q) (hr : Fits t r) : Fits (s+t+1) (q-r) :=by
  let z:=q.num*(r.den:ℤ)-r.num*(q.den:ℤ)
  let d:=q.den*r.den
  have dQ : 0 < (q.den:ℚ) :=by exact_mod_cast q.den_pos
  have dR : 0 < (r.den:ℚ) :=by exact_mod_cast r.den_pos
  have e : (z:ℚ)/(d:ℚ)=q-r :=by
    calc
      _ = (q.num:ℚ)/q.den-(r.num:ℚ)/r.den :=by dsimp [z,d];push_cast;field_simp
      _ = _ :=by rw [q.num_div_den,r.num_div_den]
  rw [←e]
  apply quotientFits _ _ _ (Nat.mul_pos q.den_pos r.den_pos)
  · have triangle:=Int.natAbs_sub_le (q.num*r.den) (r.num*q.den)
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at triangle
    have u:=Nat.mul_le_mul hq.1 hr.2
    have v:=Nat.mul_le_mul hr.1 hq.2
    change (q.num*(r.den:ℤ)-r.num*(q.den:ℤ)).natAbs ≤ _
    rw [pow_succ,pow_add,Nat.mul_comm (2^t) (2^s)] at *
    omega
  · change q.den*r.den ≤ _;rw [pow_succ,pow_add]
    have b:=Nat.mul_le_mul hq.2 hr.2;omega
end PackingRationalMetric
end
end

section
open Matrix OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices
noncomputable section
namespace PackingBranchTape
set_option maxHeartbeats 700000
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

theorem powerTwoWord_value (k : ℕ) : value (powerTwoWord k)=2^k := by
   induction k with
   | zero => simp [powerTwoWord,value]
   | succ k ih =>
     have he : powerTwoWord (k+1)=false::powerTwoWord k := by simp only [powerTwoWord,List.replicate_succ,List.cons_append]
     rw [he,value,Bool.toNat_false,zero_add,ih,pow_succ]
     omega

theorem dyadicUnitWord_den (p : ℕ) : 0< value (dyadicUnitWord p).2.2 := by change 0< value (powerTwoWord p); rw [powerTwoWord_value]; positivity
 theorem dyadicUnitWord_value (p : ℕ) : signedFractionValue (dyadicUnitWord p)=1/(2:ℚ)^p := by
   simp [dyadicUnitWord,signedFractionValue,signedValue,powerTwoWord_value,value]

theorem floorExact (q : ℚ) : floorCode (word q)=word (⌊q⌋:ℤ) :=by
  apply normalizeEq
  refine ⟨by change 0<value [true];decide,?_⟩
  rw [signedFloorWords_correct _ (reprWord q).1,(reprWord q).2]
theorem addExact (q r : ℚ) : add (word q,word r)=word (q+r) :=by
  apply normalizeEq
  have u:=reprWord q;have v:=reprWord r
  exact ⟨canonicalAdd_denpos _ _ u.1 v.1,by rw [canonicalAdd_value _ _ u.1 v.1,u.2,v.2]⟩
theorem dyadicExact (k : ℕ) : dyadic k=word (1/(2:ℚ)^k) :=normalizeEq ⟨dyadicUnitWord_den _,dyadicUnitWord_value _⟩
theorem naturalExact (k : ℕ) : natural k=word (k:ℚ) :=normalizeEq ⟨unsignedInteger_den _,by rw [naturalSignedWord,Function.comp_apply,unsignedInteger_value,value_natBits]⟩
theorem powerExact (k : ℕ) : power k=word ((2:ℚ)^k) :=by unfold power;rw [naturalEq,powerTwoWord_value];simp
theorem matVecExact {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (v : Fin n→ℚ) : matVec (rectangle A,PackingNativeMatrices.vec v)=PackingNativeMatrices.vec (A *ᵥ v) :=by
  unfold matVec rectangle PackingNativeMatrices.vec;rw [List.map_ofFn];congr 1;funext j;exact dotEq _ _
theorem squareExact (x : ℚ) : square (word x)=word (x^2) :=by unfold square;rw [PackingNativeMetric.mulEq,pow_two]
theorem epsilonExact (n : ℕ) : epsilon n=word (GLS.EllipsoidIteration.stepAccuracy n) :=dyadicExact _
end PackingBranchTape
end
end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingRationalMetric
noncomputable section
namespace PackingNativeInverse
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
theorem negFits {t : ℕ} {r : ℚ} (h : Fits t r) : Fits t (-r) :=by simpa [Fits] using h
theorem plusFits {s t : ℕ} {q r : ℚ} (h : Fits s q) (k : Fits t r) : Fits (s+t+1) (q+r) :=by
  simpa only [sub_neg_eq_add] using minusFits h (negFits k)
theorem sumFits {ι : Type} (S : Finset ι) (f : ι→ℚ) (b : ℕ) (h : ∀ i∈S,Fits b (f i)) :
    Fits (S.card*(b+1)) (∑ i∈S,f i) :=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [Fits]
  | @insert i S hi ih=>
    rw [Finset.card_insert_of_notMem hi,Finset.sum_insert hi]
    have e:=plusFits (h i (Finset.mem_insert_self ..)) (ih (fun j m=>h j (Finset.mem_insert_of_mem m)))
    convert e using 1 <;> ring
theorem dotFits {n s t : ℕ} {a b : Fin n→ℚ} (h : ∀ i,Fits s (a i)) (k : ∀ i,Fits t (b i)) :
    Fits (n*(s+t+1)) (a ⬝ᵥ b) :=by
  simpa only [Finset.card_univ,Fintype.card_fin,dotProduct] using sumFits univ (fun i=>a i*b i) (s+t) (fun i _=>productFits (h i) (k i))
theorem mulHeight {m n k s t : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (B : Matrix (Fin n) (Fin k) ℚ) (a : Height s A) (b : Height t B) :
    Height (n*(s+t+1)) (A*B) :=fun i j=>dotFits (a i) (fun l=>b l j)
attribute [local irreducible] matrixInverseWords matrixInverseWordsRealizer
end PackingNativeInverse
end
end

section
open Finset Matrix HMBinPacking
noncomputable section
namespace PackingAffineSlice
def projected {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℤ) (a : Fin n→ℚ) (j : Fin k) : ℚ :=
  ∑ i,a i*(U i j:ℚ)
def offset {n : ℕ} (v : Fin n→ℤ) (a : Fin n→ℚ) : ℚ := ∑ i,a i*(v i:ℚ)
theorem atRational {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℤ) (v : Fin n→ℤ) (p : Fin k→ℚ) :
    qCast (evaluate U v p)=evaluate U v (qCast p) :=by
  ext i;simp [evaluate,qCast]
theorem atInteger {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℤ) (v : Fin n→ℤ) (p : Fin k→ℤ) :
    zCast (evaluate U v p)=evaluate U v (zCast p) :=by
  ext i;simp [evaluate,zCast]
theorem projectedDot {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℤ) (v : Fin n→ℤ) (a : Fin n→ℚ) (z : Fin k→ℝ) :
    (∑ i,(a i:ℝ)*evaluate U v z i)=(offset v a:ℝ)+∑ j,(projected U a j:ℝ)*z j :=by
  simp only [evaluate,offset,projected,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  congr 1;rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro j _;apply Finset.sum_congr rfl;intro i _;ring
theorem validCut {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℤ) (v : Fin n→ℤ) (Q : Set (Fin n→ℝ)) (p : Fin k→ℚ)
    (a : Fin n→ℚ) (c : ℚ) (valid : ∀ x∈Q,∑ i,(a i:ℝ)*x i ≤ (c:ℝ))
    (sep : (c:ℝ)<∑ i,(a i:ℝ)*((evaluate U v p i:ℚ):ℝ)) :
    (∀ z∈preimage U v Q,∑ j,(projected U a j:ℝ)*z j ≤ ((c-offset v a:ℚ):ℝ)) ∧
      ((c-offset v a:ℚ):ℝ)<∑ j,(projected U a j:ℝ)*(p j:ℝ) :=by
  constructor
  · intro z hz;have h:=valid (evaluate U v z) hz
    rw [projectedDot] at h
    rw [Rat.cast_sub];linarith only [h]
  · have h : (c:ℝ)<∑ i,(a i:ℝ)*qCast (evaluate U v p) i :=sep
    rw [atRational,projectedDot] at h
    rw [Rat.cast_sub];change _<∑ j,(projected U a j:ℝ)*qCast p j
    linarith only [h]

theorem recover {n k : ℕ} (U : Matrix (Fin n) (Fin k) ℤ) (V : Matrix (Fin k) (Fin n) ℤ) (v : Fin n→ℤ) (inv : V*U=1)
    (z : Fin k→ℝ) (j : Fin k) :
    z j=∑ i,(V j i:ℝ)*(evaluate U v z i-(v i:ℝ)) :=by
  have eq : V.map (Int.castRingHom ℝ)*U.map (Int.castRingHom ℝ)=1 :=by
    rw [←Matrix.map_mul];simpa using congrArg (fun M : Matrix (Fin k) (Fin k) ℤ=>M.map (Int.castRingHom ℝ)) inv
  calc
    _ = ((V.map (Int.castRingHom ℝ)*U.map (Int.castRingHom ℝ)) *ᵥ z) j :=by rw [eq,one_mulVec]
    _ = _ :=by rw [←Matrix.mulVec_mulVec];simp [evaluate,Matrix.mulVec,dotProduct]
end PackingAffineSlice
end
end

section
open Matrix Finset
noncomputable section
namespace PackingAffineSlice
def Frame.child {N k : ℕ} (F : Frame N (k+1)) (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (unit : V*U=1) (t : ℤ) : Frame N k :=by
  let M:=F.columns*U
  let L:=V*F.inverseRows
  have eq : L*M=1 :=by dsimp [M,L];rw [←Matrix.mul_assoc,Matrix.mul_assoc V F.inverseRows,F.leftInverse,Matrix.mul_one,unit]
  let C:=M.submatrix id Fin.castSucc
  let J:=L.submatrix Fin.castSucc id
  let o:=F.origin+M *ᵥ Pi.single (Fin.last k) t
  refine ⟨C,J,o,?_,?_⟩
  · ext i j
    change (L*M) i.castSucc j.castSucc=_
    rw [eq];simp [Matrix.one_apply]
  · ext i
    change (L *ᵥ o) i.castSucc=0
    have lo : L *ᵥ F.origin=0 :=by dsimp [L];rw [←Matrix.mulVec_mulVec,F.atOrigin,Matrix.mulVec_zero]
    rw [show o=F.origin+M *ᵥ Pi.single (Fin.last k) t from rfl,Matrix.mulVec_add,lo,Matrix.mulVec_mulVec,eq,Matrix.one_mulVec,zero_add];simp
theorem liftChild {N k : ℕ} (F : Frame N (k+1)) (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (unit : V*U=1) (t : ℤ) (y : Fin k→ℤ) :
    evaluate (F.child U V unit t).columns (F.child U V unit t).origin y =
      evaluate F.columns F.origin (U *ᵥ Fin.snoc y t) :=by
  have represent {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (v : Fin m→ℤ) (z : Fin n→ℤ) :
      evaluate A v z=v+A *ᵥ z :=rfl
  rw [represent,represent,Matrix.mulVec_mulVec]
  ext i
  change (F.origin i+((F.columns*U) *ᵥ Pi.single (Fin.last k) t) i)+
    (((F.columns*U).submatrix id Fin.castSucc) *ᵥ y) i=F.origin i+((F.columns*U) *ᵥ Fin.snoc y t) i
  rw [Matrix.mulVec_single]
  change F.origin i+(F.columns*U) i (Fin.last k)*t+ (∑ j : Fin k,(F.columns*U) i j.castSucc*y j)= F.origin i+ ∑ j,(F.columns*U) i j*(Fin.snoc y t : Fin (k+1)→ℤ) j
  have ex:=Fin.sum_univ_castSucc (fun j : Fin (k+1)=>(F.columns*U) i j*(Fin.snoc y t : Fin (k+1)→ℤ) j)
  simp only [Fin.snoc_last,Fin.snoc_castSucc] at ex
  rw [ex];ring
theorem coordinateBound {N k : ℕ} (F : Frame N k) (Q : Set (Fin N→ℝ)) (T : ℝ) (bound : ∀ x∈Q,∀ i,|x i| ≤ T)
    (y : Fin k→ℝ) (hy : y∈preimage F.columns F.origin Q) (j : Fin k) :
    |y j| ≤ ∑ i, |(F.inverseRows j i:ℝ)| * T :=by
  have drop : ∑ i,(F.inverseRows j i:ℝ)*(F.origin i:ℝ)=0 :=by
    have h:=congrFun F.atOrigin j;change ∑ i,F.inverseRows j i*F.origin i=0 at h;exact_mod_cast h
  have h:=recover F.columns F.inverseRows F.origin F.leftInverse y j
  simp only [mul_sub,Finset.sum_sub_distrib,drop,sub_zero] at h
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>?_);rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bound _ hy i) (abs_nonneg _)
end PackingAffineSlice
end
end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape PackingAffineSlice
noncomputable section
namespace PackingFrameTape
set_option maxHeartbeats 750000
set_option maxRecDepth 6000
attribute [local irreducible] PackingBranchTape.add
theorem addVectorExact {n : ℕ} (x y : Fin n→ℚ) :
    addVector (PackingNativeMatrices.vec x,PackingNativeMatrices.vec y)=PackingNativeMatrices.vec (x+y) :=by
  unfold addVector;simp only [PackingNativeMatrices.vec,List.length_ofFn];apply fromRange
  intro i;simp [List.headD_eq_head?_getD,List.head?_drop,PackingBranchTape.addExact]
theorem scaledExact {n : ℕ} (x : Fin n→ℚ) (a : ℚ) : scaled (PackingNativeMatrices.vec x,word a)=PackingNativeMatrices.vec (a • x) :=by
  unfold scaled PackingNativeMatrices.vec;rw [List.map_ofFn];congr 1;funext j;change mulQ (word (x j),word a)=word (a*x j)
  rw [PackingNativeMetric.mulEq,mul_comm]
theorem omitOfFn {α : Type} {k : ℕ} (a : Fin (k+1)→α) : omitLast (List.ofFn a)=List.ofFn (fun i=>a i.castSucc) :=by
  rw [List.ofFn_succ'];simp [omitLast]
theorem lastCol {m k : ℕ} (A : Matrix (Fin m) (Fin (k+1)) ℚ) :
    column (k,rectangle A)=PackingNativeMatrices.vec (fun i=>A i (Fin.last k)) :=by
  unfold column rectangle PackingNativeMatrices.vec
  rw [List.map_ofFn];congr 1;funext i;dsimp only [Function.comp_def]
  have h : k < (List.ofFn fun j=>word (A i j)).length :=by rw [List.length_ofFn];omega
  rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem h];exact List.getElem_ofFn _
theorem liftProduct {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin n) (Fin k) ℤ) : lift (A*B)=lift A*lift B :=by
  ext i j;simp [lift,Matrix.mul_apply]
theorem childExact {m k : ℕ} (F : Frame m (k+1)) (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (unit : V*U=1) (t : ℤ) :
    child (code F,(rectangle (lift U),rectangle (lift V)),word t)=code (F.child U V unit t) :=by
  let M:=F.columns*U
  let L:=V*F.inverseRows
  have t0 : transport (code F,(rectangle (lift U),rectangle (lift V)),word t)=
      ((rectangle (lift M),rectangle (lift L)),PackingNativeMatrices.vec (liftVec F.origin),word t) :=by
    unfold transport;dsimp only [code];rw [show (rectangle (lift U)).length=k+1 by simp [rectangle],show (rectangle (lift F.columns)).length=m by simp [rectangle]]
    rw [PackingNativeMatrices.mulEq,PackingNativeMatrices.mulEq,←liftProduct,←liftProduct]
  unfold child;rw [t0];unfold finish;dsimp only [Prod.fst,Prod.snd]
  rw [show (rectangle (lift L)).length=k+1 by simp [rectangle],Nat.pred_succ,lastCol,scaledExact,addVectorExact]
  apply Prod.ext
  · change (List.ofFn _).map omitLast=List.ofFn _
    rw [List.map_ofFn];congr 1;funext i;exact omitOfFn _
  · apply Prod.ext
    · exact omitOfFn _
    · change PackingNativeMatrices.vec _=PackingNativeMatrices.vec _
      congr 1;funext i
      change (F.origin i:ℚ)+(t:ℚ)*(M i (Fin.last k):ℚ)= ((F.origin+M *ᵥ Pi.single (Fin.last k) t) i:ℚ)
      rw [Matrix.mulVec_single];change (F.origin i:ℚ)+t*M i (Fin.last k)=((F.origin i+M i (Fin.last k)*t:ℤ):ℚ);push_cast;ring
end PackingFrameTape
end
end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape PackingFrameTape PackingAffineSlice
open HMBinPacking EdgeSublinearMWIS.Main.GLS EllipsoidIteration EllipsoidRounding
noncomputable section
namespace PackingLocalCut
set_option maxHeartbeats 700000
def factor {k : ℕ} (v : Fin k→ℚ) :=∏ i,(v i).den
theorem denExact {k : ℕ} (v : Fin k→ℚ) : value (vectorDen (PackingNativeMatrices.vec v))=factor v :=by
  simp [vectorDen,factor,wordProduct_value,PackingNativeMatrices.vec,word,codeWords,rationalCode,List.prod_ofFn,Function.comp_def,value_natBits]
def integralNormal {k : ℕ} (u : Fin k→ℚ) :=(factor u:ℚ) • u
theorem normalExact {k : ℕ} (u : Fin k→ℚ) : normal (PackingNativeMatrices.vec u)=PackingNativeMatrices.vec (integralNormal u) :=by
  unfold normal;rw [naturalEq,denExact,scaledExact];rfl
theorem positive {k : ℕ} (u : Fin k→ℚ) : 0<factor u :=Finset.prod_pos (fun i _=>(u i).den_pos)
theorem integral {k : ℕ} (u : Fin k→ℚ) (i : Fin k) : ∃ z : ℤ,integralNormal u i=z :=by
  let q:=u i
  have dd : q.den∣factor u :=Finset.dvd_prod_of_mem (fun j=>(u j).den) (Finset.mem_univ i)
  obtain ⟨r,e⟩:=dd
  refine ⟨(r:ℤ)*q.num,?_⟩;change (factor u:ℚ)*q=_
  rw [e];push_cast
  have id : (q.num:ℚ)=q*q.den :=(div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den:ℚ)≠0)).mp q.num_div_den
  rw [id];ring
theorem length_normal {k : ℕ} (u : Fin k→ℚ) (nz : u≠0) :
    1 ≤ Cast.realVector (integralNormal u) ⬝ᵥ Cast.realVector (integralNormal u) :=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp nz
  have q : integralNormal u i≠0 :=mul_ne_zero (by exact_mod_cast (positive u).ne') hi
  obtain ⟨z,e⟩:=integral u i
  have zh : z≠0 :=by intro h;rw [e,h,Int.cast_zero] at q;exact q rfl
  have big : (1:ℤ) ≤ |z| :=abs_pos.mpr zh
  have t : 1 ≤ (z:ℝ)^2 :=by simpa only [one_pow,Int.cast_abs,sq_abs] using (pow_le_pow_left₀ (by norm_num : 0≤(1:ℝ)) (by exact_mod_cast big : (1:ℝ)≤ (|z|:ℤ)) 2)
  have low:=Finset.single_le_sum (f:=fun j=>(integralNormal u j:ℝ)^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  rw [e,Rat.cast_intCast] at low
  simpa only [Cast.realVector,dotProduct,pow_two] using t.trans low
theorem separator {m k : ℕ} (F : Frame m k) (Q : Set (Fin m→ℝ)) (p : Fin k→ℚ)
    (a : Fin m→ℚ) (b : ℚ) (valid : ∀ x∈Q, ∑ i,(a i:ℝ)*x i ≤ (b:ℝ))
    (strict : (b:ℝ)<∑ i,(a i:ℝ)*((PackingAffineSlice.evaluate F.columns F.origin p i:ℚ):ℝ)) :
    ∀ z ∈ preimage F.columns F.origin Q,Cast.realVector (integralNormal (projected F.columns a)) ⬝ᵥ (z-Cast.realVector p)<0 :=by
  have h:=validCut F.columns F.origin Q p a b valid strict
  intro z hz
  let u:=projected F.columns a
  have e : Cast.realVector (integralNormal u)=(factor u:ℝ) • Cast.realVector u :=by ext i;simp [Cast.realVector,integralNormal]
  rw [e,smul_dotProduct,smul_eq_mul,dotProduct_sub]
  exact mul_neg_of_pos_of_neg (by exact_mod_cast positive u) (sub_neg.mpr ((h.1 z hz).trans_lt h.2))
theorem empty_of_zero {m k : ℕ} (F : Frame m k) (Q : Set (Fin m→ℝ)) (p : Fin k→ℚ) (a : Fin m→ℚ)
    (strict : ∀ z ∈ preimage F.columns F.origin Q,Cast.realVector (integralNormal (projected F.columns a)) ⬝ᵥ (z-Cast.realVector p)<0)
    (h : projected F.columns a=0) : ∀ z, z∉preimage F.columns F.origin Q :=by
  intro z hz;have l:=strict z hz;rw [h] at l
  have zero : Cast.realVector (integralNormal (0 : Fin k→ℚ))=0 :=by ext i;simp [Cast.realVector,integralNormal]
  rw [zero,zero_dotProduct] at l;exact (lt_irrefl _ l)
theorem parseExact {m : ℕ} (u : Fin m→ℚ) (rest : Word) :
    parse (m,false::(encVec u++rest))=PackingNativeMatrices.vec u :=by
  have eq :=readMany_codes (List.ofFn fun i=>rationalCode (u i)) rest
  rw [List.length_ofFn,rationalVectorCode_bits,vecEq] at eq
  have out:=congrArg Prod.fst eq
  simpa only [parse,List.tail_cons,List.map_ofFn,Function.comp_def,PackingNativeMatrices.vec,word] using out
theorem rowExact {m k : ℕ} (F : Frame m k) (u : Fin m→ℚ) (rest : Word) :
    rowNormal ((k,rectangle (lift F.columns)),false::(encVec u++rest))=PackingNativeMatrices.vec (integralNormal (projected F.columns u)) :=by
  unfold rowNormal;dsimp only;rw [transEq,show (rectangle (lift F.columns)).length=m by simp [rectangle],parseExact,matVecExact,normalExact]
  congr 2;funext i;change (∑ j,(F.columns j i:ℚ)*u j)=∑ j,u j*(F.columns j i:ℚ);apply Finset.sum_congr rfl;intro j _;ring
theorem nonzeroExact {k : ℕ} (v : Fin k→ℚ) : nonzero (PackingNativeMatrices.vec v)=true ↔ v≠0 :=by
  unfold nonzero;rw [dotEq]
  have eq:=ltOK 0 (v ⬝ᵥ v);rw [ratRead,ratRead] at eq
  change rawLess (codeWords (rationalCode 0),codeWords (rationalCode (v ⬝ᵥ v)))=true ↔ _
  rw [eq];constructor
  · intro h z;have p : 0<v ⬝ᵥ v :=of_decide_eq_true h;rw [z,zero_dotProduct] at p;exact (lt_irrefl _ p)
  · intro h;apply decide_eq_true
    obtain ⟨i,hi⟩:=Function.ne_iff.mp h
    exact (mul_self_pos.mpr hi).trans_le (Finset.single_le_sum (f:=fun j=>v j*v j) (fun j _=>mul_self_nonneg _) (Finset.mem_univ i))
end PackingLocalCut
end
end

section
open Matrix Finset EdgeSublinearMWIS.Main.GLS
open RationalRounding EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidPrecision EllipsoidIteration
open PackingRationalMetric
noncomputable section
namespace PackingStoredShape
theorem numeratorSize (q : ℚ) (a b : ℕ) (hr : |(q:ℝ)| ≤ (2:ℝ)^a) (hd : q.den ≤ 2^b) : Fits (a+b) q :=by
  have val : (q.num:ℝ)=(q:ℝ)*(q.den:ℝ) :=by exact_mod_cast (show (q.num:ℚ)=q*q.den from (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den:ℚ)≠0)).mp q.num_div_den)
  have dAbs : |(q.den:ℝ)|=(q.den:ℝ) :=abs_of_nonneg (Nat.cast_nonneg _)
  have n : ((q.num.natAbs:ℕ):ℝ) ≤ (2:ℝ)^(a+b) :=by
    rw [Nat.cast_natAbs,Int.cast_abs,val,abs_mul,dAbs,pow_add]
    exact mul_le_mul hr (by exact_mod_cast hd) (by positivity) (by positivity)
  exact ⟨by exact_mod_cast n,hd.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
theorem coord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (pos : A.PosDef) (r : ℝ) (hr : 0 < r)
    (upper : ∀ x,x ⬝ᵥ (A *ᵥ x) ≤ r^2*(x ⬝ᵥ x)) (x : Fin n→ℝ) (hx : x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ 1) (i : Fin n) : |x i| ≤ r :=by
  let I : Matrix (Fin n) (Fin n) ℝ :=1
  have ident : I.PosDef :=Matrix.PosDef.one
  have bound:=inverse_quadratic_antitone pos (ident.smul (sq_pos_of_pos hr))
    (fun v=>by simpa [I,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul] using upper v) x
  rw [inverse_smul ident (r^2) (sq_pos_of_pos hr).ne'] at bound
  simp only [I,inv_one,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul] at bound
  have whole : x ⬝ᵥ x ≤ r^2 :=by
    have v:=mul_le_mul_of_nonneg_left (bound.trans hx) (sq_nonneg r)
    simpa [←mul_assoc,(sq_pos_of_pos hr).ne'] using v
  have each : (x i)^2 ≤ x ⬝ᵥ x :=by
    rw [dotProduct];simpa only [sq] using Finset.single_le_sum (f:=fun j=>x j*x j) (fun j _=>mul_self_nonneg (x j)) (mem_univ i)
  exact (sq_le_sq₀ (abs_nonneg _) hr.le).mp (by simpa only [sq_abs] using each.trans whole)
theorem entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (pos : A.PosDef) (R : ℝ) (hr : 0 ≤ R)
    (upper : ∀ x,x ⬝ᵥ (A *ᵥ x) ≤ R*(x ⬝ᵥ x)) (i j : Fin n) : |A i j| ≤ R :=by
  let e : Fin n → Fin n → ℝ :=fun i=>Pi.single i 1
  have diag (j : Fin n) : A j j ≤ R :=by simpa [e,Matrix.mulVec_single,Matrix.col_apply] using upper (e j)
  have non (j : Fin n) : 0 ≤ A j j :=by
    have v:=pos.posSemidef.dotProduct_mulVec_nonneg (e j);simpa [e,Matrix.mulVec_single,Matrix.col_apply] using v
  have en : e j≠0 :=by intro z;have t:=congrFun z j;simp [e] at t
  have c:=form_cauchy_schwarz pos (e j) (e i) en
  have q : (A i j)^2 ≤ A j j*A i i :=by simpa [e,Matrix.mulVec_single,Matrix.col_apply] using c
  exact (sq_le_sq₀ (abs_nonneg _) hr).mp (by rw [sq_abs,pow_two R];exact q.trans (mul_le_mul (diag _) (diag _) (non _) hr))
theorem gridDen {q : ℚ} {D : ℕ} (d : 0 < D) (z : ℤ) (eq : q=(z:ℚ)/D) : q.den ≤ D :=eq ▸ (grid_num_den_bound z D d).2
theorem shapeDen {n : ℕ} (A : Mat n) (a : Fin n→ℚ) (j : ℕ) (i l : Fin n) :
    (roundedStepShape n A a (gridDenominator (2*j+2) (2*n+4) n) (stepAccuracy n) i l).den ≤ 2^(2*j+7*n+17) :=by
  let D:=gridDenominator (2*j+2) (2*n+4) n
  let F:=(2:ℕ)^(2*n+4)
  let v:=((cutShape n A a) i l)
  let z:=(⌊v*D⌋+(if i=l then (n:ℤ) else 0))*((F:ℤ)+1)^2
  have d0 : (D:ℚ)≠0 :=by exact_mod_cast (gridDenominator_pos (2*j+2) (2*n+4) n).ne'
  have f0 : (F:ℚ)≠0 :=by dsimp [F];positivity
  have eq : roundedStepShape n A a D (stepAccuracy n) i l=(z:ℚ)/(D*F^2:ℕ) :=by
    have acc : stepAccuracy n=1/(F:ℚ) :=by simp [F,stepAccuracy]
    simp only [roundedStepShape,roundedShape,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.of_apply,Matrix.one_apply,roundDown,acc,z,Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_mul,Nat.cast_pow]
    dsimp only [v];by_cases h : i=l <;> simp [h] <;> field_simp <;> ring
  have gd:=gridDen (D:=D*F^2) (by dsimp [D,F,gridDenominator];positivity) z eq
  have formula : D*F^2=2^(2*j+7*n+17) :=by dsimp [D,F,gridDenominator];rw [←pow_mul,←pow_add];congr 1;omega
  exact gd.trans_eq formula
theorem centerDen {n : ℕ} (A : Mat n) (a c : Fin n→ℚ) (j : ℕ) (i : Fin n) :
    (roundedCenter n A a c (gridDenominator (2*j+2) (2*n+4) n) i).den ≤ 2^(2*j+3*n+9) :=by
  let D:=gridDenominator (2*j+2) (2*n+4) n
  have s:=gridDen (q:=roundedCenter n A a c D i) (gridDenominator_pos (2*j+2) (2*n+4) n)
    ⌊approximateCenter n A a c D i * D⌋ rfl
  apply s.trans_eq;dsimp [gridDenominator];congr 1;omega
theorem storedNext {n B j : ℕ} (hn : 2≤n) (A : Mat n) (c p a : Fin n→ℚ) (st : Stored B j A c)
    (normal : 1 ≤ Cast.realVector a ⬝ᵥ Cast.realVector a)
    (near : (Cast.realVector c-Cast.realVector p) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (Cast.realVector c-Cast.realVector p)) ≤ (stepAccuracy n:ℝ)^2) :
    let inflated:=((1+stepAccuracy n)^2) • A
    let D:=gridDenominator (2*j+2) (2*n+4) n
    let S:=roundedStepShape n inflated a D (stepAccuracy n)
    let w:=roundedCenter n inflated a p D
    Stored B (j+1) S w ∧
    (∀ x,inside A c x → Cast.realVector a ⬝ᵥ (x-Cast.realVector p) ≤ 0 → inside S w x) ∧
    Real.sqrt (realShape S).det ≤ Real.exp (-1/(8*((n:ℝ)+1)))*Real.sqrt (realShape A).det :=by
  let rb:=radius B j
  let r':=radius B (j+1)
  let R:=realShape A
  let a':=((1+stepAccuracy n)^2) • A
  let D:=gridDenominator (2*j+2) (2*n+4) n
  let S:=roundedStepShape n a' a D (stepAccuracy n)
  let w:=roundedCenter n a' a p D
  obtain ⟨pd,keep,shrink,order⟩:=RationalEllipsoid.rounded_cut_at_nearby_point n hn A st.pd a c p normal (2*j) st.lo near
  refine ⟨?_,keep,shrink⟩
  have rr : r'=4*rb :=by dsimp [r',rb,radius];rw [show B+2*(j+1)=(B+2*j)+2 by omega,pow_add];ring
  have br : 0 < rb :=by dsimp [rb,radius];positivity
  have br' : 0 < r' :=by dsimp [r',radius];positivity
  have upper (x : Fin n→ℝ) : x ⬝ᵥ (realShape S *ᵥ x) ≤ r'^2*(x ⬝ᵥ x) :=by
    have u:=(order x).2.trans (mul_le_mul_of_nonneg_left (st.hi x) (by norm_num));rw [rr];nlinarith only [u]
  have acc : (stepAccuracy n:ℝ)^2 ≤ 1 :=by
    have pos : 0 ≤ (stepAccuracy n:ℝ) :=by exact_mod_cast (stepAccuracy_pos n).le
    have s : (stepAccuracy n:ℝ) ≤ 1 :=by rw [stepAccuracy];push_cast;exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
    simpa using pow_le_pow_left₀ pos s 2
  have old : inside A c (Cast.realVector p) :=by
    change (Cast.realVector p-Cast.realVector c) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (Cast.realVector p-Cast.realVector c)) ≤ 1
    rw [←neg_sub (Cast.realVector c) (Cast.realVector p),Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg];exact near.trans acc
  have nw:=keep (Cast.realVector p) old (by rw [sub_self,dotProduct_zero])
  have csize (i : Fin n) : |(w i:ℝ)| ≤ centerLimit B (j+1) :=by
    have h0:=coord R st.pd rb br st.hi (Cast.realVector p-Cast.realVector c) old i
    have h1:=coord (realShape S) pd r' br' upper (Cast.realVector p-Cast.realVector w) nw i
    change |(p i:ℝ)-(c i:ℝ)| ≤ rb at h0
    change |(p i:ℝ)-(w i:ℝ)| ≤ r' at h1
    have sum:=abs_add_le ((w i:ℝ)-(p i:ℝ)) (((p i:ℝ)-(c i:ℝ))+(c i:ℝ))
    have sum2:=abs_add_le ((p i:ℝ)-(c i:ℝ)) (c i:ℝ)
    rw [abs_sub_comm] at h1
    have mag : |(w i:ℝ)| ≤ r'+rb+centerLimit B j :=by
      simp only [sub_add_cancel] at sum2 sum
      linarith only [sum2,sum,h1,h0,st.center i]
    have modest : rb ≤ centerLimit B j :=by dsimp [rb,radius,centerLimit];apply pow_le_pow_right₀ (by norm_num);omega
    have inc : centerLimit B (j+1)=16*centerLimit B j :=by dsimp [centerLimit];rw [show B+4*(j+1)+1=(B+4*j+1)+4 by omega,pow_add];ring
    rw [inc];rw [rr] at mag;nlinarith only [modest,mag,br]
  refine ⟨pd,?_,upper,csize,?_,?_⟩
  · intro x
    have h:=(mul_le_mul_of_nonneg_left (st.lo x) (by norm_num : (0:ℝ) ≤ 1/4)).trans (order x).1
    calc
      _ = (1/4:ℝ)*(((2:ℝ)^(2*j))⁻¹*(x ⬝ᵥ x)) :=by rw [show 2*(j+1)=2*j+2 by omega,pow_add,_root_.mul_inv_rev];ring
      _ ≤ _ :=h
  · intro i l
    have e:=entry _ pd _ (sq_nonneg r') upper i l
    change |(S i l:ℝ)| ≤ r'^2 at e
    have h : |(S i l:ℝ)| ≤ (2:ℝ)^(2*(B+2*(j+1))) :=by simpa only [r',radius,←pow_mul,Nat.mul_comm] using e
    exact widen (numeratorSize _ _ _ h (shapeDen a' a j i l)) (by unfold height;omega)
  · intro i
    exact widen (numeratorSize _ _ _ (csize i) (centerDen a' a p j i)) (by unfold height;omega)
end PackingStoredShape
end
end

section
open Matrix Finset OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape
open EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidPrecision EllipsoidIteration
noncomputable section
namespace PackingNodeUpdate
set_option maxHeartbeats 650000
theorem factorExact (n : ℕ) : factor n=word ((1+stepAccuracy n)^2) :=by unfold factor;rw [epsilonExact,addExact,squareExact]
theorem exactUpdate {n : ℕ} (hn : 2≤n) (j : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (a p : Fin n→ℚ)
    (pd : (realShape A).PosDef) (nz : a≠0) :
    let M:=((1+stepAccuracy n)^2) • A
    let D:=gridDenominator (2*j+2) (2*n+4) n
    update ((n,j),(rectangle A,(PackingNativeMatrices.vec a,PackingNativeMatrices.vec p)))=
      (rectangle (roundedStepShape n M a D (stepAccuracy n)),PackingNativeMatrices.vec (roundedCenter n M a p D)) :=by
  let M:=((1+stepAccuracy n)^2) • A
  let D:=gridDenominator (2*j+2) (2*n+4) n
  have pos : (realShape M).PosDef :=by
    have eq : realShape M=((1+(stepAccuracy n:ℝ))^2) • realShape A :=by ext i j;simp [M,realShape,Matrix.smul_apply,smul_eq_mul]
    rw [eq];apply pd.smul;have ep : 0<(stepAccuracy n:ℝ) :=by exact_mod_cast stepAccuracy_pos n
    positivity
  have v : Cast.realVector a≠0 :=by intro z;apply nz;funext i;have t:=congrFun z i;change (a i:ℝ)=0 at t;exact_mod_cast t
  have hv:=pos.dotProduct_mulVec_pos v
  have t : 0<a ⬝ᵥ (M *ᵥ a) :=by
    change 0 < star (Cast.realVector a) ⬝ᵥ (realShape M *ᵥ Cast.realVector a) at hv
    simp only [star_trivial] at hv
    have eq : ((a ⬝ᵥ (M *ᵥ a):ℚ):ℝ)=Cast.realVector a ⬝ᵥ (realShape M *ᵥ Cast.realVector a) :=by simp [dotProduct,Matrix.mulVec,realShape,Cast.realVector]
    have hR : (0:ℝ)<((a ⬝ᵥ (M *ᵥ a):ℚ):ℝ) :=by rw [eq];exact hv
    exact_mod_cast hR
  have data:=RationalEllipsoid.canonical_update_realizer.2 hn j (rectangle M) M (repMatrix M) (PackingNativeMatrices.vec a) (PackingNativeMatrices.vec p) a p (repVec a) (repVec p) t
  have prepared : prepare ((n,j),(rectangle A,(PackingNativeMatrices.vec a,PackingNativeMatrices.vec p)))=((n,j),(rectangle M,(PackingNativeMatrices.vec a,PackingNativeMatrices.vec p))) :=by
    unfold prepare;dsimp only;rw [factorExact,scaleEq]
  unfold update;rw [prepared]
  exact Prod.ext (normMat _ _ data.1) (normVec _ _ data.2.1)
theorem zeroExact (n : ℕ) : zeroVector n=PackingNativeMatrices.vec (0 : Fin n→ℚ) :=by simp [zeroVector,PackingNativeMatrices.vec,List.ofFn_const,wzero,word]
theorem diagonalExact (n : ℕ) (q : ℚ) : diagonal (n,word q)=rectangle (q • (1 : Matrix (Fin n) (Fin n) ℚ)) :=by
  unfold diagonal;apply fromRange;intro i;apply fromRange;intro j
  change (if i.val=j.val then word q else wzero)=word (q*((1 : Matrix (Fin n) (Fin n) ℚ) i j))
  by_cases h : i=j
  · subst j;simp
  · have d : i.val≠j.val :=fun e=>h (Fin.ext e)
    simp [h,d,Matrix.one_apply,wzero,word]
theorem ballExact (n B : ℕ) : rootShape (n,B)=rectangle (ball n B) :=by unfold rootShape;rw [powerExact,diagonalExact];rfl
end PackingNodeUpdate
end
end

section
open Finset Matrix OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingBranchTape PackingNativeMatrices
noncomputable section
namespace PackingLine
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
def mid (lo hi : ℤ) :=(lo+hi)/2
def interval (lo hi : ℤ) :=Finset.Icc lo hi
theorem midExact (lo hi : ℤ) : midpoint (word lo,word hi)=word (mid lo hi:ℚ) :=by
  unfold midpoint;rw [addExact,divEq _ _ (by norm_num),floorExact]
  congr 1;rw [←Int.cast_add];exact_mod_cast (Rat.floor_intCast_div_natCast (lo+hi) 2)
theorem pointExact (lo hi : ℤ) : yesPoint (word lo,word hi)=PackingNativeMatrices.vec (fun _ : Fin 1=>(mid lo hi:ℚ)) :=by simp [yesPoint,midExact,PackingNativeMatrices.vec]
theorem closedExact (lo hi : ℤ) : closed (word lo,word hi)=true ↔ hi<lo :=by
  rw [closed,reprLT (reprWord _) (reprWord _)]
  constructor
  · intro h;exact_mod_cast (of_decide_eq_true h : (hi:ℚ)<lo)
  · intro h;apply decide_eq_true;exact_mod_cast h
attribute [local irreducible] PackingBranchTape.add subQ

theorem splitExact (lo hi : ℤ) (small : Bool) : split (small,word lo,word hi)=
    if small then (word lo,word ((mid lo hi-1:ℤ):ℚ)) else (word ((mid lo hi+1:ℤ):ℚ),word hi) :=by
  cases small <;> simp [split,midExact,addExact,subEq]
theorem ends (lo hi : ℤ) (h : lo≤hi) : lo≤ mid lo hi ∧ mid lo hi≤hi :=by unfold mid;omega
theorem half (lo hi : ℤ) (h : lo≤hi) :
    count lo (mid lo hi-1) ≤ count lo hi/2 ∧ count (mid lo hi+1) hi ≤ count lo hi/2 :=by unfold count mid;omega
theorem fuel {lo hi : ℤ} {j : ℕ} (h : lo≤hi) (b : count lo hi<2^j) :
    0<j ∧ count lo (mid lo hi-1)<2^(j-1) ∧ count (mid lo hi+1) hi<2^(j-1) :=by
  have a:=half lo hi h
  cases j with
  | zero=>simp [count] at b;omega
  | succ j=>rw [pow_succ] at b;simp only [Nat.succ_sub_one];omega
theorem start (B : ℕ) : count (-(2:ℤ)^B) ((2:ℤ)^B)<2^(B+2) :=by
  unfold count;rw [pow_add];push_cast;have q : (0:ℤ)<(2:ℤ)^B :=by positivity
  have cast : ((2^B:ℕ):ℤ)=(2:ℤ)^B :=by simp
  omega
theorem keep (a : Fin 1→ℚ) (x : Fin 1→ℤ) (lo hi : ℤ) (prev : x 0∈interval lo hi)
    (nc : a≠0) (cut : ((fun i=>(a i:ℝ)) ⬝ᵥ ((fun i=>(x i:ℝ))-(fun _=>(mid lo hi:ℝ))))<0) :
    if 0<a 0 then x 0∈interval lo (mid lo hi-1) else x 0∈interval (mid lo hi+1) hi :=by
  have nz : a 0≠0 :=by intro eq;apply nc;funext i;fin_cases i;exact eq
  have h : (a 0:ℝ)*((x 0:ℝ)-(mid lo hi:ℝ))<0 :=by simpa [dotProduct] using cut
  have old:=Finset.mem_Icc.mp prev
  by_cases s : 0<a 0
  · rw [if_pos s];have z : (x 0:ℝ)< mid lo hi :=by
      have n:=neg_of_mul_neg_right h (show 0 ≤ (a 0:ℝ) by exact_mod_cast s.le);linarith
    have iz : x 0< mid lo hi :=by exact_mod_cast z
    exact Finset.mem_Icc.mpr ⟨old.1,by omega⟩
  · rw [if_neg s]
    have sign : a 0<0 :=lt_of_le_of_ne (le_of_not_gt s) nz
    have z : (mid lo hi:ℝ)<x 0 :=by
      have n:=pos_of_mul_neg_right h (show (a 0:ℝ)≤0 by exact_mod_cast sign.le);linarith
    have iz : mid lo hi<x 0 :=by exact_mod_cast z
    exact Finset.mem_Icc.mpr ⟨by omega,old.2⟩
end PackingLine
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape PackingFrameTape
noncomputable section
namespace PackingJobs
set_option maxHeartbeats 800000
theorem negExact (q : ℚ) : neg (word q)=word (-q) :=by unfold neg;rw [subEq,zero_sub]
end PackingJobs
end
end

section
open Finset Matrix
noncomputable section
namespace PackingLatticeVolume
theorem shrinkLimit (n B : ℕ) (v : ℕ→ℝ) (start : v 0 ≤ (2:ℝ)^(n*B))
    (step : ∀ j < limit n B,v (j+1) ≤ Real.exp (-1/(8*((n:ℝ)+1)))*v j) :
    v (limit n B)<1 :=by
  let δ:= -1/(8*((n:ℝ)+1))
  have it (j : ℕ) (h : j ≤ limit n B) : v j ≤ Real.exp ((j:ℝ)*δ)*2^(n*B) :=by
    induction j with
    | zero=>simpa using start
    | succ j ih=>
      have t:=mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos δ).le
      have eq : Real.exp δ*(Real.exp ((j:ℝ)*δ)*(2:ℝ)^(n*B))=Real.exp (((j+1:ℕ):ℝ)*δ)*2^(n*B) :=by
        rw [←mul_assoc,←Real.exp_add,Nat.cast_add,Nat.cast_one];ring_nf
      exact (step j (by omega)).trans (t.trans_eq eq)
  have δeq : ((limit n B:ℕ):ℝ)*δ=-((n*B:ℕ):ℝ)-1 :=by dsimp [limit,δ];push_cast;field_simp;ring
  have two : (2:ℝ) ≤ Real.exp 1 :=by linarith only [Real.add_one_le_exp 1]
  have h:=it _ le_rfl
  rw [δeq] at h
  have e : (2:ℝ)^(n*B) ≤ Real.exp ((n*B:ℕ):ℝ) :=by simpa [←Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) two (n*B)
  refine h.trans_lt ((mul_le_mul_of_nonneg_left e (Real.exp_pos _).le).trans_lt ?_)
  rw [←Real.exp_add]
  calc
    _ < Real.exp 0 :=Real.exp_lt_exp.mpr (by linarith)
    _ = 1 :=Real.exp_zero
end PackingLatticeVolume
end
end

section
open Matrix Finset PackingRationalMetric PackingNativeInverse PackingFrameTape PackingAffineSlice
open EdgeSublinearMWIS.Main.GLS EllipsoidRounding PackingStoredShape PackingNodeUpdate
noncomputable section
namespace PackingLayerSize
set_option maxHeartbeats 800000
theorem absFits {b : ℕ} {q : ℚ} (h : Fits b q) : |(q:ℝ)| ≤ (2:ℝ)^b :=by
  have u : |(q.num:ℝ)| ≤ (2:ℝ)^b :=by
    have v : ((q.num.natAbs:ℕ):ℝ) ≤ (2:ℝ)^b :=by exact_mod_cast h.1
    simpa using v
  have de : (1:ℝ) ≤ q.den :=by exact_mod_cast q.den_pos
  have den : 0 < (q.den:ℝ) :=by exact_mod_cast q.den_pos
  have e : (q:ℝ)=(q.num:ℝ)/q.den :=by exact_mod_cast q.num_div_den.symm
  rw [e,abs_div,abs_of_pos den];exact (div_le_iff₀ den).2 (u.trans (le_mul_of_one_le_right (by positivity) de))
theorem integerFits (b : ℕ) (z : ℤ) (h : |z| ≤ (2:ℤ)^b) : Fits b (z:ℚ) :=by
  have s : ((z.natAbs:ℕ):ℤ) ≤ (2:ℤ)^b :=by simpa only [Int.natCast_natAbs] using h
  exact ⟨by simpa only [Rat.num_intCast] using (show z.natAbs ≤ 2^b by exact_mod_cast s),by simp [Nat.one_le_two_pow]⟩
theorem floorFits {b : ℕ} {q : ℚ} (h : Fits b q) : Fits (b+1) (⌊q⌋:ℤ) :=by
  have a:=abs_le.mp (absFits h)
  have lo:=Int.floor_le (q:ℝ);have hi:=Int.lt_floor_add_one (q:ℝ)
  rw [Rat.floor_cast] at lo hi
  apply integerFits
  have one : (1:ℝ) ≤ 2^b :=one_le_pow₀ (by norm_num)
  have bound : |(⌊q⌋:ℤ)| ≤ (2:ℤ)^(b+1) :=by
    apply abs_le.mpr;constructor
    · exact_mod_cast (show -((2:ℝ)^(b+1)) ≤ (⌊q⌋:ℝ) by rw [pow_succ];push_cast;nlinarith only [a.1,hi,one])
    · exact_mod_cast (show (⌊q⌋:ℝ) ≤ (2:ℝ)^(b+1) by rw [pow_succ];nlinarith only [a.2,lo,one])
  exact bound
theorem initialBits (n b : ℕ) : FrameBits b (identity n) :=by
  have h : Height b (lift (1 : Matrix (Fin n) (Fin n) ℤ)) :=by
    intro i j;by_cases e : i=j <;> simp [lift,Matrix.one_apply,e,Fits,Nat.one_le_two_pow]
  exact ⟨h,h,fun i=>by change Fits b 0;simp [Fits,Nat.one_le_two_pow]⟩
theorem coordinateBox {n k b : ℕ} (F : Frame n k) (Fsize : FrameBits b F) (nb : n≤b) (T : ℝ) (t : T ≤ (2:ℝ)^b)
    (Q : Set (Fin n→ℝ)) (box : ∀ x∈Q,∀ i,|x i| ≤ T) (y : Fin k→ℝ) (hy : y∈preimage F.columns F.origin Q) (i : Fin k) :
    |y i| ≤ (2:ℝ)^(3*b) :=by
  have coeff (j : Fin n) : |(F.inverseRows i j:ℝ)| ≤ (2:ℝ)^b :=by
    have h:=absFits (Fsize.2.1 i j);change |((F.inverseRows i j:ℚ):ℝ)| ≤ _ at h;exact_mod_cast h
  have nR : (n:ℝ) ≤ (2:ℝ)^b :=by exact_mod_cast nb.trans (Nat.lt_two_pow_self (n:=b)).le
  calc
    _ ≤ ∑ j,|(F.inverseRows i j:ℝ)| * T :=coordinateBound F Q T box y hy i
    _ ≤ ∑ _j : Fin n,(2:ℝ)^b*2^b :=Finset.sum_le_sum (fun j _=>(mul_le_mul_of_nonneg_left t (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right (coeff j) (by positivity)))
    _ = (n:ℝ)*((2:ℝ)^b*2^b) :=by simp
    _ ≤ (2:ℝ)^b*(2^b*2^b) :=mul_le_mul_of_nonneg_right nR (by positivity)
    _ = _ :=by rw [←pow_add,←pow_add];congr 1;omega
def childHeight (k f u t : ℕ) := f+(k*(f+u+1)+t)+1
theorem childBits {n k f u t : ℕ} (F : Frame n (k+1)) (old : FrameBits f F) (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ)
    (unit : V*U=1) (hU : Height u (lift U)) (hV : Height u (lift V)) (z : ℤ) (hs : Fits t (z:ℚ)) :
    FrameBits (childHeight (k+1) f u t) (F.child U V unit z) :=by
  let M:=F.columns*U
  let L:=V*F.inverseRows
  have mh : Height ((k+1)*(f+u+1)) (lift M) :=by dsimp only [M];rw [liftProduct];exact mulHeight _ _ old.1 hU
  have lh : Height ((k+1)*(f+u+1)) (lift L) :=by dsimp only [L];rw [liftProduct,Nat.add_comm f u];exact mulHeight _ _ hV old.2.1
  refine ⟨fun i j=>widen (mh i j.castSucc) (by unfold childHeight;omega),fun i j=>widen (lh i.castSucc j) (by unfold childHeight;omega),?_⟩
  intro i
  have eq : ((F.child U V unit z).origin i:ℚ)=(F.origin i:ℚ)+(M i (Fin.last k):ℚ)*z :=by
    change (((F.origin+M *ᵥ Pi.single (Fin.last k) z) i:ℤ):ℚ)=_
    rw [Matrix.mulVec_single];change ((F.origin i+M i (Fin.last k)*z:ℤ):ℚ)=_;push_cast;rfl
  rw [eq];exact plusFits (old.2.2 i) (productFits (mh i _) hs)
def digitWidth (n : ℕ) :=6*(n+2)
theorem branchWidth (n : ℕ) : PackingNodeChoice.width n ≤ 2^(digitWidth n) :=by
  have h:=Nat.mul_le_mul_right (2^(3*n+4)) (Nat.lt_two_pow_self (n:=n)).le
  change n*2^(3*n+4) ≤ _
  apply h.trans;rw [←pow_add];apply Nat.pow_le_pow_right (by decide);unfold digitWidth;omega
theorem sliceCode {n h d : ℕ} {v : ℚ} (hb : Fits h v) (hx : d ≤ 2^(digitWidth n)) :
    Fits (h+1+digitWidth n+1+digitWidth n+1) ((⌊v⌋-(PackingNodeChoice.width n:ℤ)+(d:ℤ):ℤ):ℚ) :=by
  have wz:=integerFits (digitWidth n) (PackingNodeChoice.width n:ℤ) (by rw [abs_of_nonneg (Int.natCast_nonneg _)];exact_mod_cast branchWidth n)
  have dz:=integerFits (digitWidth n) (d:ℤ) (by rw [abs_of_nonneg (Int.natCast_nonneg _)];exact_mod_cast hx)
  push_cast
  simpa only [Int.cast_natCast] using plusFits (minusFits (floorFits hb) wz) dz
def advance (n b : ℕ) :=2^(80*(n+2))*(b+1)
theorem afterSlice {N k j b : ℕ} (kb : k+1 ≤ N) (jlim : j ≤ PackingLatticeVolume.limit (k+1) (4*b)) :
    let s:=height (4*b) j (k+1)
    let u:=PackingPhysicalBranch.levelBudget (k+1) s
    childHeight (k+1) b u ((k+1)*(u+s+1)+1+digitWidth N+1+digitWidth N+1) ≤ advance N b :=by
  let T:=2^(N+2)
  have nt : N ≤ T :=(Nat.lt_two_pow_self (n:=N)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have kT:=kb.trans nt
  have scaleK : 2^(20*(k+1+2)) ≤ T^20 :=by dsimp [T];rw [←pow_mul];apply Nat.pow_le_pow_right (by decide);omega
  have scale : T^80=2^(80*(N+2)) :=by dsimp [T];rw [←pow_mul,Nat.mul_comm]
  let S:=height (4*b) (PackingLatticeVolume.limit T (4*b)) T
  have jj : j ≤ PackingLatticeVolume.limit T (4*b) :=jlim.trans (by unfold PackingLatticeVolume.limit;gcongr)
  have small : height (4*b) j (k+1) ≤ S :=by dsimp [S,height];gcongr
  have sU:=Nat.mul_le_mul scaleK (Nat.add_le_add_right small 1)
  let U:=T^20*(S+1)
  dsimp only
  change childHeight (k+1) b _ _ ≤ advance N b
  have b0 : childHeight (k+1) b (PackingPhysicalBranch.levelBudget (k+1) (height (4*b) j (k+1)))
      ((k+1)*(PackingPhysicalBranch.levelBudget (k+1) (height (4*b) j (k+1))+height (4*b) j (k+1)+1)+1+digitWidth N+1+digitWidth N+1)
      ≤ childHeight T b U (T*(U+S+1)+1+digitWidth T+1+digitWidth T+1) :=by
    dsimp [U,childHeight,PackingPhysicalBranch.levelBudget,digitWidth] at *;gcongr
  apply b0.trans
  rw [show advance N b=T^80*(b+1) from by rw [advance,scale]]
  dsimp only [S,U,childHeight,height,PackingLatticeVolume.limit,digitWidth]
  have big : 4 ≤ T :=by dsimp [T];exact (show 2^2 ≤ 2^(N+2) by apply Nat.pow_le_pow_right (by decide);omega)
  obtain ⟨r,h⟩:=Nat.exists_eq_add_of_le big
  rw [h]
  simp only [Nat.mul_add]
  ring_nf
  omega
end PackingLayerSize
end
end

section
open Matrix Finset EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidIteration
open PackingStoredShape PackingNodeUpdate PackingRationalMetric PackingAffineSlice PackingLayerSize
noncomputable section
namespace PackingInitialBall
set_option maxHeartbeats 600000
theorem realBall (n B : ℕ) : realShape (ball n B)=((2:ℝ)^(2*B)) • (1 : Matrix (Fin n) (Fin n) ℝ) :=by
  ext i j;by_cases e : i=j <;> simp [realShape,ball,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,e]
theorem setup (n B : ℕ) : Stored B 0 (ball n B) 0 :=by
  have pos : (0:ℝ)<2^(2*B) :=by positivity
  have one : (1:ℝ)≤2^(2*B) :=one_le_pow₀ (by norm_num)
  constructor
  · rw [realBall];exact Matrix.PosDef.one.smul pos
  · intro x;rw [realBall,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
    simp only [Nat.mul_zero,pow_zero,inv_one,one_mul]
    apply le_mul_of_one_le_left _ one;exact Finset.sum_nonneg fun i _=>mul_self_nonneg _
  · intro x;rw [realBall,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
    rw [show radius B 0=(2:ℝ)^B by simp [radius],←pow_mul,show B*2=2*B by omega]
  · intro i;simp [centerLimit]
  · intro i j
    by_cases eq : i=j
    · subst j;change Fits _ (((2:ℚ)^(2*B))*((1 : Matrix (Fin n) (Fin n) ℚ) i i))
      rw [Matrix.one_apply_eq,mul_one]
      have f:=integerFits (2*B) (2^(2*B)) (by rw [abs_of_nonneg (by positivity)])
      apply widen (s:=2*B) _ (by unfold height;omega)
      simpa only [Int.cast_pow,Int.cast_ofNat] using f
    · change Fits _ (((2:ℚ)^(2*B))*((1 : Matrix (Fin n) (Fin n) ℚ) i j))
      simp [Matrix.one_apply,eq,Fits,Nat.one_le_two_pow]
  · intro i;change Fits _ 0;simp [Fits,Nat.one_le_two_pow]
theorem contains {N k b : ℕ} (F : Frame N k) (bits : FrameBits b F) (kn : k≤N) (nb : N≤b) (T : ℝ) (t : T ≤ (2:ℝ)^b)
    (Q : Set (Fin N→ℝ)) (box : ∀ x∈Q,∀ i,|x i| ≤ T) (y : Fin k→ℝ) (mem : y∈preimage F.columns F.origin Q) :
    inside (ball k (4*b)) 0 y :=by
  have coord:=coordinateBox F bits nb T t Q box y mem
  have kR : (k:ℝ) ≤ (2:ℝ)^b :=by exact_mod_cast (kn.trans nb).trans (Nat.lt_two_pow_self (n:=b)).le
  have norm : y ⬝ᵥ y ≤ (2:ℝ)^(2*(4*b)) :=by
    calc
      _ ≤ ∑ _j : Fin k,((2:ℝ)^(3*b))^2 :=Finset.sum_le_sum (fun i _=>by simpa only [←sq,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (coord i) 2)
      _ = (k:ℝ)*((2:ℝ)^(3*b))^2 :=by simp
      _ ≤ (2:ℝ)^b*((2:ℝ)^(3*b))^2 :=mul_le_mul_of_nonneg_right kR (sq_nonneg _)
      _ ≤ _ :=by rw [←pow_mul,←pow_add];apply pow_le_pow_right₀ (by norm_num);omega
  have z : Cast.realVector (0 : Fin k→ℚ)=0 :=by ext i;simp [Cast.realVector]
  unfold inside;rw [z,sub_zero,realBall,inverse_smul Matrix.PosDef.one _ (by positivity),inv_one,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left norm (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
theorem initialDet (n B : ℕ) : Real.sqrt (realShape (ball n B)).det=remaining n B 0 :=by
  rw [realBall,Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one,←pow_mul]
  rw [show (2:ℝ)^(2*B*n)=((2:ℝ)^(n*B))^2 by rw [←pow_mul];congr 1;ring,Real.sqrt_sq (by positivity)]
  simp [remaining]
theorem next (n B j : ℕ) : remaining n B (j+1)=Real.exp (rate n)*remaining n B j :=by
  unfold remaining;rw [←mul_assoc,←Real.exp_add,Nat.cast_add,Nat.cast_one];ring_nf
theorem endSmall (n B : ℕ) : remaining n B (PackingLatticeVolume.limit n B)<1 :=
  PackingLatticeVolume.shrinkLimit n B (remaining n B) (by simp [remaining]) (fun j _=>(next n B j).le)
theorem advancePermitted {n B j : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (clock : j ≤ PackingLatticeVolume.limit n B) (det : Real.sqrt (realShape A).det ≤ remaining n B j)
    (low : 1 ≤ Real.sqrt (realShape A).det) : j < PackingLatticeVolume.limit n B :=by
  apply lt_of_le_of_ne clock;intro eq;subst j;exact (not_lt_of_ge (low.trans det)) (endSmall n B)
end PackingInitialBall
end
end

section
open PackingFlatMachine
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs
open PackingLayerSize PackingStoredShape PackingNativeInverse PackingNativeMetric PackingNativeMatrices PackingBranchTape
open EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding
noncomputable section
namespace PackingSearch
set_option maxHeartbeats 650000
theorem initialCode {N k : ℕ} (b : ℕ) (F : Frame N k) :
    start ((k,b,PackingNodeChoice.width N),code F)=encoded (initial b F) :=by
  unfold start encoded initial;dsimp only
  rw [PackingNodeUpdate.ballExact,blank,PackingNodeUpdate.zeroExact]
  simp only [initialInterval,powerExact,negExact,Int.cast_neg,Int.cast_pow,Int.cast_ofNat]
theorem widthPos {N : ℕ} (nn : 0<N) : 0 < PackingNodeChoice.width N :=Nat.mul_pos nn (by positivity)
theorem widthMono {k N : ℕ} (le : k≤N) : PackingNodeChoice.width k ≤ PackingNodeChoice.width N :=by
  unfold PackingNodeChoice.width;gcongr <;> omega
theorem twiceWidth (N : ℕ) : 2*PackingNodeChoice.width N ≤ 2^(digitWidth N) :=by
  unfold PackingNodeChoice.width digitWidth
  have bound:=Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2^(3*N+4)) (Nat.lt_two_pow_self (n:=N)).le)
  apply bound.trans
  rw [←pow_add,show 2*2^(N+(3*N+4))=2^(N+(3*N+4)+1) from (pow_succ' _ _).symm]
  apply Nat.pow_le_pow_right (by decide);omega
theorem growLarge {N : ℕ} (h : 0<N) (b : ℕ) : advance N b ≤ grow N b :=by
  dsimp [grow,nextBound,advance,PackingNodeChoice.width]
  apply Nat.mul_le_mul_right
  have w : 2^(3*N+4) ≤ N*2^(3*N+4) :=Nat.le_mul_of_pos_left _ h
  apply le_trans _ (Nat.pow_le_pow_left w 40)
  rw [←pow_mul];apply Nat.pow_le_pow_right (by decide);omega
theorem more {N : ℕ} (nn : 0<N) (b : ℕ) : b+1 ≤ grow N b :=by
  dsimp [grow,nextBound];apply Nat.le_mul_of_pos_left;exact pow_pos (widthPos nn) _
theorem newValid {N k b0 b : ℕ} (F : Frame N k) (kn : 1≤k) (cap : k≤N) (nb : N≤b) (root : b0≤b)
    (depth : b=allowance N b0 (N-k)) (fs : FrameBits b F) (Q : Set (Fin N→ℝ)) (box : ∀ x∈Q,∀ i,|x i| ≤ (2:ℝ)^b0) :
    Valid b0 Q (initial b F) :=by
  refine ⟨kn,cap,nb,root,depth,fs,?_⟩
  have powle : (2:ℝ)^b0 ≤ 2^b :=pow_le_pow_right₀ (by norm_num) root
  by_cases h : (initial b F).k=1
  · rw [if_pos h];dsimp only [initial];refine ⟨rfl,rfl,by omega,by simpa using PackingLine.start (4*b),?_,?_,?_⟩
    · intro z hz i
      have bb:=coordinateBox F fs nb ((2:ℝ)^b0) powle Q box (zCast z) hz i
      have abs : |(z i:ℝ)| ≤ (2:ℝ)^(4*b) :=bb.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      exact_mod_cast abs_le.mp abs
    · rw [abs_neg,abs_of_nonneg (by positivity)];omega
    · rw [abs_of_nonneg (by positivity)];omega
  · rw [if_neg h];dsimp only [initial];exact ⟨PackingInitialBall.setup ..,Nat.zero_le _,(PackingInitialBall.initialDet ..).le,
      fun z hz=>PackingInitialBall.contains F fs cap nb _ powle Q box (zCast z) hz,rfl,rfl⟩
end PackingSearch
end
end

section
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingLayerSize PackingStoredShape PackingNativeInverse PackingNativeMetric PackingNativeMatrices PackingBranchTape
open PackingFlatMachine EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding
noncomputable section
namespace PackingSlabs
set_option maxHeartbeats 680000
def layers {N k : ℕ} (b : ℕ) (F : Frame N (k+1)) (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (unit : V*U=1) (h : ℤ) : List (Task N) :=
  (List.range (degree (PackingNodeChoice.width N))).map (fun (d : ℕ)=>initial (grow N b) (F.child U V unit (h-(PackingNodeChoice.width N:ℤ)+(d:ℤ))))
theorem produced {N k b j : ℕ} (F : Frame N (k+1)) (A : MatQ (k+1)) (c : Fin (k+1)→ℚ) (lo hi : ℤ)
    (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (unit : V*U=1) (h : ℤ) :
    generated (encoded (⟨k+1,b,j,F,A,c,lo,hi⟩ : Task N),(rectangle (lift U),rectangle (lift V)),word h)=(layers b F U V unit h).map encoded :=by
  unfold generated layers;rw [List.map_map]
  apply List.map_congr_left;intro i _
  unfold childAt;dsimp only [encoded,make,Prod.fst,Prod.snd,Function.comp_def,Nat.pred_succ]
  rw [PackingBranchTape.naturalExact,PackingBranchTape.naturalExact,subEq,addExact]
  have q : (h:ℚ)-(PackingNodeChoice.width N:ℕ)+(i:ℕ)=((h-(PackingNodeChoice.width N:ℤ)+i:ℤ):ℚ) :=by push_cast;rfl
  rw [q,PackingFrameTape.childExact F U V unit]
  exact initialCode _ _
theorem atFrame {N k : ℕ} (F : Frame N k) (Q : Set (Fin N→ℝ)) (z : Fin k→ℤ) :
    zCast z∈preimage F.columns F.origin Q ↔ zCast (PackingAffineSlice.evaluate F.columns F.origin z)∈Q :=by
  rw [atInteger];rfl
theorem location {N k b j : ℕ} (F : Frame N (k+1)) (A : MatQ (k+1)) (c : Fin (k+1)→ℚ) (lo hi : ℤ)
    (Q : Set (Fin N→ℝ)) (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (vu : V*U=1) (uv : U*V=1) (h : ℤ) (kn : k+1≤N)
    (loc : ∀ z : Fin (k+1)→ℤ,zCast (U *ᵥ z)∈preimage F.columns F.origin Q →
      z (Fin.last k)∈Finset.Icc (h-(PackingNodeChoice.width (k+1):ℤ)) (h+(PackingNodeChoice.width (k+1):ℤ))) :
    possible Q (⟨k+1,b,j,F,A,c,lo,hi⟩ : Task N) ↔ ∃ t∈layers b F U V vu h,possible Q t :=by
  constructor
  · rintro ⟨z,hz⟩
    let w:=V *ᵥ z
    have lift : U *ᵥ w=z :=by dsimp [w];rw [Matrix.mulVec_mulVec,uv,Matrix.one_mulVec]
    have range:=Finset.mem_Icc.mp (loc w (lift ▸ hz))
    have more : (PackingNodeChoice.width (k+1):ℤ)≤PackingNodeChoice.width N :=by exact_mod_cast widthMono kn
    let r:=w (Fin.last k)-(h-(PackingNodeChoice.width N:ℤ))
    have non : 0 ≤ r :=by dsimp [r];omega
    have rg : r≤2*(PackingNodeChoice.width N:ℤ) :=by dsimp [r];omega
    have val : (r.toNat:ℤ)=r :=Int.toNat_of_nonneg non
    have index : r.toNat < degree (PackingNodeChoice.width N) :=by unfold degree;omega
    let v:=fun i : Fin k=>w i.castSucc
    have position : h-(PackingNodeChoice.width N:ℤ)+(r.toNat:ℤ)=w (Fin.last k) :=by rw [val];dsimp [r];ring
    have restore : Fin.snoc v (w (Fin.last k))=w :=by funext i;refine Fin.lastCases ?_ (fun l=>?_) i <;> simp [v]
    refine ⟨_,List.mem_map.mpr ⟨r.toNat,List.mem_range.mpr index,rfl⟩,v,?_⟩
    apply (atFrame _ _ _).2
    change zCast (PackingAffineSlice.evaluate (F.child U V vu _).columns (F.child U V vu _).origin v)∈Q
    rw [liftChild F U V vu _ v,position,restore,lift]
    exact (atFrame F Q z).1 hz
  · rintro ⟨t,mem,v,hv⟩
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem
    let t:=h-(PackingNodeChoice.width N:ℤ)+(i:ℤ)
    refine ⟨U *ᵥ Fin.snoc v t,(atFrame _ _ _).2 ?_⟩
    have value:=(atFrame (F.child U V vu t) Q v).1 hv
    exact (congrArg (fun f=>zCast f∈Q) (liftChild F U V vu t v)).mp value
theorem preserve {N k b j b0 : ℕ} (F : Frame N (k+1)) (A : MatQ (k+1)) (c : Fin (k+1)→ℚ) (lo hi : ℤ)
    (Q : Set (Fin N→ℝ)) (box : ∀x∈Q,∀i,|x i| ≤ (2:ℝ)^b0) (positive : 1≤k)
    (prev : Valid b0 Q (⟨k+1,b,j,F,A,c,lo,hi⟩ : Task N))
    (U V : Matrix (Fin (k+1)) (Fin (k+1)) ℤ) (unit : V*U=1)
    (aU : Height (PackingPhysicalBranch.levelBudget (k+1) (height (4*b) j (k+1))) (lift U))
    (aV : Height (PackingPhysicalBranch.levelBudget (k+1) (height (4*b) j (k+1))) (lift V)) :
    ∀ x∈layers b F U V unit ⌊PackingNodeChoice.coordinate V c (Fin.last k)⌋,Valid b0 Q x :=by
  obtain ⟨_,cap,nb,root,depth,fb,good⟩:=prev
  change k+1≤N at cap
  change N≤b at nb
  change b0≤b at root
  change b=allowance N b0 (N-(k+1)) at depth
  change (if k+1=1 then _ else _) at good
  rw [if_neg (by omega : ¬k+1=1)] at good
  let s:=height (4*b) j (k+1)
  let u:=PackingPhysicalBranch.levelBudget (k+1) s
  have coord : Fits ((k+1)*(u+s+1)) (PackingNodeChoice.coordinate V c (Fin.last k)) :=dotFits (aV (Fin.last k)) good.1.centerBits
  have nn : 0<N :=by omega
  have big:=more nn b
  intro x hx;obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hx
  have digit : d≤2^(digitWidth N) :=by have h:=List.mem_range.mp hd;change d<2*PackingNodeChoice.width N+1 at h;exact (by omega : d≤2*PackingNodeChoice.width N).trans (twiceWidth N)
  let f:= ⌊PackingNodeChoice.coordinate V c (Fin.last k)⌋
  let h:=f-(PackingNodeChoice.width N:ℤ)+(d:ℤ)
  have slice:=sliceCode (n:=N) coord digit
  have child:=childBits F fb U V unit aU aV h slice
  have level:=(afterSlice cap good.2.1).trans (growLarge nn b)
  have size : FrameBits (grow N b) (F.child U V unit h) :=
    ⟨fun i l=>widen (child.1 i l) level,fun i l=>widen (child.2.1 i l) level,fun i=>widen (child.2.2 i) level⟩
  apply newValid _ positive (by omega) (by omega) (by omega) _ size Q box
  change grow N b=allowance N b0 (N-k)
  rw [show N-k=(N-(k+1))+1 by omega,allowance,Function.iterate_succ_apply']
  exact congrArg (grow N) depth
end PackingSlabs
end
end

section
open PackingJobs PackingSearch PackingLayerSize
noncomputable section
namespace PackingClock
theorem along {N : ℕ} (nn : 0<N) (b0 d : ℕ) : allowance N b0 d+1 ≤ (2*(PackingNodeChoice.width N)^40)^d*(b0+1) :=by
  induction d with
  | zero=>simp [allowance]
  | succ d ih=>
    have u : 0<(PackingNodeChoice.width N)^40 :=pow_pos (widthPos nn) _
    have v : 1 ≤ (PackingNodeChoice.width N)^40*(allowance N b0 d+1) :=Nat.mul_pos u (Nat.succ_pos _)
    have le:=Nat.mul_le_mul_left (2*(PackingNodeChoice.width N)^40) ih
    rw [show allowance N b0 (d+1)=grow N (allowance N b0 d) from Function.iterate_succ_apply' ..]
    change _ + 1 ≤ (2*PackingNodeChoice.width N^40)^(d+1)*(b0+1)
    rw [pow_succ' (2*PackingNodeChoice.width N^40) d,Nat.mul_assoc]
    apply le_trans _ le
    change PackingNodeChoice.width N ^ 40 * (allowance N b0 d + 1) + 1 ≤ _
    rw [Nat.mul_assoc];omega
theorem maxBound {N k b0 b : ℕ} (nn : 0<N) (eq : b=allowance N b0 (N-k)) : b ≤ maxB N b0 :=by
  have s:=along nn b0 (N-k)
  have one : 1≤2*(PackingNodeChoice.width N)^40 :=by have h:=pow_pos (widthPos nn) 40;omega
  exact (show b≤ _ by simpa only [eq] using (Nat.le_succ _).trans s).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right one (Nat.sub_le _ _)))
theorem positive {G H k j : ℕ} (jG : j<G) : 0<Wt G H k j :=by
  unfold Wt;have u : 1 ≤ (degree H+1)^k :=Nat.one_le_pow _ _ (by omega)
  have b:=Nat.mul_le_mul_left G u;omega
theorem cut {G H k j : ℕ} (jG : j<G) : Wt G H k (j+1)<Wt G H k j :=by
  have w:=positive (H:=H) (k:=k) jG;unfold Wt at *;omega
theorem split {G H k j : ℕ} (jG : j<G) : degree H*Wt G H k 0<Wt G H (k+1) j :=by
  have u : 1 ≤ (degree H+1)^k :=Nat.one_le_pow _ _ (by omega)
  have b:=Nat.mul_le_mul_left G u
  unfold Wt;rw [Nat.sub_zero,pow_succ]
  have eq : G*((degree H+1)^k*(degree H+1))=degree H*(G*(degree H+1)^k)+G*(degree H+1)^k :=by ring
  rw [eq];omega
theorem turnBudget {N k b0 b j : ℕ} (kn : k≤N) (cap : b ≤ maxB N b0)
    (j0 : j≤PackingLatticeVolume.limit k (4*b) ∨ j≤4*b+2) : j<fuel N b0 :=by
  have h : PackingLatticeVolume.limit k (4*b) ≤ PackingLatticeVolume.limit N (4*maxB N b0) :=by unfold PackingLatticeVolume.limit;gcongr
  unfold fuel;rcases j0 with h'|h' <;> omega
end PackingClock
end
end

section
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingLayerSize PackingStoredShape PackingFlatMachine PackingNativeInverse PackingNativeMatrices PackingBranchTape
open EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding
noncomputable section
namespace PackingExecution
set_option maxHeartbeats 750000
def age {N : ℕ} (t : Task N) :=if t.k=1 then 0 else t.j
theorem stored {N b0 : ℕ} {Q : Set (Fin N→ℝ)} {t : Task N} (v : Valid b0 Q t) :
    Stored (4*t.b) (age t) t.A t.c :=by
  have g:=v.2.2.2.2.2.2
  by_cases u:t.k=1
  · rw [if_pos u] at g;rw [age,if_pos u,g.1,g.2.1];exact PackingInitialBall.setup ..
  · rw [if_neg u] at g;rw [age,if_neg u];exact g.1
theorem young {N b0 : ℕ} {Q : Set (Fin N→ℝ)} {t : Task N} (v : Valid b0 Q t) : t.j<PackingClock.fuel N b0 :=by
  obtain ⟨k,kn,_,_,dep,_,g⟩:=v
  apply PackingClock.turnBudget kn (PackingClock.maxBound (by omega) dep)
  by_cases h : t.k=1
  · rw [if_pos h] at g;exact Or.inr g.2.2.1
  · rw [if_neg h] at g;exact Or.inl g.2.1
theorem empty {N b0 : ℕ} {Q : Set (Fin N→ℝ)} {t : Task N} (v : Valid b0 Q t) (no : ¬possible Q t) :
    Reduction b0 Q t [] :=by
  refine ⟨[],rfl,by simp,by simpa using no,?_⟩
  exact PackingClock.positive (young v)
theorem one {N b0 : ℕ} {Q : Set (Fin N→ℝ)} {t u : Task N} (v : Valid b0 Q t)
    (ok : Valid b0 Q u) (same : possible Q t ↔ possible Q u) (dim : u.k=t.k) (tick : u.j=t.j+1) :
    Reduction b0 Q t [encoded u] :=by
  refine ⟨[u],rfl,by simpa using ok,by simpa using same,?_⟩
  simpa only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,weight,dim,tick] using
    (PackingClock.cut (H:=PackingNodeChoice.width N) (k:=t.k) (young v))
theorem castGlobal {N : ℕ} (t : Task N) (z : Fin t.k→ℤ) :
    PackingAffineSlice.evaluate t.F.columns t.F.origin (liftVec z)=liftVec (global t z) :=by
  ext i;simp [PackingAffineSlice.evaluate,liftVec,global]
theorem castPoint {k : ℕ} (p : Fin k→ℤ) : Cast.realVector (liftVec p)=zCast p :=by ext i;simp [liftVec,Cast.realVector,zCast]
theorem pulledExact {N : ℕ} (t : Task N) (r : PackingActions.Result) (u : Fin N→ℚ) (rest : List Bool) :
    PackingActions.pulled ((encoded t,r),false::(encVec u++rest))=
      PackingNativeMatrices.vec (PackingLocalCut.integralNormal (projected t.F.columns u)) :=
  PackingLocalCut.rowExact t.F u rest
theorem nzNormal {k : ℕ} (v : Fin k→ℚ) : PackingLocalCut.integralNormal v≠0 ↔ v≠0 :=by
  change (PackingLocalCut.factor v:ℚ) • v≠0 ↔ _
  rw [smul_ne_zero_iff];simp [show (PackingLocalCut.factor v:ℚ)≠0 by exact_mod_cast (PackingLocalCut.positive v).ne']
theorem strict {N : ℕ} (t : Task N) (Q : Set (Fin N→ℝ)) (p : Fin t.k→ℤ) (u : Fin N→ℚ) (α : ℚ)
    (v : ∀x∈Q,∑ i,(u i:ℝ)*x i≤(α:ℝ)) (h : (α:ℝ)<∑i,(u i:ℝ)*((liftVec (global t p) i:ℚ):ℝ)) :
    ∀x∈preimage t.F.columns t.F.origin Q,Cast.realVector (PackingLocalCut.integralNormal (projected t.F.columns u)) ⬝ᵥ (x-Cast.realVector (liftVec p))<0 :=
  PackingLocalCut.separator t.F Q (liftVec p) u α v (by rwa [castGlobal])
theorem zeroImpossible {N : ℕ} (t : Task N) (Q : Set (Fin N→ℝ)) (p : Fin t.k→ℤ) (u : Fin N→ℚ)
    (cuts : ∀x∈preimage t.F.columns t.F.origin Q,Cast.realVector (PackingLocalCut.integralNormal (projected t.F.columns u)) ⬝ᵥ (x-Cast.realVector (liftVec p))<0)
    (z : projected t.F.columns u=0) : ¬possible Q t :=by
  rintro ⟨x,hx⟩;exact PackingLocalCut.empty_of_zero t.F Q (liftVec p) u cuts z _ hx
end PackingExecution
end
end

section
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingNativeInverse PackingPolarBits PackingFlatMachine PackingNativeMatrices PackingNativeMetric PackingBranchTape PackingActions PackingExecution
open EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding
noncomputable section
namespace PackingLineTransition
set_option maxHeartbeats 700000
def lower (s : Bool) (lo hi : ℤ) :=if s then lo else PackingLine.mid lo hi+1
def upper (s : Bool) (lo hi : ℤ) :=if s then PackingLine.mid lo hi-1 else hi
theorem preserved {N b0 b j : ℕ} (F : Frame N 1) (A : MatQ 1) (c : Fin 1→ℚ) (lo hi : ℤ) (Q : Set (Fin N→ℝ))
    (valid : Valid b0 Q (⟨1,b,j,F,A,c,lo,hi⟩ : Task N)) (h : lo≤hi) (a : Fin 1→ℚ) (nz : a≠0)
    (sep : ∀x∈preimage F.columns F.origin Q,Cast.realVector a ⬝ᵥ (x-Cast.realVector (liftVec (fun _ : Fin 1=>PackingLine.mid lo hi)))<0) :
    Valid b0 Q (⟨1,b,j+1,F,A,c,lower (decide (0<a 0)) lo hi,upper (decide (0<a 0)) lo hi⟩ : Task N) :=by
  obtain ⟨p,q,nb,bb,eq,fs,g⟩:=valid
  dsimp only [ite_true] at g
  obtain ⟨sh,ce,jj,ct,all,l,u⟩:=g
  have a0:=PackingLine.fuel h ct
  have ends:=PackingLine.ends lo hi h
  have absM : |PackingLine.mid lo hi| ≤ (2:ℤ)^(4*b)+j :=abs_le.mpr ⟨(abs_le.mp l).1.trans ends.1,ends.2.trans (abs_le.mp u).2⟩
  have good (x : Fin 1→ℤ) (hx : zCast x∈preimage F.columns F.origin Q) :=
    PackingLine.keep a x lo hi (Finset.mem_Icc.mpr (all x hx 0)) nz (by
      have hit:=sep (zCast x) hx
      rw [PackingExecution.castPoint] at hit
      convert! hit using 1 <;> first | rfl | (congr 2 <;> ext i <;> simp [Cast.realVector,zCast]))
  have clock : 4*b+2-(j+1)=4*b+2-j-1 :=by omega
  refine ⟨p,q,nb,bb,eq,fs,?_⟩
  dsimp only [ite_true]
  refine ⟨sh,ce,by omega,?_,?_,?_,?_⟩
  · rw [clock];by_cases s : 0<a 0 <;> simp [lower,upper,s,a0.2.1,a0.2.2]
  · intro x hx i;have t:=good x hx;have eqi : i=0 :=Subsingleton.elim _ _
    subst i;by_cases s : 0<a 0
    · rw [if_pos s] at t;simpa [lower,upper,s] using Finset.mem_Icc.mp t
    · rw [if_neg s] at t;simpa [lower,upper,s] using Finset.mem_Icc.mp t
  · by_cases s : 0<a 0 <;> simp [lower,s] <;> push_cast
    · linarith only [l]
    · have e:=abs_add_le (PackingLine.mid lo hi) (1:ℤ);norm_num at e;omega
  · by_cases s : 0<a 0 <;> simp [upper,s] <;> push_cast
    · have e:=abs_sub (PackingLine.mid lo hi) (1:ℤ);norm_num at e;omega
    · linarith only [u]
theorem step {N b0 b j : ℕ} (F : Frame N 1) (A : MatQ 1) (c : Fin 1→ℚ) (lo hi : ℤ) (Q : Set (Fin N→ℝ))
    (r : Result) (u : Fin N→ℚ) (rest : List Bool)
    (valid : Valid b0 Q (⟨1,b,j,F,A,c,lo,hi⟩ : Task N))
    (cuts : ∀x∈preimage F.columns F.origin Q,Cast.realVector (PackingLocalCut.integralNormal (projected F.columns u)) ⬝ᵥ
      (x-Cast.realVector (liftVec (fun _ : Fin 1=>PackingLine.mid lo hi)))<0) :
    let t : Task N:=⟨1,b,j,F,A,c,lo,hi⟩
    Reduction b0 Q t (replace ((encoded t,r),false::(encVec u++rest))) :=by
  let t : Task N:=⟨1,b,j,F,A,c,lo,hi⟩
  let a:=PackingLocalCut.integralNormal (projected F.columns u)
  let s:=((encoded t,r),false::(encVec u++rest))
  have proj : pulled s=PackingNativeMatrices.vec a :=pulledExact t r u rest
  have l1 : line s.1.1=true :=rfl
  have iv : s.1.1.2.2.2=(word lo,word hi) :=rfl
  change Reduction b0 Q t (replace s)
  rw [replace,if_pos l1,iv]
  by_cases closed : hi<lo
  · rw [if_pos ((PackingLine.closedExact lo hi).2 closed)]
    apply PackingExecution.empty valid
    rintro ⟨x,hx⟩
    have g:=valid.2.2.2.2.2.2;dsimp only [ite_true] at g
    have at0:=g.2.2.2.2.1 x hx 0;omega
  · have openIv : PackingLine.closed (word lo,word hi)≠true :=fun f=>closed ((PackingLine.closedExact lo hi).1 f)
    rw [if_neg openIv,proj]
    by_cases nz : a≠0
    · rw [if_pos ((PackingLocalCut.nonzeroExact a).2 nz)]
      let yes:=decide (0<a 0)
      let next : Task N:=⟨1,b,j+1,F,A,c,lower yes lo hi,upper yes lo hi⟩
      have sign : intervalFlag (PackingNativeMatrices.vec a)=yes :=by
        change rawLess (wzero,(List.ofFn (fun i=>word (a i))).headD wzero)=yes
        rw [show (List.ofFn (fun i=>word (a i))).headD wzero=word (a 0) by simp [List.ofFn_succ]]
        exact reprLT (reprWord 0) (reprWord (a 0))
      have eq : lineNode s=encoded next :=by
        unfold lineNode;rw [proj,sign,iv,PackingLine.splitExact]
        by_cases h : 0<a 0 <;> simp [next,yes,h,lower,upper,advance,encoded,make,t,s]
      rw [eq];apply one valid (preserved F A c lo hi Q valid (by omega) a nz cuts) Iff.rfl rfl rfl
    · rw [if_neg (fun f=>nz ((PackingLocalCut.nonzeroExact a).1 f))]
      exact PackingExecution.empty valid (zeroImpossible t Q _ u cuts (not_ne_iff.mp (fun h=>nz ((nzNormal _).2 h))))
end PackingLineTransition
end
end

section
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingNativeInverse PackingStoredShape PackingNativeMatrices PackingActions PackingExecution
open EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidPrecision EllipsoidIteration
noncomputable section
namespace PackingWideCut
set_option maxHeartbeats 700000
theorem step {N n b0 b j : ℕ} (hn : 2≤n) (F : Frame N n) (A : MatQ n) (c : Fin n→ℚ) (lo hi : ℤ) (Q : Set (Fin N→ℝ))
    (r : Result) (u : Fin N→ℚ) (rest : List Bool) (p : Fin n→ℤ)
    (valid : Valid b0 Q (⟨n,b,j,F,A,c,lo,hi⟩ : Task N))
    (neg : r.1.1=false) (loc : localPoint (encoded (⟨n,b,j,F,A,c,lo,hi⟩ : Task N),r)=PackingNativeMatrices.vec (liftVec p))
    (near : (Cast.realVector c-zCast p) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (Cast.realVector c-zCast p)) ≤ (stepAccuracy n:ℝ)^2)
    (det : 1≤Real.sqrt (realShape A).det)
    (cuts : ∀x∈preimage F.columns F.origin Q,Cast.realVector (PackingLocalCut.integralNormal (projected F.columns u)) ⬝ᵥ
      (x-Cast.realVector (liftVec p))<0) :
    let t : Task N:=⟨n,b,j,F,A,c,lo,hi⟩
    Reduction b0 Q t (replace ((encoded t,r),false::(encVec u++rest))) :=by
  let t : Task N:=⟨n,b,j,F,A,c,lo,hi⟩
  let s:=((encoded t,r),false::(encVec u++rest))
  let a:=PackingLocalCut.integralNormal (projected F.columns u)
  have proj : pulled s=PackingNativeMatrices.vec a :=pulledExact t r u rest
  have flag : line s.1.1≠true :=by change decide (n=1)≠true;simp [show n≠1 by omega]
  change Reduction b0 Q t (replace s)
  rw [replace,if_neg flag,show s.1.2.1.1=false from neg,if_neg (by decide : false≠true),proj]
  by_cases zn : projected F.columns u=0
  · have z : ¬a≠0 :=fun f=>((nzNormal _).1 f) zn
    rw [if_neg (fun h=>z ((PackingLocalCut.nonzeroExact a).1 h))]
    exact PackingExecution.empty valid (zeroImpossible t Q p u cuts zn)
  · have nz : a≠0 :=(nzNormal _).2 zn
    rw [if_pos ((PackingLocalCut.nonzeroExact a).2 nz)]
    obtain ⟨k,cap,nb,bb,d,fs,g⟩:=valid
    change (if n=1 then _ else _) at g
    rw [if_neg (by omega : n≠1)] at g
    obtain ⟨st,clock,vol,kept,elo,ehi⟩:=g
    let M:=((1+stepAccuracy n)^2) • A
    let D:=gridDenominator (2*j+2) (2*n+4) n
    let S:=roundedStepShape n M a D (stepAccuracy n)
    let w:=roundedCenter n M a (liftVec p) D
    let next : Task N:=⟨n,b,j+1,F,S,w,lo,hi⟩
    have actual : cutNode s=encoded next :=by
      unfold cutNode;rw [proj,show localPoint s.1=_ from loc]
      change advance (encoded t,PackingNodeUpdate.update ((n,j),rectangle A,PackingNativeMatrices.vec a,PackingNativeMatrices.vec (liftVec p)),_)=encoded next
      rw [PackingNodeUpdate.exactUpdate hn j A a (liftVec p) st.pd nz]
      rfl
    rw [actual]
    have new:=storedNext hn A c (liftVec p) a st (PackingLocalCut.length_normal _ zn) (by rwa [PackingExecution.castPoint])
    have budget:=PackingInitialBall.advancePermitted A clock vol det
    have good : Valid b0 Q next :=by
      refine ⟨k,cap,nb,bb,d,fs,?_⟩
      change (if n=1 then _ else _)
      rw [if_neg (by omega : n≠1)]
      refine ⟨new.1,budget,?_,fun z hz=>new.2.1 _ (kept z hz) (cuts _ hz).le,elo,ehi⟩
      change Real.sqrt (realShape S).det≤PackingInitialBall.remaining n (4*b) (j+1)
      rw [PackingInitialBall.next]
      exact new.2.2.trans (mul_le_mul_of_nonneg_left vol (Real.exp_pos _).le)
    exact one ⟨k,cap,nb,bb,d,fs,by change (if n=1 then _ else _);rw [if_neg (by omega : n≠1)];exact ⟨st,clock,vol,kept,elo,ehi⟩⟩ good Iff.rfl rfl rfl
end PackingWideCut
end
end

section
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingNativeInverse PackingStoredShape PackingNativeMatrices PackingActions PackingExecution PackingNodeChoice PackingFlatMachine
open EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidIteration
noncomputable section
namespace PackingDecision
set_option maxHeartbeats 900000
theorem split {N k b j b0 : ℕ} (F : Frame N (k+1)) (A : MatQ (k+1)) (c : Fin (k+1)→ℚ) (lo hi : ℤ) (Q : Set (Fin N→ℝ))
    (h : 1≤k) (box : ∀x∈Q,∀i,|x i|≤(2:ℝ)^b0) (valid : Valid b0 Q (⟨k+1,b,j,F,A,c,lo,hi⟩ : Task N))
    (U V : ZMat (k+1)) (uv : U*V=1) (vu : V*U=1)
    (aU : Height (PackingPhysicalBranch.levelBudget (k+1) (height (4*b) j (k+1))) (lift U))
    (aV : Height (PackingPhysicalBranch.levelBudget (k+1) (height (4*b) j (k+1))) (lift V))
    (loc : ∀ z : Fin (k+1)→ℤ,inside A c (zCast (U *ᵥ z)) →
      z (Fin.last k)∈Icc (⌊coordinate V c (Fin.last k)⌋-(width (k+1):ℤ)) (⌊coordinate V c (Fin.last k)⌋+(width (k+1):ℤ))) (ans : List Bool) :
    let t : Task N:=⟨k+1,b,j,F,A,c,lo,hi⟩
    Reduction b0 Q t (replace ((encoded t,response true U V c),ans)) :=by
  let t : Task N:=⟨k+1,b,j,F,A,c,lo,hi⟩
  let H:=width N
  let val:=⌊coordinate V c (Fin.last k)⌋
  let ls:=PackingSlabs.layers b F U V vu val
  have fl : line (encoded t)≠true :=by change decide (k+1=1)≠true;intro e;have q : k+1=1:=of_decide_eq_true e;omega
  have nodes : replace ((encoded t,response true U V c),ans)=ls.map encoded :=by
    rw [replace,if_neg fl];change (if true=true then _ else _)=_;rw [if_pos rfl]
    exact PackingSlabs.produced .. 
  have g:=valid.2.2.2.2.2.2
  change (if k+1=1 then _ else _) at g;rw [if_neg (by omega : k+1≠1)] at g
  have eq:=PackingSlabs.location (b:=b) (j:=j) F A c lo hi Q U V vu uv val valid.2.1 (fun z hz=>loc z (g.2.2.2.1 _ hz))
  refine ⟨ls,nodes,PackingSlabs.preserve F A c lo hi Q box h valid U V vu aU aV,eq,?_⟩
  let G:=PackingClock.fuel N b0
  let cost:=PackingClock.Wt G H k 0
  have times (xs : List ℕ) : (xs.map (fun _=>cost)).sum=xs.length*cost :=by induction xs with | nil=>simp | cons v vs ih=>simp [ih,Nat.add_mul,Nat.add_comm]
  have tot : total b0 ls=degree H*cost :=by
    change (((List.range (degree H)).map _).map (weight b0)).sum=_
    rw [List.map_map];exact (times (List.range (degree H))).trans (by rw [List.length_range])
  rw [tot];exact PackingClock.split (k:=k) (young valid)
end PackingDecision
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.RealizerBounds
open PackingPolarBits PackingFlatMachine PackingNativeMetric PackingNativeMatrices PackingBranchTape PackingFrameTape PackingJobs
open HMBinPacking
noncomputable section
namespace PackingInput
set_option maxHeartbeats 700000
theorem natLength (n : ℕ) : (en n).length=2*n.size+1 :=by
  simp [en,ExponomialAssortment.FPTAS.encodeNat,Nat.size_eq_bits_len];omega
theorem ratLength (T : ℚ) : (er T).length=2*T.num.natAbs.size+2*T.den.size+3 :=by
  simp [er,ExponomialAssortment.FPTAS.encodeRat,ExponomialAssortment.FPTAS.encodeInt,show ExponomialAssortment.FPTAS.encodeNat=en from rfl,natLength];omega
theorem rootSize (n : ℕ) (T : ℚ) (σ : ℕ) (given : n+HMBinPacking.enc T ≤ σ) :
    n ≤ rootBudget n (input n T σ) ∧ rootBudget n (input n T σ) ≤ 16*(σ+1) ∧
      (T:ℝ) ≤ (2:ℝ)^(rootBudget n (input n T σ)) :=by
  let b:=rootBudget n (input n T σ)
  have lel : (er T).length≤b :=by simp only [b,rootBudget,input,List.length_append];omega
  have szN : n.size ≤ n :=Nat.size_le.mpr Nat.lt_two_pow_self
  have szσ : σ.size ≤ σ :=Nat.size_le.mpr Nat.lt_two_pow_self
  have ns:=(natLength n);have ss:=natLength σ
  have vs:=ratLength T
  have num : T.num.natAbs.size≤b :=by change (er T).length=_ at vs;omega
  have den : T.den.size≤b :=by change (er T).length=_ at vs;omega
  have ht:=PackingLayerSize.absFits (q:=T) (b:=b) ⟨(Nat.size_le.mp num).le,(Nat.size_le.mp den).le⟩
  refine ⟨by unfold rootBudget;omega,?_,(le_abs_self _).trans ht⟩
  change n+(en n++er T++en σ).length+3≤16*(σ+1)
  simp only [List.length_append]
  change n+(er T).length≤σ at given
  change (en n).length=_ at ns;change (en σ).length=_ at ss;omega
end PackingInput
end
end

section
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingNativeInverse PackingNativeMetric PackingStoredShape PackingNativeMatrices PackingFlatMachine PackingExecution
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding
noncomputable section
namespace PackingComplexity
set_option maxHeartbeats 850000
variable {e : ℕ}
def fitsBox (I : World e) : ∀x∈I.Q,∀i,|x i| ≤ (2:ℝ)^(b0 I) :=fun x hx i=>(I.box x hx i).trans (PackingInput.rootSize I.n I.T I.σ I.large).2.2
theorem rootValid (I : World e) : Valid (b0 I) I.Q (root I) :=by
  apply newValid _ I.nn le_rfl (PackingInput.rootSize I.n I.T I.σ I.large).1 le_rfl _ (PackingLayerSize.initialBits ..) I.Q (fitsBox I)
  simp [allowance]
end PackingComplexity
end
end

section
open HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingSearch PackingDecision PackingActions PackingExecution PackingComplexity
noncomputable section
namespace IntegerSectionSearch
open Matrix Finset HMBinPacking PackingRationalMetric PackingAffineSlice PackingFrameTape PackingJobs PackingSearch
open PackingNativeInverse PackingStoredShape PackingNativeMatrices PackingActions PackingExecution PackingNodeChoice PackingFlatMachine
open EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.GLS EllipsoidRounding EllipsoidIteration
theorem step_of_spec {alg : Algorithm} {time : Ell→ℕ} {P : Polynomial ℕ} (spec : Spec alg time P)
    {N b0 : ℕ} (Q : Set (Fin N→ℝ)) (box : ∀x∈Q,∀i,|x i|≤(2:ℝ)^b0) (t : Task N) (valid : Valid b0 Q t) :
    Step b0 Q t (alg (encoded t).2.2.1) :=by
  obtain ⟨k,b,j,F,A,c,lo,hi⟩:=t
  cases k with
  | zero=>have h : 1≤0 :=valid.1;omega
  | succ k=>
    let t : Task N:=⟨k+1,b,j,F,A,c,lo,hi⟩
    have st:=stored valid
    obtain ⟨U,V,flag,uv,vu,hu,hv,val,clk,action⟩:=spec k _ A c st.pd st.shapeBits st.centerBits
    change Step b0 Q t (alg (rectangle A,PackingNativeMatrices.vec c))
    rw [val]
    cases k with
    | zero=>
      let p:=fun _ : Fin 1=>PackingLine.mid lo hi
      have pt : localPoint (encoded t,response flag U V c)=PackingNativeMatrices.vec (liftVec p) :=PackingLine.pointExact lo hi
      refine ⟨p,pt,?_⟩;intro u α v h
      exact PackingLineTransition.step F A c lo hi Q _ u _ valid (strict t Q p u α v h)
    | succ k=>
      let p:=candidate U V c
      have pt : localPoint (encoded t,response flag U V c)=PackingNativeMatrices.vec (liftVec p) :=by
        unfold localPoint;rw [if_neg (by change decide (k+1+1=1)≠true;intro e;have q : k+1+1=1:=of_decide_eq_true e;omega : line (encoded t)≠true)];rfl
      refine ⟨p,pt,?_⟩;intro u α v h
      cases flag with
      | false=>exact PackingWideCut.step (by omega) F A c lo hi Q _ u _ p valid rfl pt action.1 action.2 (strict t Q p u α v h)
      | true=>
        have ag : age t=j :=by simp [age,t]
        change Height (PackingPhysicalBranch.levelBudget _ (height (4*b) (age t) _)) (lift U) at hu
        change Height (PackingPhysicalBranch.levelBudget _ (height (4*b) (age t) _)) (lift V) at hv
        rw [ag] at hu hv
        exact split F A c lo hi Q (by omega) box valid U V uv vu hu hv action _
theorem holds : Invariants :=⟨fun _ I=>rootValid I,fun _ _ _ spec _ _ Q box t good=>step_of_spec spec Q box t good⟩
end IntegerSectionSearch
end
end

theorem solution : IntegerSectionSearch.Invariants := IntegerSectionSearch.holds
