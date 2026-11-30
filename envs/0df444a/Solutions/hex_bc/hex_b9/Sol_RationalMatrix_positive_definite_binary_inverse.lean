-- Prove2me | solution 1 for RationalMatrix.positive_definite_binary_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T18:31:32.642332+00:00
-- url     : https://prove2.me/submissions/4015dced-6648-4baa-af90-bd90c823676d

import Mathlib.Data.Nat.Bits
import Mathlib.Tactic
import Definitions.hex_d0.hex_bb.Def_EdgeSublinearMWIS_Main_Encoding
import Mathlib.Data.Nat.Digits.Lemmas
import Definitions.hex_26.hex_75.Def_OAIThreeMachineSched02
import Theorems.hex_80.hex_aa.Thm_EdgeSublinearMWIS_Main_realizer_native_program
import Definitions.hex_ab.hex_f3.Def_EdgeSublinearMWIS_Main_WeightedExecution
import Definitions.hex_32.hex_ea.Def_EdgeSublinearMWIS_Main_WeightedReduction
import Definitions.hex_09.hex_c0.Def_LLLFactor_RedBasis_Setting
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Size
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_21.hex_05.Def_LLLFactor_Reduction_Algorithm
import Theorems.hex_2b.hex_49.Thm_LLLFactor_Reduction_gram_eq_prod_gs
import Theorems.hex_ba.hex_0c.Thm_LLLFactor_Reduction_potD_case1_lt
import Theorems.hex_7d.hex_1d.Thm_LinearOptimization_lp_vertex_extreme_bfs_equiv
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib
import Theorems.hex_79.hex_f4.Thm_LLLFactor_Reduction_step_preserves_basis
import Theorems.hex_69.hex_d8.Thm_LLLFactor_Reduction_case2_count_le
import Definitions.hex_bd.hex_4c.Def_EdgeSublinearMWIS_Main_Ellipsoid
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Definitions.hex_37.hex_1d.Def_EdgeSublinearMWIS_Main_RationalEllipsoids
import Definitions.hex_f4.hex_9b.Def_EdgeSublinearMWIS_Main_BinaryOracleImplementation
import Theorems.hex_b4.hex_d7.Thm_EdgeSublinearMWIS_Main_integer_lll_bit_clock
import Theorems.hex_39.hex_df.Thm_EdgeSublinearMWIS_Main_binary_oracle_prefix_invariant
import Theorems.hex_8e.hex_2e.Thm_EdgeSublinearMWIS_Main_rounded_ellipsoid_estimates

/-! Used for bounded integer feasibility. Arithmetic and binary LLL infrastructure adapted from the Apache-2.0 Prove2Me proofs of EdgeSublinearMWIS.Main.integer_lll_bit_clock and EdgeSublinearMWIS.Main.rounded_ellipsoid_estimates. -/

section
section
open Matrix EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.GLS
open Cast EllipsoidRounding EllipsoidSequence EllipsoidStateSize
namespace EdgeSublinearMWIS.Main.GLS.EllipsoidSequence
theorem shapes_invariant (n : ℕ) (hn : 2 ≤ n) (a : ℕ → Fin n → ℚ)
    (ha : ∀ k, 1 ≤ realVector (a k) ⬝ᵥ realVector (a k)) (k : ℕ) :
    (realShape (shapes n a k)).PosDef ∧
    ∀ x : Fin n → ℝ,
      ((2 : ℝ) ^ (2 * k))⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (realShape (shapes n a k) *ᵥ x) ∧
        x ⬝ᵥ (realShape (shapes n a k) *ᵥ x) ≤ (4 : ℝ) ^ k * (x ⬝ᵥ x) :=
  (EdgeSublinearMWIS.Main.rounded_ellipsoid_estimates n hn a ha).conditioned k
end EdgeSublinearMWIS.Main.GLS.EllipsoidSequence

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidSequence
theorem preserves_points_up_to (n : ℕ) (hn : 2 ≤ n) (a : ℕ → Fin n → ℚ)
    (ha : ∀ k, 1 ≤ realVector (a k) ⬝ᵥ realVector (a k)) (c₀ : Fin n → ℚ)
    (x : Fin n → ℝ) (hx : (x - realVector c₀) ⬝ᵥ (x - realVector c₀) ≤ 1)
    (k : ℕ)
    (hcut : ∀ j < k, realVector (a j) ⬝ᵥ (x - realVector (centers n a c₀ j)) ≤ 0) :
    (x - realVector (centers n a c₀ k)) ⬝ᵥ
      ((realShape (shapes n a k))⁻¹ *ᵥ (x - realVector (centers n a c₀ k))) ≤ 1 :=
  (EdgeSublinearMWIS.Main.rounded_ellipsoid_estimates n hn a ha).retained c₀ x hx k hcut
end EdgeSublinearMWIS.Main.GLS.EllipsoidSequence

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidSequence
theorem shapes_below_threshold (n : ℕ) (hn : 2 ≤ n) (a : ℕ → Fin n → ℚ)
    (ha : ∀ k, 1 ≤ realVector (a k) ⬝ᵥ realVector (a k)) (B : ℕ) :
    Real.sqrt (realShape (shapes n a (thresholdSteps n B))).det <
      (((2 : ℝ) ^ B)⁻¹) ^ n :=
  (EdgeSublinearMWIS.Main.rounded_ellipsoid_estimates n hn a ha).determinant B
end EdgeSublinearMWIS.Main.GLS.EllipsoidSequence

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize
theorem centers_magnitude (n : ℕ) (hn : 2 ≤ n) (a : ℕ → Fin n → ℚ)
    (ha : ∀ k, 1 ≤ realVector (a k) ⬝ᵥ realVector (a k))
    (k : ℕ) (i : Fin n) : |(centers n a 0 k i : ℝ)| ≤ (2 : ℝ) ^ (k + 2) :=
  (EdgeSublinearMWIS.Main.rounded_ellipsoid_estimates n hn a ha).centerMagnitude k i
end EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize
theorem shapes_entry_magnitude (n : ℕ) (hn : 2 ≤ n) (a : ℕ → Fin n → ℚ)
    (ha : ∀ k, 1 ≤ realVector (a k) ⬝ᵥ realVector (a k))
    (k : ℕ) (i j : Fin n) : |(shapes n a k i j : ℝ)| ≤ (4 : ℝ) ^ k :=
  (EdgeSublinearMWIS.Main.rounded_ellipsoid_estimates n hn a ha).shapeMagnitude k i j
end EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize
theorem shapes_height (n : ℕ) (hn : 2 ≤ n) (a : ℕ → Fin n → ℚ)
     (ha : ∀ k,1 ≤ realVector (a k) ⬝ᵥ realVector (a k)) (k : ℕ) (i j : Fin n) :
     (shapes n a k i j).num.natAbs ≤ 2^stateHeight n k ∧
       (shapes n a k i j).den ≤ 2^stateHeight n k :=
  (EdgeSublinearMWIS.Main.rounded_ellipsoid_estimates n hn a ha).shapeHeight k i j
end EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize
theorem centers_height (n : ℕ) (hn : 2 ≤ n) (a : ℕ → Fin n → ℚ)
     (ha : ∀ k,1 ≤ realVector (a k) ⬝ᵥ realVector (a k)) (k : ℕ) (i : Fin n) :
     (centers n a 0 k i).num.natAbs ≤ 2^stateHeight n k ∧
       (centers n a 0 k i).den ≤ 2^stateHeight n k :=
  (EdgeSublinearMWIS.Main.rounded_ellipsoid_estimates n hn a ha).centerHeight k i
end EdgeSublinearMWIS.Main.GLS.EllipsoidStateSize

namespace EdgeSublinearMWIS.Main.RawStack
theorem admissible_prefix_sound {N : ℕ} (E : Program) (hE : ImplementsBinaryOracle E)
    (bound : Polynomial ℕ) (Orig : Finset (Fin N → Bool))
    (qs : List (Fin N → ℚ)) (cuts : List (RationalHalfspace N))
    (hadm : AdmissibleDialogue E bound N Orig qs cuts) (i : ℕ) (hi : i ≤ cuts.length) :
    CoreGeometry N Orig (oracleTranscriptState (cuts.take i)).2 ∧
      ((oracleTranscriptState (cuts.take i)).1=true → binaryHull Orig=∅) :=
  EdgeSublinearMWIS.Main.binary_oracle_prefix_invariant E hE bound Orig qs cuts hadm i hi
end EdgeSublinearMWIS.Main.RawStack

namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds EdgeSublinearMWIS.Main.LLLBounds
theorem integerLLL_polynomial_time :
    ∃ C q : ℕ,0 < C ∧ ∀ n (B : Matrix (Fin n) (Fin n) ℤ),
      LinearIndependent ℝ (embed B) →
      integerLLLRealizer.time (integerMatrixInput B) ≤ C*(volume (integerMatrixInput B)+1)^q ∧
      volume (integerLLL (integerMatrixInput B)) ≤ C*(volume (integerMatrixInput B)+1)^q :=
  EdgeSublinearMWIS.Main.integer_lll_bit_clock
end EdgeSublinearMWIS.Main.RawStack
end



-- Solutions.BinaryAdder
noncomputable section

set_option autoImplicit false
namespace EdgeSublinearMWIS.Main.BinaryAdder
open RawStack

 
 

 

 

 

 

 

 

 

 theorem word_length (A B : List Bool) : (word A B).length=A.length+B.length+1 := by
   have hh := (iter_lists (A,(B,(false,[]))) (A.length+B.length+1)).2.2
   simpa only [word,List.length_reverse,List.length_nil,Nat.zero_add] using hh

end EdgeSublinearMWIS.Main.BinaryAdder
end


-- Solutions.BinaryTrim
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


-- Solutions.BinarySubtract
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


-- Solutions.BinaryMultiply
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


-- Solutions.BinaryDivision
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


-- Solutions.EuclidBound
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


-- Solutions.BinaryGcd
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


-- Solutions.BinaryCanonical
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


-- Solutions.RealizerLinear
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


-- Solutions.AdderStepBound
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


-- Solutions.WordLengthBound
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


-- Solutions.AdderRuntime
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


-- Solutions.AdderTotalRuntime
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


-- Solutions.BinaryTrimRealizer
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


-- Solutions.TrimRuntime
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


-- Solutions.RealizerPolynomial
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


-- Solutions.BinaryArithmeticPolynomial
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


-- Solutions.PolynomialIterate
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


-- Solutions.BinarySubtractRealizer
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


-- Solutions.SubtractPolynomial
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


-- Solutions.BinaryDivisionRealizer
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


-- Solutions.FoldPrefixBound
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


-- Solutions.BitFoldEnvelope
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


-- Solutions.DivisionRuntime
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


-- Solutions.PolynomialIterateBounded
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


-- Solutions.BinaryGcdRealizer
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


-- Solutions.BinaryRational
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


-- Solutions.BinaryListCode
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


-- Solutions.SerializeRational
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


-- Solutions.WordParser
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


-- Solutions.ConstantCode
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


-- Solutions.LeadingParser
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


-- Solutions.ReadWordCode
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


-- Solutions.ReadRational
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


-- Solutions.PolynomialIterateGrowth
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


-- Solutions.PolynomialMap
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


-- Solutions.MultiplyRuntime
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


-- Solutions.MultiplyTotalRuntime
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


-- Solutions.PolynomialFoldSelect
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


-- Solutions.ListPolynomial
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


-- Solutions.PolynomialFoldBounded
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


-- Solutions.ListFlattenRepeat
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


-- Solutions.RangePolynomial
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


-- Solutions.ListAccessCode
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


-- Solutions.OwnerIndices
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


-- Solutions.FiniteArrayCode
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


-- Solutions.CoordinateArrayCode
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

namespace EdgeSublinearMWIS.Main.RawStack
 
end EdgeSublinearMWIS.Main.RawStack

namespace EdgeSublinearMWIS.Main.RawStack
 
 
end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.GenericArrayPairs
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


-- Solutions.FractionAddition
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


-- Solutions.SignedSumCode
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


-- Solutions.SignedSumMath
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


-- Solutions.SignedProductCode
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


-- Solutions.SignedNormalize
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


-- Solutions.SignedNormalizeBounds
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


-- Solutions.SignedVectorCode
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


-- Solutions.SignedVectorArithmetic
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


-- Solutions.RationalVectorSemantics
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


-- Solutions.SignedFloorCode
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


-- Solutions.SignedFloorMath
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


-- Solutions.BinaryRootStep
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


-- Solutions.SignedDyadicRound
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


-- Solutions.SignedFloorDyadic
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


-- Solutions.SignedMatrixCode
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


-- Solutions.RationalVectorAppend
noncomputable section

open scoped Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

 theorem represents_append {n : ℕ} (A : SignedVector) (v : Vec n) (hA : RepresentsVector A v)
     (s : SignedWords) (hs : 0< value s.2.2) (r : ℝ) (hr : (signedFractionValue s:ℝ)=r) :
     RepresentsVector (A++[s]) (WithLp.toLp 2 (Fin.snoc (fun i => v i) r)) := by
   obtain ⟨a,rfl,ha,hv⟩ := hA
   refine ⟨Fin.snoc a s,?_,?_,?_⟩
   · rw [List.ofFn_succ']
     simp only [Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append]
   · intro i
     refine Fin.lastCases ?_ (fun j => ?_) i
     · simpa only [Fin.snoc_last] using hs
     · simpa only [Fin.snoc_castSucc] using ha j
   · intro i
     refine Fin.lastCases ?_ (fun j => ?_) i
     · simpa only [Fin.snoc_last,WithLp.ofLp_toLp] using hr
     · simpa only [Fin.snoc_castSucc,WithLp.ofLp_toLp] using hv j

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.BorderedMatrix
noncomputable section

open scoped BigOperators Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.InverseMath

 
 theorem border_cast_cast {K : Type} [Zero K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (c : K) (i j : Fin n) :
     border A b c i.castSucc j.castSucc=A i j := by simp only [border,Fin.lastCases_castSucc,Fin.snoc_castSucc]
 theorem border_cast_last {K : Type} [Zero K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (c : K) (i : Fin n) :
     border A b c i.castSucc (Fin.last n)=b i := by simp only [border,Fin.lastCases_castSucc,Fin.snoc_last]
 theorem border_last_cast {K : Type} [Zero K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (c : K) (j : Fin n) :
     border A b c (Fin.last n) j.castSucc=b j := by simp only [border,Fin.lastCases_last,Fin.snoc_castSucc]
 theorem border_last_last {K : Type} [Zero K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (b : Fin n → K) (c : K) :
     border A b c (Fin.last n) (Fin.last n)=c := by simp only [border,Fin.lastCases_last,Fin.snoc_last]

 theorem border_mulVec {K : Type} [CommRing K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
     (b x : Fin n → K) (c t : K) :
     (border A b c) *ᵥ (Fin.snoc x t)=Fin.snoc (A *ᵥ x+t • b) (b ⬝ᵥ x+c*t) := by
   funext i
   refine Fin.lastCases ?_ (fun j => ?_) i
   · simp only [mulVec,dotProduct,Fin.sum_univ_castSucc,border_last_cast,border_last_last,
       Fin.snoc_castSucc,Fin.snoc_last]
   · simp only [mulVec,dotProduct,Fin.sum_univ_castSucc,border_cast_cast,border_cast_last,
       Fin.snoc_castSucc,Fin.snoc_last,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
     ring

 theorem border_quadratic {K : Type} [CommRing K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
     (b x : Fin n → K) (c t : K) :
     (Fin.snoc x t) ⬝ᵥ ((border A b c) *ᵥ (Fin.snoc x t))=
       x ⬝ᵥ (A *ᵥ x)+t*(x ⬝ᵥ b)+t*(b ⬝ᵥ x)+c*t^2 := by
   rw [border_mulVec]
   simp only [dotProduct,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,
     Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
   have he : (∑ i,x i*(t*b i))=t*(∑ i,x i*b i) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
   rw [he]
   ring

end EdgeSublinearMWIS.Main.InverseMath
end


-- Solutions.SignedCanonicalBounds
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

 

 theorem signedCanonical_width (s : SignedWords) (hs : SignedCanonical s)
     (hd : 0< value s.2.2) (P : ℕ)
     (hn : (signedFractionValue s).num.natAbs≤2^P)
     (hD : (signedFractionValue s).den≤2^P) : fractionWidth s.2≤ P+2 := by
   have hbits (a : ℕ) (ha : a≤2^P) : (natBits a).length≤ P+1 := by
     simp only [natBits,List.length_map]
     apply (Nat.digits_length_le_iff (by decide : 1<2) _).mpr
     exact ha.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
   have h1 := hbits _ hn
   have h2 := hbits _ hD
   have he := signedReduced_canonical s hd
   rw [hs] at he
   rw [he]
   dsimp only [fractionWidth]
   omega

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.IntegralLLLInitialBound
noncomputable section

open scoped BigOperators Classical
open Matrix LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.LLLBounds

 theorem factorial_le_two_square (i : ℕ) : i.factorial≤2^(i*i) := by
   calc
     i.factorial≤ i^i := Nat.factorial_le_pow i
     _≤(2^i)^i := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) i
     _=2^(i*i) := (pow_mul 2 i i).symm

 

 

 

end EdgeSublinearMWIS.Main.LLLBounds

namespace EdgeSublinearMWIS.Main.LLLBounds
 
end EdgeSublinearMWIS.Main.LLLBounds
end


-- Solutions.PolynomialFoldClock
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β : Type} [Coding α] [Coding β]

 theorem polynomial_fold_clock {f : α×β → β} {R : Realizer f}
     (hR : PolyBound R) (E r : ℕ) :
     ∃ D e : ℕ, 0< D ∧ ∀ (xs : List α) (b : β) (z : ℕ),
       volume (xs,b)+1≤ z →
       (∀ j,j≤ xs.length → volume ((xs.take j).foldl (fun b a => f (a,b)) b)≤ E*z^r) →
       R.fold.time (xs,b)≤ D*z^e ∧ volume (xs.foldl (fun b a => f (a,b)) b)≤ D*z^e := by
   obtain ⟨C,q,hC,hR⟩ := hR
   let F := C*(E+3)^q
   let u := (r+1)*q
   let e := u+r+2
   refine ⟨F+100*E+200,e,by dsimp [F]; positivity,?_⟩
   intro xs b z hinput hv
   have hz : 1≤ z := by omega
   have hlen : xs.length≤ z := by have hh:=length_volume xs; simp only [volume_pair] at hinput; omega
   have hxs : volume xs≤ z := by simp only [volume_pair] at hinput; omega
   have hzr : z≤ z^(r+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ r+1)
   have hrr : z^r≤ z^(r+1) := Nat.pow_le_pow_right hz (by omega)
   have hone : 1≤ z^(r+1) := one_le_pow₀ hz
   have ht (j : ℕ) (hj : j< xs.length) : R.time (xs[j],(xs.take j).foldl (fun b a => f (a,b)) b)≤ F*z^u := by
     have ha := volume_mem_le (List.getElem_mem hj)
     have hb := hv j hj.le
     have hbase : volume (xs[j],(xs.take j).foldl (fun b a => f (a,b)) b)+1≤(E+3)*z^(r+1) := by
       simp only [volume_pair]
       nlinarith
     have hh := ((hR _).1).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase q))
     simpa only [F,u,mul_pow,← pow_mul,Nat.mul_assoc] using hh
   have hh := fold_prefix_bound R xs b (F*z^u) (E*z^r) hv ht
   have hcopy : volume xs+2*(E*z^r)+1≤(2*E+2)*z^(r+1) := by nlinarith
   have hm := Nat.mul_le_mul hlen (Nat.add_le_add_left (Nat.mul_le_mul_left 20 hcopy) (F*z^u))
   have heq : z*(F*z^u+20*((2*E+2)*z^(r+1)))=
       F*z^(u+1)+(40*E+40)*z^(r+2) := by simp only [pow_succ]; ring
   rw [heq] at hm
   have hp1 : z^(u+1)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hp2 : z^(r+2)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hpr : z^r≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; omega)
   have hp : z≤ z^e := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by dsimp [e]; omega : 1≤ e)
   have htime := Nat.mul_le_mul_left F hp1
   have hcopies := Nat.mul_le_mul_left (40*E+40) hp2
   constructor
   · rw [Realizer.time_fold]
     change 2*volume (xs,b)+6+Realizer.foldTime R b xs≤(F+100*E+200)*z^e
     nlinarith only [hh,hm,htime,hcopies,hp,hinput,hz]
   · change volume (xs.foldl (fun b a => f (a,b)) b)≤ _
     have hv' := hv xs.length le_rfl
     rw [List.take_length] at hv'
     have hout := hv'.trans (Nat.mul_le_mul_left E hpr)
     exact hout.trans (Nat.mul_le_mul_right _ (show E≤ F+100*E+200 by omega))
end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.GenericListTake
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α : Type} [Coding α]

 theorem natSubtract_polynomial : PolyBound Realizer.sub := by
   refine ⟨10000000001,2,by omega,?_⟩
   rintro ⟨a,b⟩
   have ht := Realizer.time_sub_le a b
   have hbase : a+b+1≤ volume (a,b)+1 := by simp only [volume_pair,volume_nat]; omega
   have hp := Nat.pow_le_pow_left hbase 2
   constructor
   · exact ht.trans (by nlinarith)
   · simp only [volume_nat,volume_pair]
     have hs := Nat.sub_le a b
     nlinarith [Nat.one_le_pow 2 (2*a+1+(2*b+1)+1+1) (by omega)]
 
 theorem takeList_polynomial : PolyBound (takeList (α:=α)) := by
   unfold takeList
   apply polynomial_congr
   exact polynomial_comp (polynomial_comp (polynomial_pair
     (polynomial_comp (linear_polynomial linear_snd) reverse_polynomial_generic)
     (polynomial_comp (polynomial_pair (polynomial_comp (linear_polynomial linear_snd) listLength_polynomial)
       (linear_polynomial linear_fst)) natSubtract_polynomial)) dropList_polynomial) reverse_polynomial_generic

end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.MatrixBorderCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 
 
 theorem matrixColumn_polynomial : PolyBound matrixColumnRealizer := polynomial_mapEnvironment (lookupList_polynomial signedZero)
 
 
 theorem appendCoordinate_polynomial : PolyBound appendCoordinateRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial linear_fst)
     (linear_polynomial (linear_comp (linear_pair linear_snd (linear_constant ([]:SignedVector))) linear_cons))) appendList_polynomial
 
 
 theorem appendColumn_polynomial : PolyBound appendColumnRealizer :=
   polynomial_comp (arrayPairs_polynomial ([]:SignedVector) signedZero) (polynomial_mapList appendCoordinate_polynomial)
 
 
 theorem borderMatrixWords_polynomial : PolyBound borderMatrixWordsRealizer := polynomial_comp
   (polynomial_pair (polynomial_comp (linear_polynomial (linear_pair linear_fst (linear_comp linear_snd linear_fst))) appendColumn_polynomial)
     (polynomial_comp (polynomial_pair (polynomial_comp (linear_polynomial linear_snd) appendCoordinate_polynomial)
       (linear_polynomial (linear_constant ([]:SignedMatrix)))) (linear_polynomial linear_cons))) appendList_polynomial

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.SignedMatrixSemantics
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


-- Solutions.CanonicalVectorCode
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
 theorem rational_vector_word_volume {n H : ℕ} (A : SignedVector) (a : Fin n → ℚ)
     (hA : RepresentsVector A (rationalVector a)) (hcan : VectorCanonical A)
     (hsize : ∀ i,(a i).num.natAbs≤2^H ∧ (a i).den≤2^H) :
     volume A≤ n*(14*(H+2)+1)+1 := by
   obtain ⟨words,rfl,hD,hv⟩ := hA
   have hs : ∀ i,volume (words i)≤14*(H+2) := by
     intro i
     have he : signedFractionValue (words i)=a i := Rat.cast_injective (α:=ℝ) (hv i)
     have hw := signedCanonical_width (words i) (hcan _ (List.mem_ofFn.mpr ⟨i,rfl⟩)) (hD i) H
       (by simpa only [he] using (hsize i).1) (by simpa only [he] using (hsize i).2)
     exact (signedVolume_width (words i)).trans (Nat.mul_le_mul_left 14 hw)
   have hh := volume_list_le (List.ofFn words) (14*(H+2)) (by
     intro s hs'; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs'; exact hs i)
   simpa only [List.length_ofFn] using hh

 theorem rational_matrix_word_volume {n H : ℕ} (bs : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ)
     (hA : RepresentsMatrix bs A) (hcan : ∀ row∈bs,VectorCanonical row)
     (hsize : ∀ i j,(A i j).num.natAbs≤2^H ∧ (A i j).den≤2^H) :
     volume bs≤ n*(n*(14*(H+2)+1)+2)+1 := by
   obtain ⟨rows,rfl,hrows⟩ := hA
   have hrow (i : Fin n) : volume (rows i)≤ n*(14*(H+2)+1)+1 :=
     rational_vector_word_volume (rows i) (A i) (hrows i)
       (hcan _ (List.mem_ofFn.mpr ⟨i,rfl⟩)) (hsize i)
   have hh := volume_list_le (List.ofFn rows) (n*(14*(H+2)+1)+1) (by
     intro row hrow'; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hrow'; exact hrow i)
   simpa only [List.length_ofFn] using hh

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.MatrixInverseStepCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 
 
 
 theorem inverseOriginalRow_polynomial : PolyBound inverseOriginalRow := polynomial_comp
   (linear_polynomial (linear_pair (linear_comp linear_snd linear_fst) linear_fst)) (lookupList_polynomial ([]:SignedVector))
 
 theorem inverseOriginalPivot_polynomial : PolyBound inverseOriginalPivotRealizer := polynomial_comp
   (polynomial_pair inverseOriginalRow_polynomial (linear_polynomial linear_fst)) (lookupList_polynomial signedZero)
 
 
 theorem inverseColumn_polynomial : PolyBound inverseColumnRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial linear_fst)
     (polynomial_comp (linear_polynomial (linear_pair (linear_comp linear_snd linear_fst) linear_fst)) matrixColumn_polynomial)) takeList_polynomial
 
 
 theorem inverseZ_polynomial : PolyBound inverseZRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial (linear_comp linear_snd linear_snd)) inverseColumn_polynomial) matrixVector_polynomial
 
 
 theorem inverseSchur_polynomial : PolyBound inverseSchurRealizer := polynomial_comp
   (polynomial_pair inverseOriginalPivot_polynomial (polynomial_comp (polynomial_pair inverseColumn_polynomial inverseZ_polynomial) signedDot_polynomial)) canonicalSub_polynomial
 
 
 theorem inverseReciprocal_polynomial : PolyBound inverseReciprocalRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial (linear_constant scalarOne)) inverseSchur_polynomial) canonicalDiv_polynomial
 
 
 theorem inverseNegative_polynomial : PolyBound inverseNegativeRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial (linear_constant signedZero)) inverseReciprocal_polynomial) canonicalSub_polynomial
 
 
 theorem inverseUpperBlock_polynomial : PolyBound inverseUpperBlockRealizer := polynomial_comp
   (polynomial_pair (linear_polynomial (linear_comp linear_snd linear_snd))
     (polynomial_comp (polynomial_pair (polynomial_comp (polynomial_pair inverseZ_polynomial inverseZ_polynomial) matrixOuter_polynomial)
       inverseReciprocal_polynomial) matrixScale_polynomial)) matrixAdd_polynomial
 
 
 theorem inverseBorderVector_polynomial : PolyBound inverseBorderVectorRealizer := polynomial_comp
   (polynomial_pair inverseZ_polynomial inverseNegative_polynomial) vectorScale_polynomial
 
 
 theorem inverseNextData_polynomial : PolyBound inverseNextDataRealizer :=
   polynomial_pair inverseUpperBlock_polynomial (polynomial_pair inverseBorderVector_polynomial inverseReciprocal_polynomial)
 
 
 theorem inverseNext_polynomial : PolyBound inverseNextRealizer := polynomial_comp
   (polynomial_comp inverseNextData_polynomial borderMatrixWords_polynomial) normalizeMatrix_polynomial
 
 
 theorem inverseStep_polynomial : PolyBound inverseStepRealizer :=
   polynomial_pair (linear_polynomial (linear_comp linear_snd linear_fst)) inverseNext_polynomial

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.MatrixInverseLoopCode
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds

 
 
 theorem matrixInverseInitialize_polynomial : PolyBound matrixInverseInitializeRealizer := polynomial_pair
   (polynomial_comp listLength_polynomial range_polynomial)
   (linear_polynomial (linear_pair linear_id (linear_constant ([]:SignedMatrix))))
 
 
 
 

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.RationalVectorTake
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


-- Solutions.MatrixBorderSemantics
noncomputable section

open scoped Classical
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open EdgeSublinearMWIS.Main.RealizerBounds

 theorem represents_rational_append {n : ℕ} (A : SignedVector) (a : Fin n → ℚ)
     (hA : RepresentsVector A (rationalVector a)) (s : SignedWords) (hs : 0< value s.2.2) :
     RepresentsVector (appendCoordinate (A,s)) (rationalVector (Fin.snoc a (signedFractionValue s))) := by
   have hh := represents_append A (rationalVector a) hA s hs (signedFractionValue s:ℝ) rfl
   have he : WithLp.toLp 2 (Fin.snoc (fun i => rationalVector a i) (signedFractionValue s:ℝ))=
       rationalVector (Fin.snoc a (signedFractionValue s)) := by
     ext i
     refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [rationalVector,WithLp.ofLp_toLp,Fin.snoc_castSucc,Fin.snoc_last]
   exact he ▸ hh

 theorem matrixColumn_correct {n : ℕ} (bs : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ)
     (hA : RepresentsMatrix bs A) (j : Fin n) :
     RepresentsVector (matrixColumn (bs,j.val)) (rationalVector (fun i => A i j)) := by
   obtain ⟨rows,rfl,hrows⟩ := hA
   refine ⟨fun i => ((rows i).drop j.val).headD signedZero,?_,?_,?_⟩
   · simp only [matrixColumn,List.map_ofFn]; rfl
   · intro i; exact (represents_lookup (rows i) (rationalVector (A i)) (hrows i) j signedZero).1
   · intro i; exact (represents_lookup (rows i) (rationalVector (A i)) (hrows i) j signedZero).2

 theorem borderMatrixWords_correct {n : ℕ} (bs : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ)
     (hA : RepresentsMatrix bs A) (vs : SignedVector) (b : Fin n → ℚ)
     (hv : RepresentsVector vs (rationalVector b)) (s : SignedWords) (hs : 0< value s.2.2) :
     RepresentsMatrix (borderMatrixWords (bs,(vs,s))) (InverseMath.border A b (signedFractionValue s)) := by
   obtain ⟨rows,rfl,hrows⟩ := hA
   obtain ⟨words,hw,hD,hval⟩ := hv
   have hv' : RepresentsVector vs (rationalVector b) := ⟨words,hw,hD,hval⟩
   have hvals : ∀ i,signedFractionValue (words i)=b i := by intro i; exact Rat.cast_injective (α:=ℝ) (hval i)
   let out : Fin n → SignedVector := fun i => appendCoordinate (rows i,words i)
   let last := appendCoordinate (vs,s)
   refine ⟨Fin.snoc out last,?_,?_⟩
   · simp only [borderMatrixWords,appendColumn,Function.comp_apply]
     rw [hw,arrayPairs_ofFn,List.map_ofFn,List.ofFn_succ']
     simp only [Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append,out,last,hw,Function.comp_def]
   · intro i
     refine Fin.lastCases ?_ (fun i => ?_) i
     · have hh := represents_rational_append vs b hv' s hs
       simpa only [InverseMath.border,Fin.lastCases_last,Fin.snoc_last,last] using hh
     · have hh := represents_rational_append (rows i) (A i) (hrows i) (words i) (hD i)
       rw [hvals] at hh
       simpa only [InverseMath.border,Fin.lastCases_castSucc,Fin.snoc_castSucc,out] using hh

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.BorderedInverse
noncomputable section

open scoped BigOperators Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.InverseMath

 

 theorem inv_symmetric {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (hA : A.IsSymm) :
     A⁻¹.IsSymm := by
   have he : (A⁻¹).transpose=A⁻¹ := by rw [Matrix.transpose_nonsing_inv,hA.eq]
   exact he

 theorem sum_scale {K : Type} [CommRing K] {n : ℕ} (f z : Fin n → K) (r : K) :
     (∑ l,f l*(r*z l))=r*(∑ l,f l*z l) := by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro l hl
   ring
 theorem sum_rank {K : Type} [CommRing K] {n : ℕ} (f w z : Fin n → K) (r v : K) :
     (∑ l,f l*(w l+r*(z l*v)))=(∑ l,f l*w l)+(r*v)*(∑ l,f l*z l) := by
   calc
     _=∑ l,(f l*w l+(r*v)*(f l*z l)) := by apply Finset.sum_congr rfl; intro l hl; ring
     _=_ := by rw [Finset.sum_add_distrib,←Finset.mul_sum]

 theorem borderInv_mul {K : Type} [Field K] {n : ℕ}
     (A B : Matrix (Fin n) (Fin n) K) (b z : Fin n → K) (c t : K)
     (hAB : A*B=1) (hAz : A *ᵥ z=b) (hBz : ∀ j,∑ i,b i*B i j=z j)
     (ht : t=c-b ⬝ᵥ z) (ht0 : t≠0) :
     border A b c*borderInv B z t=1 := by
   have hentry (i j : Fin n) : ∑ l,A i l*B l j=if i=j then 1 else 0 := by
     have he := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) hAB
     simpa only [Matrix.mul_apply,Matrix.one_apply] using he
   have haz (i : Fin n) : ∑ l,A i l*z l=b i := congrFun hAz i
   have hts : c-(∑ i,b i*z i)=t := ht.symm
   have htz : t⁻¹*t=1 := inv_mul_cancel₀ ht0
   ext i j
   refine Fin.lastCases ?_ (fun i => ?_) i
   · refine Fin.lastCases ?_ (fun j => ?_) j
     · simp only [Matrix.mul_apply,Fin.sum_univ_castSucc,borderInv,border_last_cast,border_cast_last,
         border_last_last,Pi.smul_apply,smul_eq_mul,Matrix.one_apply,if_true]
       have he : (∑ l,b l*(-t⁻¹*z l))+c*t⁻¹=t⁻¹*(c-∑ l,b l*z l) := by
         rw [sum_scale]
         ring
       rw [he,hts,htz]
     · have hne : Fin.last n≠j.castSucc := (Fin.castSucc_ne_last j).symm
       simp only [Matrix.mul_apply,Fin.sum_univ_castSucc,borderInv,border_last_cast,border_cast_cast,
         border_last_last,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
         Matrix.one_apply,if_neg hne]
       have he : (∑ l,b l*(B l j+t⁻¹*(z l*z j)))+c*(-t⁻¹*z j)=
           (∑ l,b l*B l j)+t⁻¹*z j*(∑ l,b l*z l-c) := by
         rw [sum_rank]
         ring
       rw [he,hBz]
       have hs : (∑ l,b l*z l)-c= -t := by rw [ht]; simp only [dotProduct]; ring
       rw [hs]
       calc
         _=z j-(t⁻¹*t)*z j := by ring
         _=0 := by rw [htz]; ring
   · refine Fin.lastCases ?_ (fun j => ?_) j
     · simp only [Matrix.mul_apply,Fin.sum_univ_castSucc,borderInv,border_cast_cast,border_cast_last,
         border_last_last,Pi.smul_apply,smul_eq_mul,Matrix.one_apply,Fin.castSucc_ne_last,if_false]
       have he : (∑ l,A i l*(-t⁻¹*z l))+b i*t⁻¹=t⁻¹*(-(∑ l,A i l*z l)+b i) := by
         rw [sum_scale]
         ring
       rw [he,haz]
       ring
     · simp only [Matrix.mul_apply,Fin.sum_univ_castSucc,borderInv,border_cast_cast,border_cast_last,
         border_last_cast,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
         Matrix.one_apply,Fin.castSucc_inj]
       have he : (∑ l,A i l*(B l j+t⁻¹*(z l*z j)))+b i*(-t⁻¹*z j)=
           (∑ l,A i l*B l j)+t⁻¹*z j*((∑ l,A i l*z l)-b i) := by
         rw [sum_rank]
         ring
       rw [he,hentry,haz]
       ring

 theorem border_inverse {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
     (hA : IsUnit A.det) (hsym : A.IsSymm) (b : Fin n → K) (c : K)
     (ht : c-b ⬝ᵥ (A⁻¹ *ᵥ b)≠0) :
     (border A b c)⁻¹=borderInv A⁻¹ (A⁻¹ *ᵥ b) (c-b ⬝ᵥ (A⁻¹ *ᵥ b)) := by
   apply Matrix.inv_eq_right_inv
   apply borderInv_mul A A⁻¹ b (A⁻¹ *ᵥ b) c _ (Matrix.mul_nonsing_inv A hA)
   · rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A hA,Matrix.one_mulVec]
   · intro j
     simp only [Matrix.mulVec,dotProduct]
     apply Finset.sum_congr rfl
     intro i hi
     rw [(inv_symmetric A hsym).apply i j]
     ring
   · rfl
   · exact ht

end EdgeSublinearMWIS.Main.InverseMath
end


-- Solutions.BorderedPositive
noncomputable section

open scoped BigOperators Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.InverseMath

 theorem border_principal_positive {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (c : ℝ)
     (hM : (border A b c).PosDef) : A.PosDef := by
   have hp := hM.submatrix (Fin.castSucc_injective n)
   have he : (border A b c).submatrix Fin.castSucc Fin.castSucc=A := by
     ext i j
     exact border_cast_cast A b c i j
   rwa [he] at hp

 theorem border_schur_positive {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (c : ℝ)
     (hM : (border A b c).PosDef) : 0< c-b ⬝ᵥ (A⁻¹ *ᵥ b) := by
   have hp := border_principal_positive A b c hM
   have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hp.det_pos)
   let z := A⁻¹ *ᵥ b
   have hz : A *ᵥ z=b := by dsimp only [z]; rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A hunit,Matrix.one_mulVec]
   let x : Fin (n+1) → ℝ := Fin.snoc (-z) 1
   have hx : x≠0 := by
     intro he
     have hl := congrFun he (Fin.last n)
     simp only [x,Fin.snoc_last,Pi.zero_apply,one_ne_zero] at hl
   have hpos := hM.dotProduct_mulVec_pos hx
   simp only [star_trivial] at hpos
   rw [show x=Fin.snoc (-z) 1 from rfl,border_quadratic] at hpos
   simp only [Matrix.mulVec_neg,hz,neg_dotProduct,dotProduct_neg,neg_neg,one_mul,one_pow,mul_one] at hpos
   rw [dotProduct_comm z b] at hpos
   linarith

end EdgeSublinearMWIS.Main.InverseMath
end


-- Solutions.RationalMatrixCast
noncomputable section

open scoped BigOperators Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.InverseMath

 
 
 theorem castMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) : castMatrix A i j=(A i j:ℝ) := rfl
 theorem castMatrix_unit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : (castMatrix A).PosDef) : IsUnit A.det := by
   apply isUnit_iff_ne_zero.mpr
   intro hz
   have hh := hA.det_pos
   have he : (A.det:ℝ)=(castMatrix A).det := Rat.cast_det A
   rw [←he,hz,Rat.cast_zero] at hh
   exact (lt_irrefl _ hh)
 theorem castMatrix_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A.det) :
     castMatrix A⁻¹=(castMatrix A)⁻¹ := by
   let F : Matrix (Fin n) (Fin n) ℚ →+* Matrix (Fin n) (Fin n) ℝ := (Rat.castHom ℝ).mapMatrix
   have hh := congrArg F (Matrix.mul_nonsing_inv A hA)
   rw [map_mul,map_one] at hh
   exact (Matrix.inv_eq_right_inv hh).symm
 theorem castVector_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) :
     castVector (A *ᵥ b)=(castMatrix A) *ᵥ (castVector b) := by
   funext i
   simp [castVector,castMatrix,Matrix.mulVec,dotProduct]
 theorem castMatrix_border {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) (c : ℚ) :
     castMatrix (border A b c)=border (castMatrix A) (castVector b) (c:ℝ) := by
   ext i j
   refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
     simp only [castMatrix_apply,border_last_last,border_last_cast,border_cast_last,border_cast_cast,castVector]
 theorem rational_border_positive {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) (c : ℚ)
     (hM : (castMatrix (border A b c)).PosDef) :
     (castMatrix A).PosDef ∧ 0< c-b ⬝ᵥ (A⁻¹ *ᵥ b) := by
   rw [castMatrix_border] at hM
   have hP := border_principal_positive _ _ _ hM
   have hQ := border_schur_positive _ _ _ hM
   have hunit := castMatrix_unit A hP
   refine ⟨hP,?_⟩
   apply (Rat.cast_pos (K:=ℝ)).mp
   have he : ((c-b ⬝ᵥ (A⁻¹ *ᵥ b):ℚ):ℝ)=(c:ℝ)-(castVector b) ⬝ᵥ ((castMatrix A)⁻¹ *ᵥ castVector b) := by
     rw [←castMatrix_inv A hunit,←castVector_mulVec]
     simp [castVector,dotProduct]
   rw [he]
   exact hQ

end EdgeSublinearMWIS.Main.InverseMath
end


-- Solutions.PrincipalMatrix
noncomputable section

open scoped BigOperators Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.InverseMath

 
 
 theorem principal_succ {K : Type} [Zero K] {n k : ℕ} (A : Matrix (Fin n) (Fin n) K)
     (hs : A.IsSymm) (hk : k< n) :
     principal A (k+1) (by omega)=border (principal A k (by omega)) (principalColumn A hk) (A ⟨k,hk⟩ ⟨k,hk⟩) := by
   ext i j
   refine Fin.lastCases ?_ (fun i => ?_) i
   · refine Fin.lastCases ?_ (fun j => ?_) j
     · rw [border_last_last]; rfl
     · rw [border_last_cast]
       exact hs.apply _ _
   · refine Fin.lastCases ?_ (fun j => ?_) j
     · rw [border_cast_last]; rfl
     · rw [border_cast_cast]; rfl
 theorem principal_positive {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
     (hA : (castMatrix A).PosDef) (hk : k≤ n) : (castMatrix (principal A k hk)).PosDef := by
   have hh := hA.submatrix (Fin.castLE_injective hk)
   exact hh
 theorem principal_symmetric {K : Type} {n k : ℕ} (A : Matrix (Fin n) (Fin n) K)
     (hs : A.IsSymm) (hk : k≤ n) : (principal A k hk).IsSymm := by
   change (principal A k hk).transpose=principal A k hk
   ext i j
   exact hs.apply _ _
 theorem principal_border_inverse {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
     (hA : (castMatrix A).PosDef) (hs : A.IsSymm) (hk : k< n) :
     (principal A (k+1) (by omega))⁻¹=
       borderInv (principal A k (by omega))⁻¹ ((principal A k (by omega))⁻¹ *ᵥ principalColumn A hk)
         (A ⟨k,hk⟩ ⟨k,hk⟩-principalColumn A hk ⬝ᵥ ((principal A k (by omega))⁻¹ *ᵥ principalColumn A hk)) := by
   have hp := principal_positive A hA (by omega : k+1≤ n)
   rw [principal_succ A hs hk] at hp ⊢
   have hschur := rational_border_positive _ _ _ hp
   exact border_inverse _ (castMatrix_unit _ hschur.1) (principal_symmetric A hs (by omega)) _ _ (ne_of_gt hschur.2)

end EdgeSublinearMWIS.Main.InverseMath
end


-- Solutions.VectorPrefix
noncomputable section

open scoped Classical
open LLLFactor.RedBasis
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RawStack

 theorem array_lookup_ofFn {α : Type} {n : ℕ} (a : Fin n → α) (i : Fin n) (default : α) :
     ((List.ofFn a).drop i.val).headD default=a i := by
   rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_ofFn]
   simp [i.isLt]

 theorem take_ofFn_prefix {α : Type} {n k : ℕ} (hk : k≤ n) (a : Fin n → α) :
     (List.ofFn a).take k=List.ofFn (fun i : Fin k => a (Fin.castLE hk i)) := by
   apply List.ext_getElem
   · simp only [List.length_take,List.length_ofFn,Nat.min_eq_left hk]
   · intro j hj hk'
     simp only [List.getElem_take,List.getElem_ofFn,Fin.castLE_mk]

 theorem represents_take_prefix {n k : ℕ} (hk : k≤ n) (A : SignedVector) (v : Vec n)
     (hA : RepresentsVector A v) :
     RepresentsVector (A.take k) (WithLp.toLp 2 (fun i : Fin k => v (Fin.castLE hk i))) := by
   obtain ⟨a,rfl,ha,hv⟩ := hA
   refine ⟨fun i => a (Fin.castLE hk i),take_ofFn_prefix hk a,
     fun i => ha (Fin.castLE hk i),fun i => hv (Fin.castLE hk i)⟩

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.PolynomialComposedFoldClock
noncomputable section

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace EdgeSublinearMWIS.Main.RealizerBounds
open OAI.ThreeMachine.StackCompiler
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

 theorem polynomial_composed_fold_clock {pre : α → List β×γ} {step : β×γ → γ}
     {R : Realizer pre} {S : Realizer step} (hR : PolyBound R) (hS : PolyBound S) (E r : ℕ) :
     ∃ D e : ℕ,0< D ∧ ∀ (a : α) (z : ℕ),volume a+1≤ z →
       (∀ j,j≤(pre a).1.length → volume (((pre a).1.take j).foldl (fun b x => step (x,b)) (pre a).2)≤ E*z^r) →
       (R.comp S.fold).time a≤ D*z^e ∧
       volume ((pre a).1.foldl (fun b x => step (x,b)) (pre a).2)≤ D*z^e := by
   obtain ⟨C,p,hC,hR⟩ := hR
   obtain ⟨F,q,hF,hfold⟩ := polynomial_fold_clock hS E r
   let K := F*(C+1)^q
   let e := (p+1)*(q+1)+1
   refine ⟨K+20*C+20,e,by dsimp [K]; positivity,?_⟩
   intro a z hin hv
   have hz : 1≤ z := by omega
   have hp := (hR a).1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hin p))
   have hvol := (hR a).2.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hin p))
   let W := (C+1)*z^(p+1)
   have hpow : z^p≤ z^(p+1) := Nat.pow_le_pow_right hz (by omega)
   have hone : 1≤ z^(p+1) := one_le_pow₀ hz
   have hzw : z≤ W := by
     have hh : z≤ z^(p+1) := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤ p+1)
     dsimp [W]
     nlinarith
   have hinput : volume (pre a)+1≤ W := by dsimp [W]; nlinarith
   have hv' : ∀ j,j≤(pre a).1.length → volume (((pre a).1.take j).foldl (fun b x => step (x,b)) (pre a).2)≤ E*W^r := by
     intro j hj
     exact (hv j hj).trans (Nat.mul_le_mul_left E (Nat.pow_le_pow_left hzw r))
   have hf := hfold (pre a).1 (pre a).2 W hinput hv'
   have heq : F*W^q=K*z^((p+1)*q) := by dsimp [W,K]; rw [mul_pow,← pow_mul]; ring
   rw [heq] at hf
   have hlow : z^((p+1)*q)≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; nlinarith)
   have hpp : z^p≤ z^e := Nat.pow_le_pow_right hz (by dsimp [e]; nlinarith)
   have h1 : 1≤ z^e := one_le_pow₀ hz
   have hkt := Nat.mul_le_mul_left K hlow
   have hct := Nat.mul_le_mul_left (20*C+20) hpp
   constructor
   · rw [Realizer.time_comp]
     have hfoldtime : S.fold.time (pre a)≤ K*z^((p+1)*q) := hf.1
     nlinarith
   · exact hf.2.trans ((Nat.mul_le_mul_left K hlow).trans
       (Nat.mul_le_mul_right _ (show K≤ K+20*C+20 by omega)))
end EdgeSublinearMWIS.Main.RealizerBounds
end


-- Solutions.StreamParserIteration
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


-- Solutions.DiophantineLattice
noncomputable section

open scoped BigOperators Classical
open LLLFactor.RedBasis LLLFactor.Reduction
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.LLLBounds

 

 theorem approximationBasis_cast {n : ℕ} (a : Fin n → ℤ) (T U : ℤ) (i : Fin n) (j : Fin (n+1)) :
     approximationBasis a T U i.castSucc j=if i.castSucc=j then T else 0 := by
   simp only [approximationBasis,Fin.val_castSucc,dif_pos i.isLt]
 theorem approximationBasis_last {n : ℕ} (a : Fin n → ℤ) (T U : ℤ) (j : Fin n) :
     approximationBasis a T U (Fin.last n) j.castSucc=a j := by
   simp [approximationBasis,j.isLt]
 theorem approximationBasis_last_last {n : ℕ} (a : Fin n → ℤ) (T U : ℤ) :
     approximationBasis a T U (Fin.last n) (Fin.last n)=U := by
   simp [approximationBasis]
 theorem approximationBasis_det {n : ℕ} (a : Fin n → ℤ) (T U : ℤ) :
     (approximationBasis a T U).det=T^n*U := by
   rw [Matrix.det_of_isLowerTriangular]
   · rw [Fin.prod_univ_castSucc]
     simp only [approximationBasis_cast,ite_true,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
       approximationBasis_last_last]
   · intro i j hij
     have hi : i.val< n := by have hj:=j.isLt; change i.val< j.val at hij; omega
     have hne : i≠j := by intro he; subst j; exact (lt_irrefl _ hij)
     simp only [approximationBasis,dif_pos hi,if_neg hne]

 theorem embed_independent_of_det_ne_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
     (hB : B.det≠0) : LinearIndependent ℝ (embed B) := by
   have hr : (B.map (Int.castRingHom ℝ)).det≠0 := by
     have he : (B.map (Int.castRingHom ℝ)).det=(B.det:ℝ) := (Int.cast_det B).symm
     rw [he]
     exact_mod_cast hB
   have hlin := Matrix.linearIndependent_rows_of_det_ne_zero hr
   exact hlin.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
     (LinearMap.ker_eq_bot.mpr (WithLp.toLp_injective 2))

end EdgeSublinearMWIS.Main.LLLBounds
end


-- Solutions.ApproximationBasisSemantics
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

 theorem diagonal_rep {n : ℕ} (i : Fin n) (T : List Bool) (a : Fin n → ℤ) (U : ℤ) :
     RepresentsVector (approximationDiagonal (n,(i.val,unsignedIntegerWord T)))
       (embed (approximationBasis a (value T:ℤ) U) i.castSucc) := by
   let v : Vec n := WithLp.toLp 2 (fun j => if j=i then (value T:ℝ) else 0)
   have hrow : RepresentsVector ((List.range n).map (fun j => diagonalWord (j,(i.val,unsignedIntegerWord T)))) v := by
     refine ⟨fun j => if j=i then unsignedIntegerWord T else zeroSignedWord,?_,?_,?_⟩
     · rw [map_range_ofFn]
       congr 1
       funext j
       simp only [diagonalWord,Fin.ext_iff]
     · intro j
       dsimp only
       by_cases hj : j=i
       · simp only [if_pos hj]; exact unsignedInteger_den T
       · simp only [if_neg hj]; exact zeroSigned_den
     · intro j
       dsimp only [v,WithLp.ofLp_toLp]
       split_ifs <;> simp only [unsignedInteger_value,zeroSigned_value,Rat.cast_natCast,Rat.cast_zero]
   have hh := represents_append _ v hrow zeroSignedWord zeroSigned_den 0 (by rw [zeroSigned_value,Rat.cast_zero])
   have he : WithLp.toLp 2 (Fin.snoc (fun j => v j) (0:ℝ))=
       embed (approximationBasis a (value T:ℤ) U) i.castSucc := by
     ext j
     refine Fin.lastCases ?_ (fun k => ?_) j
     · simp [approximationBasis_cast,embed]
     · simp only [WithLp.ofLp_toLp,Fin.snoc_castSucc,v,embed,approximationBasis_cast,Fin.castSucc_inj]
       by_cases h : k=i
       · subst k; simp
       · simp [h,Ne.symm h]
   exact he ▸ hh

 theorem approximationWords_rep {n : ℕ} (a : Fin n → ℤ) (T U : List Bool)
     (A : Fin n → SignedWords) (hA : ∀ i,0< value (A i).2.2)
     (hval : ∀ i,(signedFractionValue (A i):ℝ)*(value T:ℝ)=(a i:ℝ)) :
     ∃ rows : Fin (n+1) → SignedVector,
       approximationWords (List.ofFn A,(T,U))=List.ofFn rows ∧
       ∀ i,RepresentsVector (rows i) (embed (approximationBasis a (value T:ℤ) (value U:ℤ)) i) := by
   let row : Fin n → SignedVector := fun i => approximationDiagonal (n,(i.val,unsignedIntegerWord T))
   let last := vectorScale (List.ofFn A,unsignedIntegerWord T)++[unsignedIntegerWord U]
   refine ⟨Fin.snoc row last,?_,?_⟩
   · simp only [approximationWords,List.length_ofFn,approximationDiagonalRows,List.ofFn_succ',
       Fin.snoc_castSucc,Fin.snoc_last,List.concat_eq_append]
     rw [map_range_ofFn]
   · intro i
     refine Fin.lastCases ?_ (fun j => ?_) i
     case refine_2.refine_2 =>
       simpa only [Fin.snoc_castSucc,row] using diagonal_rep j T a (value U:ℤ)
     let v : Vec n := WithLp.toLp 2 (fun j => (signedFractionValue (A j):ℝ))
     have hv : RepresentsVector (List.ofFn A) v := ⟨A,rfl,hA,fun _ => rfl⟩
     have hscale := represents_scale hv (unsignedIntegerWord T) (unsignedInteger_den T)
     have hh := represents_append _ _ hscale (unsignedIntegerWord U) (unsignedInteger_den U)
       (value U:ℝ) (by rw [unsignedInteger_value,Rat.cast_natCast])
     have he : WithLp.toLp 2 (Fin.snoc (fun j => ((signedFractionValue (unsignedIntegerWord T):ℝ) • v) j) (value U:ℝ))=
         embed (approximationBasis a (value T:ℤ) (value U:ℤ)) (Fin.last n) := by
       ext j
       refine Fin.lastCases ?_ (fun k => ?_) j
       · simp only [WithLp.ofLp_toLp,Fin.snoc_last,embed,approximationBasis_last_last,Int.cast_natCast]
       · simp only [WithLp.ofLp_toLp,Fin.snoc_castSucc,PiLp.smul_apply,v,smul_eq_mul,
           unsignedInteger_value,Rat.cast_natCast,embed,approximationBasis_last]
         rw [mul_comm,hval]
     simpa only [Fin.snoc_last,last] using (he ▸ hh)

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.EllipsoidScalarSemantics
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


-- Solutions.SignedMatrixRoundingSemantics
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


-- Solutions.MatrixInverseStepSemantics
noncomputable section

open scoped Classical
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open InverseMath

 theorem inverseColumn_correct {n k : ℕ} (hk : k< n) (orig inv : SignedMatrix)
     (A : Matrix (Fin n) (Fin n) ℚ) (hA : RepresentsMatrix orig A) :
     RepresentsVector (inverseColumn (k,(orig,inv))) (rationalVector (principalColumn A hk)) := by
   have hh := matrixColumn_correct orig A hA (⟨k,hk⟩:Fin n)
   have hp := represents_take_prefix (by omega : k≤ n) _ _ hh
   exact hp
 theorem inversePivot_correct {n k : ℕ} (hk : k< n) (orig : SignedMatrix)
     (A : Matrix (Fin n) (Fin n) ℚ) (hA : RepresentsMatrix orig A) :
     0< value ((((orig.drop k).headD []).drop k).headD signedZero).2.2 ∧
       signedFractionValue ((((orig.drop k).headD []).drop k).headD signedZero)=A ⟨k,hk⟩ ⟨k,hk⟩ := by
   obtain ⟨rows,rfl,hrows⟩ := hA
   have he := array_lookup_ofFn rows (⟨k,hk⟩:Fin n) ([]:SignedVector)
   dsimp only at he
   rw [he]
   have hh := represents_lookup (rows ⟨k,hk⟩) _ (hrows ⟨k,hk⟩) (⟨k,hk⟩:Fin n) signedZero
   exact ⟨hh.1,Rat.cast_injective (α:=ℝ) hh.2⟩

 theorem inverseNext_correct {n k : ℕ} (hk : k< n) (orig inv : SignedMatrix)
     (A : Matrix (Fin n) (Fin n) ℚ) (hA : RepresentsMatrix orig A)
     (B : Matrix (Fin k) (Fin k) ℚ) (hB : RepresentsMatrix inv B)
     (ht : A ⟨k,hk⟩ ⟨k,hk⟩-principalColumn A hk ⬝ᵥ (B *ᵥ principalColumn A hk)≠0) :
     RepresentsMatrix (inverseNext (k,(orig,inv)))
       (borderInv B (B *ᵥ principalColumn A hk)
         (A ⟨k,hk⟩ ⟨k,hk⟩-principalColumn A hk ⬝ᵥ (B *ᵥ principalColumn A hk))) ∧
       ∀ row∈inverseNext (k,(orig,inv)),VectorCanonical row := by
   let s := (k,(orig,inv))
   let b := principalColumn A hk
   let z := B *ᵥ b
   let t := A ⟨k,hk⟩ ⟨k,hk⟩-b ⬝ᵥ z
   have hcol := inverseColumn_correct hk orig inv A hA
   have hz := represents_matrix_vector inv B hB (inverseColumn s) b hcol
   have hpiv := inversePivot_correct hk orig A hA
   have hdot := represents_rational_dot (inverseColumn s) (inverseZ s) b z hcol hz
   have hschurD : 0< value (inverseSchur s).2.2 := canonicalSub_denpos _ _ hpiv.1 hdot.1
   have hschur : signedFractionValue (inverseSchur s)=t := by
     rw [inverseSchur,canonicalSub_value _ _ hpiv.1 hdot.1,hpiv.2,hdot.2]
   have hnum : 0< value (inverseSchur s).2.1 := signed_num_positive_of_nonzero _ (by rw [hschur]; exact ht)
   have hrecD : 0< value (inverseReciprocal s).2.2 := canonicalDiv_denpos _ _ scalarOne_den hnum
   have hrec : signedFractionValue (inverseReciprocal s)=t⁻¹ := by
     rw [inverseReciprocal,Function.comp_apply,canonicalDiv_value _ _ scalarOne_den hnum,scalarOne_value,hschur,one_div]
   have hnegD : 0< value (inverseNegative s).2.2 := canonicalSub_denpos _ _ zero_denpos hrecD
   have hneg : signedFractionValue (inverseNegative s)= -t⁻¹ := by
     rw [inverseNegative,canonicalSub_value _ _ zero_denpos hrecD,zero_value,hrec,zero_sub]
   have houter := represents_matrix_outer (inverseZ s) (inverseZ s) z z hz hz
   have hcorr := represents_matrix_scale (matrixOuter (inverseZ s,inverseZ s)) _ houter (inverseReciprocal s) hrecD
   rw [hrec] at hcorr
   have hupper := represents_matrix_add inv _ B _ hB hcorr
   have hvec := represents_rational_scale (inverseZ s) z hz (inverseNegative s) hnegD
   rw [hneg] at hvec
   have hborder := borderMatrixWords_correct (inverseUpperBlock s) _ hupper (inverseBorderVector s) _ hvec (inverseReciprocal s) hrecD
   rw [hrec] at hborder
   have hh := normalizeMatrix_rep hborder
   exact hh

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.MatrixInverseLoopSemantics
noncomputable section

open scoped Classical
open LLLFactor.RedBasis Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open InverseMath

 theorem rational_symmetric_of_positive {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
     (hA : (castMatrix A).PosDef) : A.IsSymm := by
   have hs : (castMatrix A).IsSymm := isHermitian_iff_isSymm.mp hA.isHermitian
   change A.transpose=A
   ext i j
   exact Rat.cast_injective (α:=ℝ) (hs.apply _ _)

 
 theorem inversePrefix_succ (orig : SignedMatrix) (k : ℕ) :
     inversePrefix orig (k+1)=inverseStep (k,inversePrefix orig k) := by
   simp only [inversePrefix,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
 theorem inversePrefix_correct {n : ℕ} (orig : SignedMatrix)
     (A : Matrix (Fin n) (Fin n) ℚ) (hA : RepresentsMatrix orig A)
     (hp : (castMatrix A).PosDef) (k : ℕ) (hk : k≤ n) :
     (inversePrefix orig k).1=orig ∧
       RepresentsMatrix (inversePrefix orig k).2 ((principal A k hk)⁻¹) ∧
       ∀ row∈(inversePrefix orig k).2,VectorCanonical row := by
   induction k with
   | zero =>
     refine ⟨rfl,?_,?_⟩
     · refine ⟨fun i : Fin 0 => i.elim0,rfl,?_⟩
       intro i
       exact i.elim0
     · intro row hrow
       cases hrow
   | succ k ih =>
     have hkn : k< n := by omega
     have hprev := ih (by omega)
     have hs := rational_symmetric_of_positive A hp
     have hpos := principal_positive A hp hk
     rw [principal_succ A hs hkn] at hpos
     have hschur := (rational_border_positive _ _ _ hpos).2
     have hnext := inverseNext_correct hkn orig (inversePrefix orig k).2 A hA
       ((principal A k (by omega))⁻¹) hprev.2.1 (ne_of_gt hschur)
     rw [←principal_border_inverse A hp hs hkn] at hnext
     have he : inversePrefix orig k=(orig,(inversePrefix orig k).2) := Prod.ext hprev.1 rfl
     rw [inversePrefix_succ,he]
     exact ⟨rfl,hnext.1,hnext.2⟩

 theorem matrixInverseWords_correct {n : ℕ} (orig : SignedMatrix)
     (A : Matrix (Fin n) (Fin n) ℚ) (hA : RepresentsMatrix orig A)
     (hp : (castMatrix A).PosDef) :
     RepresentsMatrix (matrixInverseWords orig) A⁻¹ ∧
       ∀ row∈matrixInverseWords orig,VectorCanonical row := by
   have hh := inversePrefix_correct orig A hA hp n le_rfl
   have hn : orig.length=n := by obtain ⟨rows,hr,hrows⟩ := hA; rw [hr,List.length_ofFn]
   have hfull : principal A n le_rfl=A := by ext i j; rfl
   rw [hfull] at hh
   simpa only [matrixInverseWords,Function.comp_apply,matrixInverseFold,hn,inversePrefix] using hh.2

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.GLSDeterminantBounds
noncomputable section
-- Adapted from EdouardBonnet/lax-109476, commit0a042604c7ae1ef4cd9a4c7d82eb902f313d4864.
-- Apache-2.0; original license retained in external-lp/LICENSE.

open scoped BigOperators Matrix

namespace EdgeSublinearMWIS.Main.GLS.DeterminantBounds

/-- Cancellation in an integer quotient never enlarges numerator or denominator. -/
theorem integer_ratio_num_den_bound (a b : ℤ) (hb : b ≠ 0) :
    ((a : ℚ) / b).num.natAbs ≤ a.natAbs ∧
      ((a : ℚ) / b).den ≤ b.natAbs := by
  obtain ⟨c, hn, hd⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den a (d := b) hb
  have hc : c ≠ 0 := by
    intro h
    rw [h, zero_mul] at hd
    exact hb hd
  have hcpos := Int.natAbs_pos.mpr hc
  have hna : a.natAbs = c.natAbs * ((a : ℚ) / b).num.natAbs := by
    simpa only [Int.natAbs_mul] using congrArg Int.natAbs hn
  have hda : b.natAbs = c.natAbs * ((a : ℚ) / b).den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hd
  constructor
  · rw [hna]
    exact Nat.le_mul_of_pos_left _ hcpos
  · rw [hda]
    exact Nat.le_mul_of_pos_left _ hcpos

/-- The permutation formula bounds an integer determinant by `k! H^k`. -/
theorem determinant_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (H : ℕ) (hA : ∀ i j, (A i j).natAbs ≤ H) :
    A.det.natAbs ≤ (Fintype.card ι).factorial * H ^ Fintype.card ι := by
  have hentry : ∀ i j, |A i j| ≤ (H : ℤ) := by
    intro i j
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr (hA i j))
  have hd : |A.det| ≤ ((Fintype.card ι).factorial : ℤ) * (H : ℤ) ^ Fintype.card ι := by
    rw [Matrix.det_apply']
    calc
      _ ≤ ∑ σ : Equiv.Perm ι, |(Equiv.Perm.sign σ : ℤ) * ∏ i, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ σ : Equiv.Perm ι, ∏ i, |A (σ i) i| := by
        congr 1
        funext σ
        have hs : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          exact Int.isUnit_iff_abs_eq.mp (Equiv.Perm.sign σ).isUnit
        rw [abs_mul, hs, one_mul, Finset.abs_prod]
      _ ≤ ∑ _σ : Equiv.Perm ι, ∏ _i : ι, (H : ℤ) := by
        apply Finset.sum_le_sum
        intro σ _
        exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hentry _ i)
      _ = _ := by simp [Fintype.card_perm]
  have hd' : (A.det.natAbs : ℤ) ≤
      ((Fintype.card ι).factorial * H ^ Fintype.card ι : ℕ) := by
    simpa only [Int.natCast_natAbs, Nat.cast_mul, Nat.cast_pow] using hd
  exact Int.ofNat_le.mp hd'

end EdgeSublinearMWIS.Main.GLS.DeterminantBounds
end


-- Solutions.IntegerMatrixInverseFormula
noncomputable section

open scoped BigOperators Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.InverseMath

 theorem inverse_integer_ratio {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
     (M : Matrix (Fin n) (Fin n) ℤ) (D : ℤ) (hD : D≠0) (hM : M.map (Int.cast:ℤ→ℚ)=(D:ℚ) • A)
     (hdet : M.det≠0) (i j : Fin n) : A⁻¹ i j=((D*M.adjugate i j:ℤ):ℚ)/(M.det:ℚ) := by
   let N : Matrix (Fin n) (Fin n) ℚ := M.map (Int.cast:ℤ→ℚ)
   have hdetN : N.det=(M.det:ℚ) := (Int.cast_det M).symm
   have hu : IsUnit N.det := isUnit_iff_ne_zero.mpr (by rw [hdetN]; exact_mod_cast hdet)
   have hinv : A⁻¹=(D:ℚ) • N⁻¹ := by
     apply Matrix.inv_eq_right_inv
     calc
       A*((D:ℚ) • N⁻¹)=((D:ℚ) • A)*N⁻¹ := by rw [Matrix.mul_smul,Matrix.smul_mul]
       _=N*N⁻¹ := by rw [←hM]
       _=1 := Matrix.mul_nonsing_inv N hu
   have hadj : N.adjugate=M.adjugate.map (Int.cast:ℤ→ℚ) := ((Int.castRingHom ℚ).map_adjugate M).symm
   rw [hinv,Matrix.smul_apply,smul_eq_mul,Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,
     Ring.inverse_eq_inv,hdetN,hadj]
   simp only [Matrix.map_apply,Int.cast_mul,div_eq_mul_inv]
   ring

 theorem integer_adjugate_bound {n L : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
     (hM : ∀ i j,(M i j).natAbs≤2^L) (i j : Fin n) :
     (M.adjugate i j).natAbs≤ n.factorial*(2^L)^n := by
   rw [Matrix.adjugate_apply]
   have hentry : ∀ r s,((M.updateRow j (Pi.single i 1)) r s).natAbs≤2^L := by
     intro r s
     by_cases hr : r=j
     · subst r
       simp only [Matrix.updateRow_self,Pi.single_apply]
       split_ifs
       · exact Nat.one_le_pow _ _ (by omega)
       · simp
     · simpa only [Matrix.updateRow_apply,hr,if_false] using hM r s
   simpa only [Fintype.card_fin] using GLS.DeterminantBounds.determinant_bound (M.updateRow j (Pi.single i 1)) (2^L) hentry

end EdgeSublinearMWIS.Main.InverseMath
end


-- Solutions.MatrixDenominatorBounds
noncomputable section

open scoped BigOperators Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.InverseMath

 
 theorem matrixDen_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : 0< matrixDen A :=
   Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => (A i j).den_pos))
 theorem denominator_dvd_matrixDen {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
     (A i j).den∣matrixDen A :=
   (Finset.dvd_prod_of_mem (fun j => (A i j).den) (Finset.mem_univ j)).trans
     (Finset.dvd_prod_of_mem (fun i => ∏ j,(A i j).den) (Finset.mem_univ i))
 theorem matrixDen_bound {n H : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : ∀ i j,(A i j).den≤2^H) :
     matrixDen A≤2^(n*n*H) := by
   have hinner (i : Fin n) : (∏ j,(A i j).den)≤(2^H)^n := by
     calc
       _≤∏ _j : Fin n,2^H := Finset.prod_le_prod' (fun j _ => hA i j)
       _=_ := by simp
   calc
     _≤∏ _i : Fin n,(2^H)^n := Finset.prod_le_prod' (fun i _ => hinner i)
     _=2^(n*n*H) := by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul]; congr 1; ring
 
 theorem clearedMatrix_cast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
     (clearedMatrix A).map (Int.cast:ℤ→ℚ)=(matrixDen A:ℚ) • A := by
   ext i j
   have hm : (matrixDen A/(A i j).den)*(A i j).den=matrixDen A := Nat.div_mul_cancel (denominator_dvd_matrixDen A i j)
   have hd : ((A i j).den:ℚ)≠0 := by exact_mod_cast ne_of_gt (A i j).den_pos
   have he := (A i j).num_div_den
   simp only [Matrix.map_apply,clearedMatrix,Int.cast_mul,Int.cast_natCast,Matrix.smul_apply,smul_eq_mul]
   conv_rhs => rw [←he]
   field_simp
   have hq : (matrixDen A/(A i j).den:ℕ)*( (A i j).den:ℚ)=(matrixDen A:ℚ) := by exact_mod_cast hm
   nlinarith only [congrArg (fun x : ℚ => (A i j).num*x) hq]
 theorem clearedMatrix_bound {n N H : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hn : n≤ N)
     (hA : ∀ i j,(A i j).num.natAbs≤2^H ∧ (A i j).den≤2^H) :
     ∀ i j,((clearedMatrix A) i j).natAbs≤2^((N*N+1)*H) := by
   intro i j
   have hD := matrixDen_bound A (fun i j => (hA i j).2)
   have h1 : n*n*H≤ N*N*H := Nat.mul_le_mul_right H (Nat.mul_le_mul hn hn)
   have hD' := hD.trans (Nat.pow_le_pow_right (by omega : 1≤2) h1)
   have hquot : matrixDen A/(A i j).den≤ matrixDen A := Nat.div_le_self _ _
   calc
     _=(A i j).num.natAbs*(matrixDen A/(A i j).den) := by simp only [clearedMatrix,Int.natAbs_mul,Int.natAbs_natCast]
     _≤2^H*2^(N*N*H) := Nat.mul_le_mul (hA i j).1 (hquot.trans hD')
     _=2^((N*N+1)*H) := by rw [←pow_add]; congr 1; ring
 theorem clearedMatrix_det_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A.det) :
     (clearedMatrix A).det≠0 := by
   have he : ((clearedMatrix A).det:ℚ)=(matrixDen A:ℚ)^n*A.det := by
     rw [Int.cast_det,clearedMatrix_cast,Matrix.det_smul,Fintype.card_fin]
   have hD : (matrixDen A:ℚ)≠0 := by exact_mod_cast ne_of_gt (matrixDen_pos A)
   have hne : ((clearedMatrix A).det:ℚ)≠0 := by rw [he]; exact mul_ne_zero (pow_ne_zero _ hD) (isUnit_iff_ne_zero.mp hA)
   exact_mod_cast hne

end EdgeSublinearMWIS.Main.InverseMath
end


-- Solutions.MatrixInverseHeight
noncomputable section

open scoped BigOperators Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.InverseMath

 
 theorem inverse_height_bound {n N H : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hn : n≤ N)
     (hA : ∀ i j,(A i j).num.natAbs≤2^H ∧ (A i j).den≤2^H) (hunit : IsUnit A.det) :
     ∀ i j,(A⁻¹ i j).num.natAbs≤2^(inverseHeight N H) ∧ (A⁻¹ i j).den≤2^(inverseHeight N H) := by
   intro i j
   let M := clearedMatrix A
   let D := matrixDen A
   let L := (N*N+1)*H
   let J := N*N+L*N
   have hM : ∀ i j,(M i j).natAbs≤2^L := clearedMatrix_bound A hn hA
   have hdet := clearedMatrix_det_ne A hunit
   have hDpos : 0< D := matrixDen_pos A
   have hD0 : (D:ℤ)≠0 := by exact_mod_cast ne_of_gt hDpos
   have hD : D≤2^(N*N*H) := by
     have h := matrixDen_bound A (fun i j => (hA i j).2)
     exact h.trans (Nat.pow_le_pow_right (by omega : 1≤2) (Nat.mul_le_mul_right H (Nat.mul_le_mul hn hn)))
   have hfac : n.factorial≤2^(N*N) := (LLLBounds.factorial_le_two_square n).trans
     (Nat.pow_le_pow_right (by omega : 1≤2) (Nat.mul_le_mul hn hn))
   have hpow : (2^L)^n≤2^(L*N) := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by omega : 1≤2) (Nat.mul_le_mul_left L hn)
   have hprod : n.factorial*(2^L)^n≤2^J := by
     have hh := Nat.mul_le_mul hfac hpow
     simpa only [J,pow_add] using hh
   have hadj := (integer_adjugate_bound M hM i j).trans hprod
   have hdetbd : M.det.natAbs≤2^J := by
     have hh := GLS.DeterminantBounds.determinant_bound M (2^L) hM
     simp only [Fintype.card_fin] at hh
     exact hh.trans hprod
   have hformula := inverse_integer_ratio A M (D:ℤ) hD0 (clearedMatrix_cast A) hdet i j
   have hratio := GLS.DeterminantBounds.integer_ratio_num_den_bound ((D:ℤ)*M.adjugate i j) M.det hdet
   rw [←hformula] at hratio
   have hnum : ((D:ℤ)*M.adjugate i j).natAbs≤2^(inverseHeight N H) := by
     rw [Int.natAbs_mul,Int.natAbs_natCast]
     have hh := Nat.mul_le_mul hD hadj
     simpa only [inverseHeight,J,L,pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh
   have hden : 2^J≤2^(inverseHeight N H) := Nat.pow_le_pow_right (by omega : 1≤2) (by dsimp [J,L,inverseHeight]; omega)
   exact ⟨hratio.1.trans hnum,hratio.2.trans (hdetbd.trans hden)⟩

end EdgeSublinearMWIS.Main.InverseMath
end


-- Solutions.MatrixInverseClockBounds
noncomputable section

open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds InverseMath

 theorem inverseHeight_power_bound (n H z : ℕ) (hz : 1≤ z) (hn : n≤ z) (hH : H≤ z) : inverseHeight n H≤4*z^4 := by
   have hn2 := Nat.mul_le_mul hn hn
   have hz2 : 1≤ z^2 := one_le_pow₀ hz
   have h1 := Nat.mul_le_mul hn2 hH
   have h2 : (n*n+1)*H*n≤2*z^4 := by
     have ha : n*n+1≤2*z^2 := by nlinarith
     have hb := Nat.mul_le_mul hH hn
     have hh := Nat.mul_le_mul ha hb
     have he : (n*n+1)*(H*n)=(n*n+1)*H*n := by ring
     rw [he] at hh
     nlinarith only [hh]
   have hp2 : z^2≤ z^4 := Nat.pow_le_pow_right hz (by omega)
   have hp3 : z^3≤ z^4 := Nat.pow_le_pow_right hz (by omega)
   dsimp [inverseHeight]
   nlinarith

 theorem inversePrefix_volume {n H : ℕ} (orig : SignedMatrix)
     (A : Matrix (Fin n) (Fin n) ℚ) (hA : RepresentsMatrix orig A)
     (hp : (castMatrix A).PosDef)
     (hsize : ∀ i j,(A i j).num.natAbs≤2^H ∧ (A i j).den≤2^H)
     (k : ℕ) (hk : k≤ n) :
     volume (inversePrefix orig k)≤ volume orig+(n*(n*(14*(inverseHeight n H+2)+1)+2)+1)+1 := by
   have hh := inversePrefix_correct orig A hA hp k hk
   have hprincipal := principal_positive A hp hk
   have hinv := inverse_height_bound (principal A k hk) hk
     (fun i j => hsize _ _) (castMatrix_unit _ hprincipal)
   have hvol := rational_matrix_word_volume (inversePrefix orig k).2 _ hh.2.1 hh.2.2 hinv
   have hm : k*(k*(14*(inverseHeight n H+2)+1)+2)+1≤ n*(n*(14*(inverseHeight n H+2)+1)+2)+1 := by gcongr
   have he := volume_pair_eta (inversePrefix orig k)
   rw [hh.1] at he
   omega

 theorem inversePrefix_volume_power {n H : ℕ} (orig : SignedMatrix)
     (A : Matrix (Fin n) (Fin n) ℚ) (hA : RepresentsMatrix orig A)
     (hp : (castMatrix A).PosDef)
     (hsize : ∀ i j,(A i j).num.natAbs≤2^H ∧ (A i j).den≤2^H)
     (k : ℕ) (hk : k≤ n) (z : ℕ) (hinput : volume orig+n+H+4≤ z) :
     volume (inversePrefix orig k)≤400*z^6 := by
   have hz : 1≤ z := by omega
   have hn : n≤ z := by omega
   have hH : H≤ z := by omega
   have hvol := inversePrefix_volume orig A hA hp hsize k hk
   have hJ := inverseHeight_power_bound n H z hz hn hH
   have hp4 : 1≤ z^4 := one_le_pow₀ hz
   have hbase : 14*(inverseHeight n H+2)+1≤85*z^4 := by nlinarith
   have hn2 : n*n≤ z^2 := by nlinarith [Nat.mul_le_mul hn hn]
   have hm := Nat.mul_le_mul hn2 hbase
   have hp2 : z^2≤ z^6 := Nat.pow_le_pow_right hz (by omega)
   have hp1 : z≤ z^6 := by simpa only [pow_one] using Nat.pow_le_pow_right hz (by omega : 1≤6)
   have he : z^2*(85*z^4)=85*z^6 := by ring
   rw [he] at hm
   have h0 : 1≤ z^6 := one_le_pow₀ hz
   nlinarith

end EdgeSublinearMWIS.Main.RawStack
end


-- Solutions.MatrixInverseClock
noncomputable section

open scoped Classical
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
namespace EdgeSublinearMWIS.Main.RawStack
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main.RealizerBounds InverseMath

 theorem matrixInverseFold_polynomial_time :
     ∃ C q : ℕ,0< C ∧ ∀ n H (orig : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ),
       RepresentsMatrix orig A → (castMatrix A).PosDef →
       (∀ i j,(A i j).num.natAbs≤2^H ∧ (A i j).den≤2^H) →
       matrixInverseFoldRealizer.time orig≤ C*(volume orig+n+H+4)^q ∧
       volume (matrixInverseFold orig)≤ C*(volume orig+n+H+4)^q := by
   obtain ⟨C,q,hC,hfold⟩ := polynomial_composed_fold_clock matrixInverseInitialize_polynomial inverseStep_polynomial 400 6
   refine ⟨C,q,hC,?_⟩
   intro n H orig A hA hp hsize
   have hn : orig.length=n := by obtain ⟨rows,hr,hrows⟩ := hA; rw [hr,List.length_ofFn]
   let z := volume orig+n+H+4
   have hz : volume orig+1≤ z := by dsimp [z]; omega
   have hpref : ∀ j,j≤(matrixInverseInitialize orig).1.length →
       volume (((matrixInverseInitialize orig).1.take j).foldl (fun state i => inverseStep (i,state)) (matrixInverseInitialize orig).2)≤400*z^6 := by
     intro j hj
     change j≤(List.range orig.length).length at hj
     simp only [List.length_range,hn] at hj
     change volume (((List.range orig.length).take j).foldl (fun state i => inverseStep (i,state)) (orig,[]))≤ _
     rw [hn,List.take_range,Nat.min_eq_left hj]
     exact inversePrefix_volume_power orig A hA hp hsize j hj z le_rfl
   have hh := hfold orig z hz hpref
   exact hh

 theorem matrixInverseWords_polynomial_time :
     ∃ C q : ℕ,0< C ∧ ∀ n H (orig : SignedMatrix) (A : Matrix (Fin n) (Fin n) ℚ),
       RepresentsMatrix orig A → (castMatrix A).PosDef →
       (∀ i j,(A i j).num.natAbs≤2^H ∧ (A i j).den≤2^H) →
       matrixInverseWordsRealizer.time orig≤ C*(volume orig+n+H+4)^q ∧
       volume (matrixInverseWords orig)≤ C*(volume orig+n+H+4)^q := by
   obtain ⟨C,q,hC,hfold⟩ := matrixInverseFold_polynomial_time
   refine ⟨20*C+20,q+1,by positivity,?_⟩
   intro n H orig A hA hp hsize
   have hh := hfold n H orig A hA hp hsize
   let z := volume orig+n+H+4
   have hz : 1≤ z := by dsimp [z]; omega
   have hq : z^q≤ z^(q+1) := Nat.pow_le_pow_right hz (by omega)
   have h1 : 1≤ z^(q+1) := one_le_pow₀ hz
   have htime := hh.1.trans (Nat.mul_le_mul_left C hq)
   have hvol := hh.2.trans (Nat.mul_le_mul_left C hq)
   constructor
   · have he := Realizer.time_comp matrixInverseFoldRealizer (Realizer.snd : Realizer (Prod.snd : MatrixInverseState → SignedMatrix)) orig
     rw [Realizer.time_snd] at he
     have hb : matrixInverseWordsRealizer.time orig=matrixInverseFoldRealizer.time orig+volume (matrixInverseFold orig)+2+10*(volume (matrixInverseFold orig)+1) := he
     rw [hb]
     change _≤(20*C+20)*z^(q+1)
     nlinarith
   · have hv := volume_pair_eta (matrixInverseFold orig)
     have he : matrixInverseWords orig=(matrixInverseFold orig).2 := rfl
     rw [he]
     change volume (matrixInverseFold orig).2≤(20*C+20)*z^(q+1)
     nlinarith

end EdgeSublinearMWIS.Main.RawStack
end
end

section
open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.InverseMath
noncomputable section
namespace PackingInverseCertificate
theorem full :
    ∃ C e : ℕ,0 < C ∧ ∀ (n H : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (input : SignedMatrix),
      RepresentsMatrix input A → (castMatrix A).PosDef →
      (∀ i j,(A i j).num.natAbs ≤ 2^H ∧ (A i j).den ≤ 2^H) →
      matrixInverseWordsRealizer.time input ≤ C*(volume input+n+H+4)^e ∧
      volume (matrixInverseWords input) ≤ C*(volume input+n+H+4)^e ∧
      RepresentsMatrix (matrixInverseWords input) A⁻¹ ∧
      (∀ row∈matrixInverseWords input,VectorCanonical row) ∧
      ∀ i j,(A⁻¹ i j).num.natAbs ≤ 2^(n*n*H+n*n+((n*n+1)*H)*n) ∧
        (A⁻¹ i j).den ≤ 2^(n*n*H+n*n+((n*n+1)*H)*n) :=by
  obtain ⟨C,e,p,clock⟩:=matrixInverseWords_polynomial_time
  refine ⟨C,e,p,?_⟩;intro n H A input rep pd size
  have dR : (castMatrix A).det≠0 :=pd.det_pos.ne'
  have d : A.det≠0 :=by
    intro z;apply dR
    change ((Rat.castHom ℝ).mapMatrix A).det=0
    rw [←RingHom.map_det,z,map_zero]
  have ⟨time,vol⟩:=clock n H input A rep pd size
  have ⟨out,canonical⟩:=matrixInverseWords_correct input A rep pd
  exact ⟨time,vol,out,canonical,inverse_height_bound A le_rfl size (isUnit_iff_ne_zero.mpr d)⟩
end PackingInverseCertificate
end
end

open OAI.ThreeMachine.StackCompiler EdgeSublinearMWIS.Main EdgeSublinearMWIS.Main.RawStack EdgeSublinearMWIS.Main.InverseMath
theorem solution :
    ∃ C e : ℕ,0 < C ∧ ∀ (n H : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (input : SignedMatrix),
      RepresentsMatrix input A → (castMatrix A).PosDef →
      (∀ i j,(A i j).num.natAbs ≤ 2^H ∧ (A i j).den ≤ 2^H) →
      matrixInverseWordsRealizer.time input ≤ C*(volume input+n+H+4)^e ∧
      volume (matrixInverseWords input) ≤ C*(volume input+n+H+4)^e ∧
      RepresentsMatrix (matrixInverseWords input) A⁻¹ ∧
      (∀ row∈matrixInverseWords input,VectorCanonical row) ∧
      ∀ i j,(A⁻¹ i j).num.natAbs ≤ 2^(n*n*H+n*n+((n*n+1)*H)*n) ∧
        (A⁻¹ i j).den ≤ 2^(n*n*H+n*n+((n*n+1)*H)*n) := PackingInverseCertificate.full
