-- Prove2me | solution 1 for ssc_tm_residue_product
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:51.79102+00:00
-- url     : https://prove2.me/submissions/91aa4cc5-a6e6-41f4-8040-0e47162157fc

import Definitions.hex_48.hex_16.Def_SscWordProductValue
import Theorems.hex_e0.hex_87.Thm_ssc_tm_residue_add_sub

open Ssc Ssc.WordCode Ssc.WordArithmetic Ssc.WordProduct

private theorem combine (x z : List Bool) (b : Bool) (len : z.length=x.length) :
    (bitsValue (nextWord x z b):ZMod (2^x.length)) =
      (bitsValue z:ZMod (2^x.length))+(bitsValue z:ZMod (2^x.length))+(if b then (bitsValue x:ZMod (2^x.length)) else 0) := by
  have plus (a b : List Bool) (la : a.length=x.length) (lb : b.length=x.length) :
      (bitsValue (addWord false a b):ZMod (2^x.length))=(bitsValue a:ZMod (2^x.length))+(bitsValue b:ZMod (2^x.length)) := by
    have h := ssc_tm_residue_add_sub false a b (la.trans lb.symm)
    dsimp only at h
    rw [←la]
    exact h
  have double := plus z z len len
  cases b with
  | false => simpa [nextWord] using double
  | true =>
    simp only [nextWord,if_true]
    rw [plus _ _ ((addLength false z z rfl).trans len) rfl,double]

private theorem digits (x y z : List Bool) (size : z.length=x.length) :
    let w := y.reverse.foldl (nextWord x) z
    w.length=x.length ∧ (bitsValue w:ZMod (2^x.length)) =
      (bitsValue z:ZMod (2^x.length))*2^y.length+(bitsValue x:ZMod (2^x.length))*(bitsValue y:ZMod (2^x.length)) := by
  dsimp only
  induction y with
  | nil => simp [bitsValue,size]
  | cons b ys ih =>
    let w := ys.reverse.foldl (nextWord x) z
    have len : w.length=x.length := ih.1
    have step := combine x w b len
    have value : (bitsValue w:ZMod (2^x.length))=_ := ih.2
    have read : bitsValue (b::ys)=(if b then 1 else 0)+2*bitsValue ys := rfl
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨nextLength x w b len,?_⟩
    rw [step,value,read,List.length_cons,pow_succ]
    cases b <;> simp <;> ring

/-- The full product is computed modulo the width of the multiplicand, using any number
of multiplier bits. Its implementation uses eleven fixed word registers. -/
theorem solution {v : ℕ} (r : Ssc.WordProduct.Layout v) (s : Store v) :
    let x := s (multiplicand r)
    let y := s (multiplier r)
    let w := (WordProduct.program r).proc.result s (acc r)
    w.length=x.length ∧ (bitsValue w:ZMod (2^x.length))=(bitsValue x:ZMod (2^x.length))*(bitsValue y:ZMod (2^x.length)) := by
  have zero (n : ℕ) : bitsValue (List.replicate n false)=0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change 0+2*bitsValue (List.replicate n false)=0
      rw [ih]
  dsimp only
  rw [WordProduct.run]
  let x := s (multiplicand r)
  let y := s (multiplier r)
  have h := digits x y (List.replicate x.length false) (by simp)
  simpa only [productWord,zero,Nat.cast_zero,zero_mul,zero_add] using h
