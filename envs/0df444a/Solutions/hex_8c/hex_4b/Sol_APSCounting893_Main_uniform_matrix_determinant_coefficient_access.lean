-- Prove2me | solution 1 for APSCounting893.Main.uniform_matrix_determinant_coefficient_access
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:33:30.788119+00:00
-- url     : https://prove2.me/submissions/2668e0d5-3840-4203-bf36-15543af23050

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring
import Theorems.hex_9b.hex_f0.Thm_APSCounting893_Main_uniform_rational_formula_evaluation
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def boundedKroneckerPower (q : Word × (ℕ × ℕ)) : ℕ := q.2.1^(min q.2.2 q.1.length)
lemma native_boundedKroneckerPower :
    ComputableTidilyInPolyTime boundedKroneckerPower (encPair encBits (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encBits (encPair encNat encNat))
  have hlen := length_bits.comp hi.fst'
  have hindex := hi.snd'.snd'
  have hlength := unary_to_binary.comp hlen
  have hclamp := ite_decide (binary_le' hindex hlength) hindex hlength
  have hclamp' : ComputableTidilyInPolyTime (fun q : Word × (ℕ × ℕ)=>min q.2.2 q.1.length)
      (encPair encBits (encPair encNat encNat)) encNat := by
    apply hclamp.of_enc_eq
    intro q
    by_cases hq : q.2.2 ≤ q.1.length
    · simp only [Function.comp_apply,hq,ite_true,min_eq_left hq]
    · simp only [Function.comp_apply,hq,ite_false,min_eq_right (by omega : q.1.length ≤ q.2.2)]
  have he := binary_to_unary_bounded hclamp' hlen (fun q=>Nat.min_le_right _ _)
  exact (binary_pow' hi.snd'.fst' he).of_enc_eq (fun _=>rfl)
lemma boundedKroneckerPower_of_le (x : Word) (B i : ℕ) (hi : i ≤ x.length) :
    boundedKroneckerPower (x,(B,i))=B^i := by simp only [boundedKroneckerPower,min_eq_left hi]
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def determinantTupleCount (n : Word → ℕ) (x : Word) : ℕ:=
  boundedKroneckerPower (x,(n x,n x))
def determinantTupleDigit (n : Word → ℕ) (x : Word) (t i : ℕ) : ℕ:=
  (t/boundedKroneckerPower (x,(n x,i)))%(n x)
lemma native_determinantTupleCount (n : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat) :
    ComputableTidilyInPolyTime (determinantTupleCount n) encBits encNat :=
  (native_boundedKroneckerPower.comp ((id' (encIn:=encBits)).prod (hn.prod hn))).of_enc_eq (fun _=>rfl)
lemma native_determinantTupleDigit (n : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat) :
    ComputableTidilyInPolyTime (fun q : Word × (ℕ × ℕ)=>determinantTupleDigit n q.1 q.2.1 q.2.2)
      (encPair encBits (encPair encNat encNat)) encNat := by
  have hi:=id' (encIn:=encPair encBits (encPair encNat encNat))
  have hN:=hn.comp hi.fst'
  have hPower:=native_boundedKroneckerPower.comp (hi.fst'.prod (hN.prod hi.snd'.snd'))
  exact (binary_mod' (binary_div' hi.snd'.fst' hPower) hN).of_enc_eq (fun _=>rfl)
lemma determinantTupleCount_correct (n : Word → ℕ) (x : Word) (hn : n x ≤ x.length) :
    determinantTupleCount n x=(n x)^(n x) := boundedKroneckerPower_of_le _ _ _ hn
lemma determinantTupleDigit_correct (n : Word → ℕ) (x : Word) (t i : ℕ) (hi : i ≤ x.length) :
    determinantTupleDigit n x t i=t/(n x)^i%(n x) := by
  unfold determinantTupleDigit
  rw [boundedKroneckerPower_of_le _ _ _ hi]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_getElem_binary {α γ : Type} (encA : α ↪ Word) (encI : γ ↪ Word)
    (list : γ → List α) (index : γ → ℕ) (fallback : α)
    (hl : ComputableTidilyInPolyTime list encI (encList encA))
    (hi : ComputableTidilyInPolyTime index encI encNat) :
    ComputableTidilyInPolyTime (fun x => (list x)[index x]?) encI (encOption encA) := by
  have hlen := unary_to_binary.comp ((length_list encA).comp hl)
  have hguard := binary_lt' hi hlen
  have hget := (optionSome encA).comp (listGetD_binary fallback hl hi)
  have hh := hguard.ite_decide hget (const (none : Option α))
  apply hh.of_enc_eq
  intro x
  by_cases h : index x < (list x).length
  · simp [h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  · simp [h,List.getElem?_eq_none (by omega : (list x).length ≤ index x)]

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev FormulaDescriptor := ℕ × (ℕ × Word)
def encFormulaDescriptor : FormulaDescriptor ↪ Word := encPair encNat (encPair encNat encBits)
def fixedDescriptorDispatch (m : ℕ) (root : FormulaDescriptor)
    (children : Fin m → List ℕ → FormulaDescriptor) (path : List ℕ) : FormulaDescriptor :=
  if path.isEmpty then root else
    ((List.ofFn (fun i=>children i path.tail))[path.headD 0]?).getD (0,(0,[]))
lemma native_fixedDescriptorDispatch (m : ℕ) (root : FormulaDescriptor)
    (children : Fin m → List ℕ → FormulaDescriptor)
    (hChildren : ∀ i,ComputableTidilyInPolyTime (children i) (encList encNat) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (fixedDescriptorDispatch m root children)
      (encList encNat) encFormulaDescriptor := by
  have hcs:=mapConst (List.finRange m) (fun i _=>(hChildren i).comp (tail (encA:=encNat)))
  have hget:=native_getElem_binary encFormulaDescriptor _ _ _ (0,(0,[])) hcs (headD (encA:=encNat) 0)
  have hval:=optionGetDWithInput hget (const (0,(0,[])))
  have hh:=(listIsEmpty (encA:=encNat)).cond (const root) hval
  exact hh.of_enc_eq (fun path=>by simp only [fixedDescriptorDispatch,List.ofFn_eq_map];rfl)
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def aggregationFormulaDescriptor (N : Word → ℕ) (tag : ℕ)
    (source : Word × ℕ → Word)
    (describe : Word × List ℕ → ℕ × (ℕ × Word)) (q : Word × List ℕ) : ℕ × (ℕ × Word) :=
  if q.2.isEmpty then (tag,(N q.1,[]))
  else if q.2.headD 0 < N q.1 then describe (source (q.1,q.2.headD 0),q.2.tail)
    else (0,(0,[]))
lemma native_aggregationFormulaDescriptor (N : Word → ℕ) (tag : ℕ)
    (source : Word × ℕ → Word)
    (describe : Word × List ℕ → ℕ × (ℕ × Word))
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hDescribe : ComputableTidilyInPolyTime describe
      (encPair encBits (encList encNat)) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (aggregationFormulaDescriptor N tag source describe)
      (encPair encBits (encList encNat)) encFormulaDescriptor := by
  have hx:=fst encBits (encList encNat)
  have hp:=snd encBits (encList encNat)
  have hn:=hN.comp hx
  have hi:=(headD (encA:=encNat) (encL:=encList encNat) 0).comp hp
  have ht:=(tail (encA:=encNat) (encL:=encList encNat)).comp hp
  have hz:=((listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp hp)
  have hRoot:=(const (encMid:=encNat) tag).prod (hn.prod (const (encMid:=encBits) ([] : Word)))
  have hChild:=hDescribe.comp ((hSource.comp (hx.prod hi)).prod ht)
  exact (hz.cond hRoot ((ite_decide (binary_lt' hi hn) hChild
    (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))))).of_enc_eq (fun _=>rfl)
lemma uniform_rational_formula_sum (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.sum (N x) (fun i=>f (source (x,i.val)))) := by
  obtain ⟨describe,hDescribe,hSpec⟩:=hF
  refine ⟨aggregationFormulaDescriptor N 5 source describe,
    (native_aggregationFormulaDescriptor N 5 source describe hN hSource hDescribe.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>
    by_cases h : j < N x
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h,hSpec]
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h]
lemma uniform_rational_formula_prod (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.prod (N x) (fun i=>f (source (x,i.val)))) := by
  obtain ⟨describe,hDescribe,hSpec⟩:=hF
  refine ⟨aggregationFormulaDescriptor N 6 source describe,
    (native_aggregationFormulaDescriptor N 6 source describe hN hSource hDescribe.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>
    by_cases h : j < N x
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h,hSpec]
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def nativeInputFormulaDescriptor (source : Word → Word) (q : Word × List ℕ) : FormulaDescriptor :=
  if q.2.isEmpty then (1,(0,source q.1)) else (0,(0,[]))
lemma uniform_native_input_formula (source : Word → Word)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    UniformRationalFormulaFamily (fun x=>.input (source x)) := by
  have hx:=fst encBits (encList encNat)
  have hp:=snd encBits (encList encNat)
  have hNil:=(listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp hp
  have hRoot:=(const (encMid:=encNat) 1).prod
    ((const (encMid:=encNat) 0).prod (hSource.comp hx))
  have hDesc:=hNil.cond hRoot (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))
  refine ⟨nativeInputFormulaDescriptor source,hDesc.computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>simp [nativeInputFormulaDescriptor,atPath,child,descriptor]
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def indexedFrameWord (p : Word × ℕ) : Word:=frame p.1++p.2.bits
lemma native_indexedFrameWord :
    ComputableTidilyInPolyTime indexedFrameWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat))
    (natBits.comp (snd encBits encNat))
def determinantLeafAddress (z : Word) : Word:=frame (dropFrame (unframe z))++dropFrame z
lemma native_determinantLeafAddress :
    ComputableTidilyInPolyTime determinantLeafAddress encBits encBits :=
  bitsAppend ((bitsFrame encBits).comp
    (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.unframe))
      ComputableTidilyInPolyTime.dropFrame
def determinantTermArity (n : Word → ℕ) (y : Word) : ℕ:=
  n (unframe y)*n (unframe y)+n (unframe y)
lemma native_determinantTermArity (n : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat) :
    ComputableTidilyInPolyTime (determinantTermArity n) encBits encNat := by
  have hN:=hn.comp ComputableTidilyInPolyTime.unframe
  exact binary_add' (binary_mul' hN hN) hN
noncomputable def determinantTermFormula (n : Word → ℕ) (y : Word) : ConstantFreeRationalFormula Word :=
  .prod (determinantTermArity n y)
    (fun q=>.input (determinantLeafAddress (indexedFrameWord (y,q.val))))
noncomputable def determinantUniformFormula (n : Word → ℕ) (x : Word) : ConstantFreeRationalFormula Word :=
  .sum (determinantTupleCount n x)
    (fun t=>determinantTermFormula n (indexedFrameWord (x,t.val)))
lemma determinant_uniform_formula (n : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat) :
    UniformRationalFormulaFamily (determinantUniformFormula n) := by
  have hLeaf:=uniform_native_input_formula determinantLeafAddress native_determinantLeafAddress
  have hTerm:=uniform_rational_formula_prod (determinantTermArity n) indexedFrameWord
    (fun z=>.input (determinantLeafAddress z)) (native_determinantTermArity n hn) native_indexedFrameWord hLeaf
  exact uniform_rational_formula_sum (determinantTupleCount n) indexedFrameWord
    (determinantTermFormula n) (native_determinantTupleCount n hn) native_indexedFrameWord hTerm
lemma determinant_uniform_formula_depth (n : Word → ℕ) (x : Word) :
    (determinantUniformFormula n x).depth ≤ 2 := by
  simp [determinantUniformFormula,determinantTermFormula,ConstantFreeRationalFormula.depth]
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma matrix_row_determinant_expansion {R : Type} [CommRing R] {n : ℕ}
    (M V : Matrix (Fin n) (Fin n) R) :
    (M*V).det=∑ a : Fin n → Fin n,
      (∏ i : Fin n,M i (a i))*(Matrix.of (fun i j : Fin n=>V (a i) j)).det := by
  classical
  have hRows : M*V=Matrix.of (fun i : Fin n=>∑ j : Fin n,M i j • V j) := by
    apply Matrix.ext
    intro i k
    simp [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [hRows]
  change Matrix.detRowAlternating.toMultilinearMap (fun i : Fin n=>∑ j : Fin n,M i j • V j)=_
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [MultilinearMap.map_smul_univ,smul_eq_mul]
  rfl
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main
lemma determinant_vandermonde_expansion {K : Type} [Field K] [CharZero K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    M.det=∑ a : Fin n → Fin n,
      ((∏ i : Fin n,∏ j ∈ Finset.Ioi i,(((a j).val : K)-(a i).val))/
        (∏ i : Fin n,∏ j ∈ Finset.Ioi i,((j.val : K)-i.val)))*
          ∏ i : Fin n,M i (a i) := by
  classical
  let v : Fin n → K:=fun i=>(i.val : K)
  let V:=Matrix.vandermonde v
  have hV : V.det≠0 := by
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j hij
    apply Fin.ext
    exact Nat.cast_injective hij
  have hRows : M.det*V.det=∑ a : Fin n → Fin n,
      (∏ i : Fin n,M i (a i))*(Matrix.vandermonde (fun i=>v (a i))).det := by
    rw [←Matrix.det_mul,matrix_row_determinant_expansion]
    rfl
  calc
    M.det=(M.det*V.det)/V.det := (mul_div_cancel_right₀ _ hV).symm
    _ = (∑ a : Fin n → Fin n,
        (∏ i : Fin n,M i (a i))*(Matrix.vandermonde (fun i=>v (a i))).det)/V.det := by rw [hRows]
    _ = ∑ a : Fin n → Fin n,
        (Matrix.vandermonde (fun i=>v (a i))).det/V.det*(∏ i : Fin n,M i (a i)) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = _ := by simp only [V,v,Matrix.det_vandermonde]
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
lemma determinant_pair_product_expansion {K : Type} [Field K] [CharZero K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    M.det=∑ a : Fin n → Fin n,
      (∏ i : Fin n,∏ j : Fin n,
        if i < j then (((a j).val : K)-(a i).val)/((j.val : K)-i.val) else 1)*
        ∏ i : Fin n,M i (a i) := by
  classical
  rw [determinant_vandermonde_expansion]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  have hRow : ∀ i : Fin n,
      (∏ j : Fin n,if i < j then (((a j).val : K)-(a i).val)/((j.val : K)-i.val) else 1)=
      ∏ j ∈ Finset.Ioi i,(((a j).val : K)-(a i).val)/((j.val : K)-i.val) := by
    intro i
    rw [←Finset.prod_filter]
    congr 1
    ext j
    simp
  simp_rw [hRow,Finset.prod_div_distrib]
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def determinantArithmeticLeaf {K : Type} [Field K] (n : ℕ)
    (M : ℕ → ℕ → K) (t q : ℕ) : K :=
  if n=0 then 1
  else if q < n*n then
    let i:=q/n
    let j:=q%n
    if i < j then
      (((t/n^j%n : ℕ) : K)-(t/n^i%n : ℕ))/((j : K)-i)
    else 1
  else
    let i:=(q-n*n)%n
    M i (t/n^i%n)
lemma determinant_tuple_code_digit {n : ℕ} (a : Fin n → Fin n) (i : Fin n) :
    (finFunctionFinEquiv a).val/n^i.val%n=(a i).val := by
  have h:=congrArg (fun f : Fin n → Fin n=>(f i).val)
    ((finFunctionFinEquiv (m:=n) (n:=n)).symm_apply_apply a)
  exact h
lemma determinantArithmeticLeaf_pair {K : Type} [Field K] {n : ℕ} (hN : 0 < n)
    (M : ℕ → ℕ → K) (a : Fin n → Fin n) (i j : Fin n) :
    determinantArithmeticLeaf n M (finFunctionFinEquiv a).val (j.val+n*i.val)=
      if i < j then (((a j).val : K)-(a i).val)/((j.val : K)-i.val) else 1 := by
  have hQ : j.val+n*i.val < n*n := by
    have hI:=i.isLt
    have hJ:=j.isLt
    nlinarith
  have hDiv : (j.val+n*i.val)/n=i.val := by
    rw [Nat.add_mul_div_left _ _ hN,Nat.div_eq_of_lt j.isLt,zero_add]
  have hMod : (j.val+n*i.val)%n=j.val := by simp [Nat.mod_eq_of_lt j.isLt]
  simp only [determinantArithmeticLeaf,ne_of_gt hN,if_false,if_pos hQ,hDiv,hMod]
  rw [determinant_tuple_code_digit a j,determinant_tuple_code_digit a i]
  rfl
lemma determinantArithmeticLeaf_entry {K : Type} [Field K] {n : ℕ} (hN : 0 < n)
    (M : ℕ → ℕ → K) (a : Fin n → Fin n) (i : Fin n) :
    determinantArithmeticLeaf n M (finFunctionFinEquiv a).val (n*n+i.val)=M i.val (a i).val := by
  have hQ : ¬n*n+i.val < n*n:=by omega
  simp only [determinantArithmeticLeaf,ne_of_gt hN,if_false,hQ,Nat.add_sub_cancel_left,
    Nat.mod_eq_of_lt i.isLt,determinant_tuple_code_digit a i]
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma determinant_indexed_expansion {K : Type} [Field K] [CharZero K] (n : ℕ)
    (M : ℕ → ℕ → K) :
    (Matrix.of (fun i j : Fin n=>M i.val j.val)).det=
      ∑ t : Fin (n^n),∏ q : Fin (n*n+n),determinantArithmeticLeaf n M t.val q.val := by
  classical
  cases n with
  | zero=>simp [determinantArithmeticLeaf]
  | succ n=>
    let N:=n+1
    rw [determinant_pair_product_expansion]
    apply Fintype.sum_equiv (finFunctionFinEquiv (m:=N) (n:=N))
    intro a
    rw [Fin.prod_univ_add (fun q : Fin (N*N+N)=>determinantArithmeticLeaf N M (finFunctionFinEquiv a).val q.val)]
    have hPairs :
        (∏ q : Fin (N*N),determinantArithmeticLeaf N M (finFunctionFinEquiv a).val q.val)=
        ∏ i : Fin N,∏ j : Fin N,
          if i < j then (((a j).val : K)-(a i).val)/((j.val : K)-i.val) else 1 := by
      rw [←(finProdFinEquiv (m:=N) (n:=N)).prod_comp
        (fun q : Fin (N*N)=>determinantArithmeticLeaf N M (finFunctionFinEquiv a).val q.val)]
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro i hi
      apply Finset.prod_congr rfl
      intro j hj
      exact determinantArithmeticLeaf_pair (by omega : 0 < N) M a i j
    simp only [Fin.val_castAdd,Fin.val_natAdd]
    rw [hPairs]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    symm
    exact determinantArithmeticLeaf_entry (by omega : 0 < N) M a i
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM ConstantFreeRationalFormula
lemma determinant_leaf_address_code (x : Word) (t q : ℕ) :
    determinantLeafAddress (indexedFrameWord (indexedFrameWord (x,t),q))=
      frame t.bits++q.bits := by
  simp [determinantLeafAddress,indexedFrameWord,unframe_frame_append,dropFrame_frame_append]
lemma determinant_uniform_formula_value
    (n : Word → ℕ) (hN : ∀ x,n x ≤ x.length)
    (M : Word → ℕ → ℕ → ℚ) (v : Word → Word → RationalPair)
    (hSpec : ∀ x t q,(v x (frame t.bits++q.bits)).value=determinantArithmeticLeaf (n x) (M x) t q)
    (x : Word) :
    (determinantUniformFormula n x).eval (fun i=>(v x i).value)=
      (Matrix.of (fun i j : Fin (n x)=>M x i.val j.val)).det := by
  classical
  have hTerm : ∀ t : ℕ,
      (determinantTermFormula n (indexedFrameWord (x,t))).eval (fun i=>(v x i).value)=
      ∏ q : Fin (n x*n x+n x),(v x (frame t.bits++q.val.bits)).value := by
    intro t
    unfold determinantTermFormula
    have hArity : determinantTermArity n (indexedFrameWord (x,t))=n x*n x+n x := by
      simp only [determinantTermArity,indexedFrameWord,unframe_frame_append]
    rw [hArity]
    simp only [ConstantFreeRationalFormula.eval,determinantLeafAddress,
      indexedFrameWord,unframe_frame_append,dropFrame_frame_append]
  simp only [determinantUniformFormula,ConstantFreeRationalFormula.eval]
  rw [determinantTupleCount_correct n x (hN x)]
  simp_rw [hTerm,hSpec x]
  exact (determinant_indexed_expansion (n x) (M x)).symm
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma uniform_matrix_determinant_access
    (n : Word → ℕ) (M : Word → ℕ → ℕ → ℚ) (v : Word → Word → RationalPair)
    (j c d : ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hN : ∀ x,n x ≤ x.length)
    (hBits : AtCHLevel j (RationalInputBitLanguage v))
    (hNum : ∀ x i,(v x i).1.natAbs.bits.length ≤ 2^polyBound c d x.length)
    (hDenHeight : ∀ x i,(v x i).2.bits.length ≤ 2^polyBound c d x.length)
    (hDen : ∀ x i,0 < (v x i).2)
    (hSpec : ∀ x t q,(v x (frame t.bits++q.bits)).value=
      determinantArithmeticLeaf (n x) (M x) t q) :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel (j+8895) (RationalOutputBitLanguage rho) ∧
      (∀ x,0 < (rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      ∀ x,(rho x).value=(Matrix.of (fun i k : Fin (n x)=>M x i.val k.val)).det := by
  obtain ⟨rho,C,E,hLevel,hPos,hHeight,hValue⟩:=uniform_rational_formula_evaluation
    (determinantUniformFormula n) v 2 j c d (determinant_uniform_formula n hn)
    (determinant_uniform_formula_depth n) hBits hNum hDenHeight hDen
  refine ⟨rho,C,E,?_,hPos,hHeight,?_⟩
  · have hArithmetic : j+17+4439*2=j+8895:=by omega
    rw [hArithmetic] at hLevel
    exact hLevel
  · intro x
    exact (hValue x).trans (determinant_uniform_formula_value n hN M v hSpec x)
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma uniform_matrix_determinant_coefficient_access_proof
    (n : Word → ℕ) (M : Word → ℕ → ℕ → ℚ) (v : Word → Word → RationalPair)
    (j c d : ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hN : ∀ x,n x ≤ x.length)
    (hBits : AtCHLevel j (RationalInputBitLanguage v))
    (hNum : ∀ x i,(v x i).1.natAbs.bits.length ≤ 2^polyBound c d x.length)
    (hDenHeight : ∀ x i,(v x i).2.bits.length ≤ 2^polyBound c d x.length)
    (hDen : ∀ x i,0 < (v x i).2)
    (hSpec : ∀ x t q,(v x (frame t.bits++q.bits)).value=
      let N:=n x
      if N=0 then 1
      else if q < N*N then
        let a:=q/N
        let b:=q%N
        if a < b then
          (((t/N^b%N : ℕ) : ℚ)-(t/N^a%N : ℕ))/((b : ℚ)-a)
        else 1
      else
        let a:=(q-N*N)%N
        M x a (t/N^a%N)) :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel (j+8895) (RationalOutputBitLanguage rho) ∧
      (∀ x,0 < (rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      ∀ x,(rho x).value=(Matrix.of (fun i k : Fin (n x)=>M x i.val k.val)).det := by
  exact uniform_matrix_determinant_access n M v j c d hn hN hBits hNum hDenHeight hDen hSpec
end APSCounting893.Main
end Component_14

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (n : Word → ℕ) (M : Word → ℕ → ℕ → ℚ) (v : Word → Word → RationalPair)
    (j c d : ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hN : ∀ x,n x ≤ x.length)
    (hBits : AtCHLevel j (RationalInputBitLanguage v))
    (hNum : ∀ x i,(v x i).1.natAbs.bits.length ≤ 2^polyBound c d x.length)
    (hDenHeight : ∀ x i,(v x i).2.bits.length ≤ 2^polyBound c d x.length)
    (hDen : ∀ x i,0<(v x i).2)
    (hSpec : ∀ x t q,(v x (frame t.bits++q.bits)).value=
      let N:=n x
      if N=0 then 1
      else if q < N*N then
        let a:=q/N
        let b:=q%N
        if a<b then
          (((t/N^b%N : ℕ) : ℚ)-(t/N^a%N : ℕ))/((b : ℚ)-a)
        else 1
      else
        let a:=(q-N*N)%N
        M x a (t/N^a%N)) :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel (j+8895) (RationalOutputBitLanguage rho) ∧
      (∀ x,0<(rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      ∀ x,(rho x).value=(Matrix.of (fun i k : Fin (n x)=>M x i.val k.val)).det := by
  exact uniform_matrix_determinant_coefficient_access_proof n M v j c d hn hN hBits hNum hDenHeight hDen hSpec
