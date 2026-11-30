-- Prove2me | solution 1 for APSCounting893.Main.finite_homotopy_product_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T03:14:08.260549+00:00
-- url     : https://prove2.me/submissions/bafbc7f5-e176-44ff-8683-0db5731a9fb3

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Theorems.hex_08.hex_29.Thm_APSCounting893_Main_uniform_rational_formula_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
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
end Component_0

section Component_1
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
end Component_1

section Component_2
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
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
lemma uniform_rational_formula_one : UniformRationalFormulaFamily (fun _ : Word=>.one) := by
  let describe : Word × List ℕ → FormulaDescriptor:=fun q=>
    if q.2.isEmpty then (2,(0,[])) else (0,(0,[]))
  have hNil:=(listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp (snd encBits (encList encNat))
  refine ⟨describe,(hNil.cond (const (encMid:=encFormulaDescriptor) (2,(0,([] : Word))))
    (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))).computableInPolyTime,?_⟩
  intro x path
  cases path <;> simp [describe,atPath,descriptor,child]
def unaryFormulaDescriptor (tag : ℕ)
    (describe : Word × List ℕ → FormulaDescriptor) (q : Word × List ℕ) : FormulaDescriptor :=
  aggregationFormulaDescriptor (fun _=>1) tag (fun p : Word × ℕ=>p.1) describe q
lemma native_unaryFormulaDescriptor (tag : ℕ) (describe : Word × List ℕ → FormulaDescriptor)
    (hDescribe : ComputableTidilyInPolyTime describe
      (encPair encBits (encList encNat)) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (unaryFormulaDescriptor tag describe)
      (encPair encBits (encList encNat)) encFormulaDescriptor :=
  native_aggregationFormulaDescriptor (fun _=>1) tag (fun p : Word × ℕ=>p.1)
    describe (const 1) (fst encBits encNat) hDescribe
lemma uniform_rational_formula_neg (f : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.neg (f x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨unaryFormulaDescriptor 3 describe,
    (native_unaryFormulaDescriptor 3 describe hd.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,descriptor]
  | cons i path=>
    by_cases hi : i=0
    · subst i
      simpa [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child] using hSpec x path
    · simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child,hi,descriptor,Nat.lt_one_iff]
lemma uniform_rational_formula_inv (f : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.inv (f x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨unaryFormulaDescriptor 4 describe,
    (native_unaryFormulaDescriptor 4 describe hd.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,descriptor]
  | cons i path=>
    by_cases hi : i=0
    · subst i
      simpa [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child] using hSpec x path
    · simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child,hi,descriptor,Nat.lt_one_iff]
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_rational_formula_native_conditional (flag : Word → Bool)
    (hFlag : ComputableTidilyInPolyTime flag encBits encBool)
    (f g : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) (hG : UniformRationalFormulaFamily g) :
    UniformRationalFormulaFamily (fun x=>if flag x then f x else g x) := by
  obtain ⟨df,hdf,hdf_spec⟩:=hF
  obtain ⟨dg,hdg,hdg_spec⟩:=hG
  refine ⟨fun q=>if flag q.1 then df q else dg q,?_,?_⟩
  · exact ((hFlag.comp (fst encBits (encList encNat))).cond hdf.tidy hdg.tidy).computableInPolyTime
  · intro x path
    by_cases h : flag x=true
    · simp only [h,ite_true,hdf_spec]
    · simp only [if_neg h,hdg_spec]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_rational_formula_precompose
    (f : Word → ConstantFreeRationalFormula Word) (g : Word → Word)
    (hF : UniformRationalFormulaFamily f) (hG : ComputableTidilyInPolyTime g encBits encBits) :
    UniformRationalFormulaFamily (fun x=>f (g x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨fun q=>describe (g q.1,q.2),?_,?_⟩
  · exact (hd.tidy.comp ((hG.comp (fst encBits (encList encNat))).prod
      (snd encBits (encList encNat)))).computableInPolyTime
  · intro x path
    exact hSpec (g x) path
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def differenceIndexWord (q : Word × ℕ) : Word:=frame q.1++q.2.bits
lemma native_differenceIndexWord :
    ComputableTidilyInPolyTime differenceIndexWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def binaryRationalBranch
    (f g : Word → ConstantFreeRationalFormula Word) (z : Word) :
    ConstantFreeRationalFormula Word :=
  if ofBits (dropFrame z)=0 then f (unframe z) else g (unframe z)
noncomputable def binaryRationalFormula (prod : Bool)
    (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    ConstantFreeRationalFormula Word :=
  if prod then .prod 2 (fun i=>binaryRationalBranch f g (differenceIndexWord (x,i.val)))
  else .sum 2 (fun i=>binaryRationalBranch f g (differenceIndexWord (x,i.val)))
lemma binary_rational_formula_uniform (prod : Bool)
    (f g : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) (hG : UniformRationalFormulaFamily g) :
    UniformRationalFormulaFamily (binaryRationalFormula prod f g) := by
  have hb:=uniform_rational_formula_native_conditional
    (fun z=>decide (ofBits (dropFrame z)=0))
    (decide_eq' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame) (const 0)) _ _
    (uniform_rational_formula_precompose _ unframe hF ComputableTidilyInPolyTime.unframe)
    (uniform_rational_formula_precompose _ unframe hG ComputableTidilyInPolyTime.unframe)
  have hb' : UniformRationalFormulaFamily (binaryRationalBranch f g) := by
    change UniformRationalFormulaFamily (fun z=>if ofBits (dropFrame z)=0 then f (unframe z) else g (unframe z))
    simpa only [decide_eq_true_eq] using hb
  cases prod
  · exact uniform_rational_formula_sum (fun _ : Word=>2) differenceIndexWord _
      (const 2) native_differenceIndexWord hb'
  · exact uniform_rational_formula_prod (fun _ : Word=>2) differenceIndexWord _
      (const 2) native_differenceIndexWord hb'
lemma binary_rational_branch_zero (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    binaryRationalBranch f g (differenceIndexWord (x,0))=f x := by
  simp only [binaryRationalBranch,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits,ite_true]
lemma binary_rational_branch_one (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    binaryRationalBranch f g (differenceIndexWord (x,1))=g x := by
  simp only [binaryRationalBranch,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits,Nat.one_ne_zero,ite_false]
lemma binary_rational_formula_add_value (f g : Word → ConstantFreeRationalFormula Word)
    (x : Word) (v : Word → ℚ) :
    (binaryRationalFormula false f g x).eval v=(f x).eval v+(g x).eval v := by
  simp only [binaryRationalFormula,Bool.false_eq_true,ite_false,eval,Fin.sum_univ_two,
    Fin.val_zero,Fin.val_one,binary_rational_branch_zero,binary_rational_branch_one]
lemma binary_rational_formula_mul_value (f g : Word → ConstantFreeRationalFormula Word)
    (x : Word) (v : Word → ℚ) :
    (binaryRationalFormula true f g x).eval v=(f x).eval v*(g x).eval v := by
  simp only [binaryRationalFormula,ite_true,eval,Fin.prod_univ_two,
    Fin.val_zero,Fin.val_one,binary_rational_branch_zero,binary_rational_branch_one]
lemma binary_rational_formula_depth (prod : Bool) (f g : Word → ConstantFreeRationalFormula Word)
    (D : ℕ) (hf : ∀ x,(f x).depth ≤ D) (hg : ∀ x,(g x).depth ≤ D) (x : Word) :
    (binaryRationalFormula prod f g x).depth ≤ D+1 := by
  have hBranch : ∀ z,(binaryRationalBranch f g z).depth ≤ D := by
    intro z
    dsimp only [binaryRationalBranch]
    split_ifs
    · exact hf _
    · exact hg _
  have hh : Finset.univ.sup (fun i : Fin 2=>
      (binaryRationalBranch f g (differenceIndexWord (x,i.val))).depth)+1 ≤ D+1 :=
    Nat.add_le_add_right (Finset.sup_le (fun i hi=>hBranch _)) 1
  cases prod <;> exact hh
end APSCounting893.Main
end Component_7

section Component_8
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
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def finiteHomotopyFactorWord (factor : Word × (ℕ × ℕ) → Word) (w : Word) : Word:=
  factor (unframe (unframe w),(ofBits (dropFrame (unframe w)),ofBits (dropFrame w)))
lemma native_finiteHomotopyFactorWord (factor : Word × (ℕ × ℕ) → Word)
    (hf : ComputableTidilyInPolyTime factor (encPair encBits (encPair encNat encNat)) encBits) :
    ComputableTidilyInPolyTime (finiteHomotopyFactorWord factor) encBits encBits :=
  hf.comp ((ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe).prod
    ((bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.unframe)).prod
      (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)))
def finiteHomotopyRowNumber (f : Word × ℕ → ℕ) (w : Word) : ℕ:=
  f (unframe w,ofBits (dropFrame w))
lemma native_finiteHomotopyRowNumber (f : Word × ℕ → ℕ)
    (hf : ComputableTidilyInPolyTime f (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (finiteHomotopyRowNumber f) encBits encNat :=
  hf.comp (ComputableTidilyInPolyTime.unframe.prod (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame))
noncomputable def finiteHomotopyTupleFormula (count : Word × ℕ → ℕ)
    (factor : Word × (ℕ × ℕ) → Word) (w : Word) : ConstantFreeRationalFormula Word:=
  .prod (finiteHomotopyRowNumber count w) (fun t=>
    .input (finiteHomotopyFactorWord factor (differenceIndexWord (w,t.val))))
noncomputable def finiteHomotopyWeightedRow (count suffix : Word × ℕ → ℕ)
    (factor : Word × (ℕ × ℕ) → Word) (w : Word) : ConstantFreeRationalFormula Word:=
  .prod (finiteHomotopyRowNumber suffix w) (fun _=>finiteHomotopyTupleFormula count factor w)
noncomputable def finiteHomotopyRowsFormula (N : Word → ℕ) (count suffix : Word × ℕ → ℕ)
    (factor : Word × (ℕ × ℕ) → Word) (x : Word) : ConstantFreeRationalFormula Word:=
  .prod (N x) (fun j=>finiteHomotopyWeightedRow count suffix factor (differenceIndexWord (x,j.val)))
noncomputable def finiteHomotopyBaseFormula (exponent : Word → ℕ) (base : Word → Word)
    (x : Word) : ConstantFreeRationalFormula Word:=
  .prod (exponent x) (fun _=>.input (base x))
noncomputable def finiteHomotopyProductFormula (N exponent : Word → ℕ)
    (count suffix : Word × ℕ → ℕ) (base : Word → Word)
    (factor : Word × (ℕ × ℕ) → Word) : Word → ConstantFreeRationalFormula Word:=
  binaryRationalFormula true (finiteHomotopyBaseFormula exponent base)
    (finiteHomotopyRowsFormula N count suffix factor)
lemma uniform_finite_homotopy_product_formula_proof
    (N exponent : Word → ℕ) (count suffix : Word × ℕ → ℕ)
    (base : Word → Word) (factor : Word × (ℕ × ℕ) → Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hExponent : ComputableTidilyInPolyTime exponent encBits encNat)
    (hCount : ComputableTidilyInPolyTime count (encPair encBits encNat) encNat)
    (hSuffix : ComputableTidilyInPolyTime suffix (encPair encBits encNat) encNat)
    (hBase : ComputableTidilyInPolyTime base encBits encBits)
    (hFactor : ComputableTidilyInPolyTime factor (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ f : Word → ConstantFreeRationalFormula Word,
      UniformRationalFormulaFamily f ∧ (∀ x,(f x).depth ≤ 4) ∧
      ∀ (x : Word) (v : Word → ℚ),
        (f x).eval v=v (base x)^(exponent x)*
          ∏ j : Fin (N x),
            (∏ t : Fin (count (x,j.val)),v (factor (x,(j.val,t.val))))^(suffix (x,j.val)) := by
  have hTuple : UniformRationalFormulaFamily (finiteHomotopyTupleFormula count factor) :=
    uniform_rational_formula_prod (finiteHomotopyRowNumber count) differenceIndexWord _
      (native_finiteHomotopyRowNumber count hCount) native_differenceIndexWord
      (uniform_native_input_formula (finiteHomotopyFactorWord factor)
        (native_finiteHomotopyFactorWord factor hFactor))
  have hWeighted : UniformRationalFormulaFamily (finiteHomotopyWeightedRow count suffix factor) :=
    uniform_rational_formula_prod (finiteHomotopyRowNumber suffix) (fun q : Word × ℕ=>q.1) _
      (native_finiteHomotopyRowNumber suffix hSuffix) (fst encBits encNat) hTuple
  have hRows : UniformRationalFormulaFamily (finiteHomotopyRowsFormula N count suffix factor) :=
    uniform_rational_formula_prod N differenceIndexWord _ hN native_differenceIndexWord hWeighted
  have hBaseFormula : UniformRationalFormulaFamily (finiteHomotopyBaseFormula exponent base) :=
    uniform_rational_formula_prod exponent (fun q : Word × ℕ=>q.1) _ hExponent
      (fst encBits encNat) (uniform_native_input_formula base hBase)
  have hTupleDepth (w : Word) : (finiteHomotopyTupleFormula count factor w).depth ≤ 1 := by
    change Finset.univ.sup (fun t : Fin (finiteHomotopyRowNumber count w)=>
      (.input (finiteHomotopyFactorWord factor (differenceIndexWord (w,t.val))) :
        ConstantFreeRationalFormula Word).depth)+1 ≤ 1
    apply Nat.add_le_add_right (Finset.sup_le _) 1
    intro t ht
    exact le_refl 0
  have hWeightedDepth (w : Word) : (finiteHomotopyWeightedRow count suffix factor w).depth ≤ 2 := by
    change Finset.univ.sup (fun _ : Fin (finiteHomotopyRowNumber suffix w)=>
      (finiteHomotopyTupleFormula count factor w).depth)+1 ≤ 2
    exact Nat.add_le_add_right (Finset.sup_le (fun _ _=>hTupleDepth w)) 1
  have hRowsDepth (x : Word) : (finiteHomotopyRowsFormula N count suffix factor x).depth ≤ 3 := by
    change Finset.univ.sup (fun j : Fin (N x)=>
      (finiteHomotopyWeightedRow count suffix factor (differenceIndexWord (x,j.val))).depth)+1 ≤ 3
    exact Nat.add_le_add_right (Finset.sup_le (fun j _=>hWeightedDepth _)) 1
  have hBaseDepth (x : Word) : (finiteHomotopyBaseFormula exponent base x).depth ≤ 3 := by
    change Finset.univ.sup (fun _ : Fin (exponent x)=>(.input (base x) :
      ConstantFreeRationalFormula Word).depth)+1 ≤ 3
    apply Nat.add_le_add_right (Finset.sup_le _) 1
    intro t ht
    exact Nat.zero_le 2
  refine ⟨finiteHomotopyProductFormula N exponent count suffix base factor,
    binary_rational_formula_uniform true _ _ hBaseFormula hRows,?_,?_⟩
  · exact binary_rational_formula_depth true _ _ 3 hBaseDepth hRowsDepth
  · intro x v
    have hRowFormula (j : ℕ) :
        finiteHomotopyWeightedRow count suffix factor (differenceIndexWord (x,j))=
          .prod (suffix (x,j)) (fun _=>
            .prod (count (x,j)) (fun t=>.input (factor (x,(j,t.val))))) := by
      have hCountValue : finiteHomotopyRowNumber count (differenceIndexWord (x,j))=count (x,j) := by
        simp only [finiteHomotopyRowNumber,differenceIndexWord,unframe_frame_append,
          dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
      have hSuffixValue : finiteHomotopyRowNumber suffix (differenceIndexWord (x,j))=suffix (x,j) := by
        simp only [finiteHomotopyRowNumber,differenceIndexWord,unframe_frame_append,
          dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
      have hTupleFormula : finiteHomotopyTupleFormula count factor (differenceIndexWord (x,j))=
          .prod (count (x,j)) (fun t=>.input (factor (x,(j,t.val)))) := by
        unfold finiteHomotopyTupleFormula
        rw [hCountValue]
        congr 1
        funext t
        simp only [finiteHomotopyFactorWord,differenceIndexWord,unframe_frame_append,
          dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
      unfold finiteHomotopyWeightedRow
      rw [hSuffixValue,hTupleFormula]
    simp only [finiteHomotopyProductFormula,binary_rational_formula_mul_value]
    have hBaseValue : (finiteHomotopyBaseFormula exponent base x).eval v=
        v (base x)^(exponent x) := by
      simp only [finiteHomotopyBaseFormula,eval,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [hBaseValue]
    congr 1
    change (∏ j : Fin (N x),
      (finiteHomotopyWeightedRow count suffix factor (differenceIndexWord (x,j.val))).eval v)=_
    apply Finset.prod_congr rfl
    intro j hj
    rw [hRowFormula j.val]
    simp only [eval,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_rationalNodeMagnitude : ComputableTidilyInPolyTime rationalNodeMagnitude encBits encBits :=
  bitsAppend (const [false,false]) (id' (encIn:=encBits))
lemma native_rationalNodeSign : ComputableTidilyInPolyTime rationalNodeSign encBits encBits :=
  bitsAppend (const [false,true,false]) (id' (encIn:=encBits))
lemma native_rationalNodeDenominator : ComputableTidilyInPolyTime rationalNodeDenominator encBits encBits :=
  bitsAppend (const [false,true,true]) (id' (encIn:=encBits))
lemma native_rationalNodePayload : ComputableTidilyInPolyTime rationalNodePayload encBits encBits :=
  ((headD (encA:=encBool) (encL:=encBits) false).comp bitsTail).cond
    (bitsTail.comp (bitsTail.comp bitsTail)) (bitsTail.comp bitsTail)
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma finite_homotopy_product_evaluation_proof
    (F N exponent : Word → ℕ) (count suffix : Word × ℕ → ℕ)
    (base : Word → Word) (factor : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hExponent : ComputableTidilyInPolyTime exponent encBits encNat)
    (hCount : ComputableTidilyInPolyTime count (encPair encBits encNat) encNat)
    (hSuffix : ComputableTidilyInPolyTime suffix (encPair encBits encNat) encNat)
    (hBase : ComputableTidilyInPolyTime base encBits encBits)
    (hFactor : ComputableTidilyInPolyTime factor (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+17760) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 6 true++x)=F x) ∧
      ∀ x,rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
        rationalNodeValue F (base x)^(exponent x)*
          ∏ k : Fin (N x),
            (∏ t : Fin (count (x,k.val)),rationalNodeValue F (factor (x,(k.val,t.val))))^
              (suffix (x,k.val)) := by
  obtain ⟨f,hUniform,hDepth,hEval⟩:=
    uniform_finite_homotopy_product_formula_proof N exponent count suffix base factor
      hN hExponent hCount hSuffix hBase hFactor
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle F f
      (fun q : Word × Word=>rationalNodeMagnitude q.2)
      (fun q : Word × Word=>rationalNodeSign q.2)
      (fun q : Word × Word=>rationalNodeDenominator q.2)
      4 j c h hBits hHeight (fun _ u=>hPositive u)
      (native_rationalNodeMagnitude.comp (snd encBits encBits))
      (native_rationalNodeSign.comp (snd encBits encBits))
      (native_rationalNodeDenominator.comp (snd encBits encBits)) hUniform hDepth
  refine ⟨G,C,D,?_,hGHeight,hGPos,hGCarry,?_⟩
  · have hLevel : j+4+4439*4=j+17760:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    have hh:=hValue x
    change rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=(f x).eval (rationalNodeValue F) at hh
    rw [hh,hEval]
end APSCounting893.Main
end Component_12

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F N exponent : Word → ℕ) (count suffix : Word × ℕ → ℕ)
    (base : Word → Word) (factor : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hExponent : ComputableTidilyInPolyTime exponent encBits encNat)
    (hCount : ComputableTidilyInPolyTime count (encPair encBits encNat) encNat)
    (hSuffix : ComputableTidilyInPolyTime suffix (encPair encBits encNat) encNat)
    (hBase : ComputableTidilyInPolyTime base encBits encBits)
    (hFactor : ComputableTidilyInPolyTime factor (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+17760) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 6 true++x)=F x) ∧
      ∀ x,rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
        rationalNodeValue F (base x)^(exponent x)*
          ∏ k : Fin (N x),
            (∏ t : Fin (count (x,k.val)),rationalNodeValue F (factor (x,(k.val,t.val))))^
              (suffix (x,k.val)) := by
  exact finite_homotopy_product_evaluation_proof F N exponent count suffix base factor j c h hBits hHeight hPositive hN hExponent hCount hSuffix hBase hFactor
