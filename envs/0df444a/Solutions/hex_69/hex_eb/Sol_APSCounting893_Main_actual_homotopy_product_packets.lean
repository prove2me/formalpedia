-- Prove2me | solution 1 for APSCounting893.Main.actual_homotopy_product_packets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T03:38:58.706484+00:00
-- url     : https://prove2.me/submissions/c97283a5-78a8-4233-aadd-68a18064e1f0

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_8e.hex_b9.Thm_APSCounting893_Main_canonical_homotopy_factor_evaluation
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_08.hex_29.Thm_APSCounting893_Main_uniform_rational_formula_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def homotopyPacketRoot (w : Word) : Word:=unframe (unframe (unframe w))
def homotopyPacketDimension (w : Word) : ℕ:=ofBits (dropFrame (unframe w))
def homotopyPacketTuple (w : Word) : ℕ:=ofBits (dropFrame w)
def homotopyPacketPoint (w : Word) : ℕ:=ofBits (dropFrame (unframe (unframe w)))+1
lemma native_homotopyPacketRoot : ComputableTidilyInPolyTime homotopyPacketRoot encBits encBits :=
  ComputableTidilyInPolyTime.unframe.comp
    (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe)
lemma native_homotopyPacketDimension : ComputableTidilyInPolyTime homotopyPacketDimension encBits encNat :=
  bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.unframe)
lemma native_homotopyPacketTuple : ComputableTidilyInPolyTime homotopyPacketTuple encBits encNat :=
  bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
lemma native_homotopyPacketPoint : ComputableTidilyInPolyTime homotopyPacketPoint encBits encNat :=
  binary_add' (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp
    (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe))) (const 1)
def homotopyPacketCoefficient (f : Word × (ℕ × (ℕ × ℕ)) → Word)
    (p : Word × (ℕ × ℕ)) : Word:=
  f (homotopyPacketRoot p.1,(homotopyPacketDimension p.1+1,p.2))
lemma native_homotopyPacketCoefficient (f : Word × (ℕ × (ℕ × ℕ)) → Word)
    (hf : ComputableTidilyInPolyTime f (encPair encBits (encPair encNat (encPair encNat encNat))) encBits) :
    ComputableTidilyInPolyTime (homotopyPacketCoefficient f) (encPair encBits (encPair encNat encNat)) encBits := by
  have hx:=fst encBits (encPair encNat encNat)
  exact hf.comp ((native_homotopyPacketRoot.comp hx).prod
    ((binary_add' (native_homotopyPacketDimension.comp hx) (const 1)).prod
      (snd encBits (encPair encNat encNat))))
def homotopyPacketLastCoefficient (f : Word × (ℕ × (ℕ × ℕ)) → Word)
    (p : Word × ℕ) : Word:=
  f (homotopyPacketRoot p.1,(homotopyPacketDimension p.1+1,(homotopyPacketDimension p.1+1,p.2)))
lemma native_homotopyPacketLastCoefficient (f : Word × (ℕ × (ℕ × ℕ)) → Word)
    (hf : ComputableTidilyInPolyTime f (encPair encBits (encPair encNat (encPair encNat encNat))) encBits) :
    ComputableTidilyInPolyTime (homotopyPacketLastCoefficient f) (encPair encBits encNat) encBits := by
  have hx:=fst encBits encNat
  have hs:=binary_add' (native_homotopyPacketDimension.comp hx) (const 1)
  exact hf.comp ((native_homotopyPacketRoot.comp hx).prod (hs.prod (hs.prod (snd encBits encNat))))
def homotopyPacketBaseCoefficient (f : Word × (ℕ × (ℕ × ℕ)) → Word) (w : Word) : Word:=
  f (unframe w,(0,(0,0)))
lemma native_homotopyPacketBaseCoefficient (f : Word × (ℕ × (ℕ × ℕ)) → Word)
    (hf : ComputableTidilyInPolyTime f (encPair encBits (encPair encNat (encPair encNat encNat))) encBits) :
    ComputableTidilyInPolyTime (homotopyPacketBaseCoefficient f) encBits encBits :=
  hf.comp (ComputableTidilyInPolyTime.unframe.prod
    (const (encMid:=encPair encNat (encPair encNat encNat)) (0,(0,0))))
def homotopyPacketWork (p : Word × (ℕ × ℕ)) : Word:=frame (frame p.1++p.2.1.bits)++p.2.2.bits
lemma native_homotopyPacketWork : ComputableTidilyInPolyTime homotopyPacketWork
    (encPair encBits (encPair encNat encNat)) encBits := by
  have hx:=fst encBits (encPair encNat encNat)
  have hs:=(fst encNat encNat).comp (snd encBits (encPair encNat encNat))
  have ht:=(snd encNat encNat).comp (snd encBits (encPair encNat encNat))
  exact bitsAppend ((bitsFrame encBits).comp
    (bitsAppend ((bitsFrame encBits).comp hx) (natBits.comp hs))) (natBits.comp ht)
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def homotopyFactorQuerySpec (F J d M : Word → ℕ) (degree : Word × ℕ → ℕ)
    (mag sign den : Word × (ℕ × (ℕ × ℕ)) → Word) (w : Word) (data : Word × ℕ) : Prop :=
  ∀ (hLen : data.2+2 ≤ w.length)
    (hPos : ∀ k : Fin (data.2+1),0 < degree (data.1,k.val))
    (hBound : ∀ k : Fin (data.2+1),degree (data.1,k.val) ≤ d data.1)
    (hTup : homotopyPacketTuple w < ∏ k : Fin (data.2+1),degree (data.1,k.val))
    (V : Fin (data.2+1) → MvPolynomial (Fin (data.2+1)) ℚ)
    (r : Fin (data.2+1) → PowerSeries ℚ) (p : MvPolynomial (Fin (data.2+1)) ℚ),
    0 < degree (data.1,data.2+1) →
    (∀ k,(V k).totalDegree ≤ d data.1) → p.totalDegree ≤ d data.1 →
    (∀ (k : Fin (data.2+1)) (a : Fin ((d data.1+2)^(data.2+1))),
      (if (F (homotopyPacketCoefficient sign (w,(k.val,a.val)))).testBit 0 then
        -(F (homotopyPacketCoefficient mag (w,(k.val,a.val))) : ℚ) else (F (homotopyPacketCoefficient mag (w,(k.val,a.val))) : ℚ))/
        (F (homotopyPacketCoefficient den (w,(k.val,a.val))) : ℚ)=
          (V k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>a.val/(d data.1+2)^l.val%(d data.1+2)))) →
    (∀ a : Fin ((d data.1+2)^(data.2+1)),
      (if (F (homotopyPacketLastCoefficient sign (w,a.val))).testBit 0 then -(F (homotopyPacketLastCoefficient mag (w,a.val)) : ℚ)
        else (F (homotopyPacketLastCoefficient mag (w,a.val)) : ℚ))/(F (homotopyPacketLastCoefficient den (w,a.val)) : ℚ)=
          p.coeff (Finsupp.equivFunOnFinite.symm (fun l=>a.val/(d data.1+2)^l.val%(d data.1+2)))) →
    let u:=(finPiFinEquiv (n:=fun k : Fin (data.2+1)=>degree (data.1,k.val))).symm
      ⟨homotopyPacketTuple w,hTup⟩
    let z:=initialRootCoordinates (fun k : Fin (data.2+1)=>
      ((degreeOffset (fun l=>degree (data.1,l)) k.val+(u k).val+1 : ℕ) : ℚ))
    let A : Fin (data.2+1) → Finset ℚ:=fun k=>degreeInitialSet (fun l=>degree (data.1,l)) k.val
    (∀ k,PowerSeries.constantCoeff (r k)=z k) →
    (∀ k,MvPolynomial.aeval r
      ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C (initialAffineSystemEquation (A k))+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (V k))=0) →
    rationalNodeValue J (encPair encBits (encList encNat) (w,[]))=
      Polynomial.eval (homotopyPacketPoint w : ℚ) (MvPolynomial.eval
        (fun i=>PowerSeries.trunc (M data.1+1) (r i))
        ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
            (initialAffineSystemEquation (degreeInitialSet (fun l=>degree (data.1,l)) (data.2+1)))+
          MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C p))
lemma canonical_homotopy_factor_query_oracle
    (F d M : Word → ℕ) (degree : Word × ℕ → ℕ)
    (mag sign den : Word × (ℕ × (ℕ × ℕ)) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hM : ComputableTidilyInPolyTime M encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hMag : ComputableTidilyInPolyTime mag (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hSign : ComputableTidilyInPolyTime sign (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hDen : ComputableTidilyInPolyTime den (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hDenPositive : ∀ x s k t,0 < F (den (x,(s,(k,t))))) :
    ∃ (J : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+392596) (NaturalBitLanguage J) ∧
      (∀ z,(J z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive J ∧
      (∀ x,J (List.replicate 182 true++x)=F x) ∧
      ∀ w,homotopyFactorQuerySpec F J d M degree mag sign den w
        (homotopyPacketRoot w,homotopyPacketDimension w) := by
  let dw:=fun w=>d (homotopyPacketRoot w)
  let Mw:=fun w=>M (homotopyPacketRoot w)
  let degreew:=fun q : Word × ℕ=>degree (homotopyPacketRoot q.1,q.2)
  let cmag:=homotopyPacketCoefficient mag
  let csign:=homotopyPacketCoefficient sign
  let cden:=homotopyPacketCoefficient den
  let pmag:=homotopyPacketLastCoefficient mag
  let psign:=homotopyPacketLastCoefficient sign
  let pden:=homotopyPacketLastCoefficient den
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPos,hJCarry,hFactorValue⟩:=
    canonical_homotopy_factor_evaluation F homotopyPacketDimension homotopyPacketTuple
      dw Mw homotopyPacketPoint degreew cmag csign cden pmag psign pden j c h hBits hHeight
      native_homotopyPacketDimension native_homotopyPacketTuple
      (hd.comp native_homotopyPacketRoot) (hM.comp native_homotopyPacketRoot) native_homotopyPacketPoint
      (hDegree.comp ((native_homotopyPacketRoot.comp (fst encBits encNat)).prod (snd encBits encNat)))
      (native_homotopyPacketCoefficient mag hMag) (native_homotopyPacketCoefficient sign hSign)
      (native_homotopyPacketCoefficient den hDen) (native_homotopyPacketLastCoefficient mag hMag)
      (native_homotopyPacketLastCoefficient sign hSign) (native_homotopyPacketLastCoefficient den hDen)
      (fun x k t=>hDenPositive _ _ _ _) (fun x t=>hDenPositive _ _ _ _)
  refine ⟨J,cj,dj,hJ,hJHeight,hJPos,hJCarry,?_⟩
  intro w
  simpa only [homotopyFactorQuerySpec,dw,Mw,degreew,cmag,csign,cden,pmag,psign,pden] using hFactorValue w
end APSCounting893.Main
end Component_2

section Component_3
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
end Component_3

section Component_4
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
end Component_4

section Component_5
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
end Component_5

section Component_6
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
end Component_6

section Component_7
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
end Component_7

section Component_8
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
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def differenceIndexWord (q : Word × ℕ) : Word:=frame q.1++q.2.bits
lemma native_differenceIndexWord :
    ComputableTidilyInPolyTime differenceIndexWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
noncomputable def naturalConstantFormula (N : Word → ℕ) (x : Word) : ConstantFreeRationalFormula Word:=
  .sum (N x) (fun _=>.one)
lemma natural_constant_formula_uniform (N : Word → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    UniformRationalFormulaFamily (naturalConstantFormula N) :=
  uniform_rational_formula_sum N (fun q : Word × ℕ=>q.1) (fun _=>.one)
    hN (fst encBits encNat) uniform_rational_formula_one
lemma natural_constant_formula_value (N : Word → ℕ) (x : Word) (values : Word → ℚ) :
    (naturalConstantFormula N x).eval values=(N x : ℚ) := by
  simp [naturalConstantFormula,eval]
lemma natural_constant_formula_depth (N : Word → ℕ) (x : Word) :
    (naturalConstantFormula N x).depth ≤ 1 := by
  simp [naturalConstantFormula,ConstantFreeRationalFormula.depth]
end APSCounting893.Main
end Component_9

section Component_10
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
end Component_10

section Component_11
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
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def nativeTimeComplementFormula (a : Word → ℕ) :
    Word → ConstantFreeRationalFormula Word :=
  binaryRationalFormula false (fun _=>.one) (fun x=>.neg (naturalConstantFormula a x))
noncomputable def nativeTimeHomotopyFormula (g f : Word → Word) (a : Word → ℕ) :
    Word → ConstantFreeRationalFormula Word :=
  binaryRationalFormula false
    (binaryRationalFormula true (nativeTimeComplementFormula a) (fun x=>.input (g x)))
    (binaryRationalFormula true (naturalConstantFormula a) (fun x=>.input (f x)))
lemma native_time_homotopy_formula_uniform (g f : Word → Word) (a : Word → ℕ)
    (hg : ComputableTidilyInPolyTime g encBits encBits)
    (hf : ComputableTidilyInPolyTime f encBits encBits)
    (ha : ComputableTidilyInPolyTime a encBits encNat) :
    UniformRationalFormulaFamily (nativeTimeHomotopyFormula g f a) := by
  have hA:=natural_constant_formula_uniform a ha
  have hC:=binary_rational_formula_uniform false _ _ uniform_rational_formula_one
    (uniform_rational_formula_neg _ hA)
  exact binary_rational_formula_uniform false _ _
    (binary_rational_formula_uniform true _ _ hC (uniform_native_input_formula g hg))
    (binary_rational_formula_uniform true _ _ hA (uniform_native_input_formula f hf))
lemma native_time_homotopy_formula_value (g f : Word → Word) (a : Word → ℕ)
    (x : Word) (v : Word → ℚ) :
    (nativeTimeHomotopyFormula g f a x).eval v=
      (1-(a x : ℚ))*v (g x)+(a x : ℚ)*v (f x) := by
  simp only [nativeTimeHomotopyFormula,nativeTimeComplementFormula,
    binary_rational_formula_add_value,binary_rational_formula_mul_value,
    eval,natural_constant_formula_value,sub_eq_add_neg]
lemma native_time_homotopy_formula_depth (g f : Word → Word) (a : Word → ℕ) (x : Word) :
    (nativeTimeHomotopyFormula g f a x).depth ≤ 5 := by
  have hA : ∀ z,(naturalConstantFormula a z).depth ≤ 3 :=
    fun z=>(natural_constant_formula_depth a z).trans (by omega)
  have hInput (q : Word → Word) : ∀ z,(.input (q z) : ConstantFreeRationalFormula Word).depth ≤ 3 :=
    fun _=>by simp [depth]
  have hC : ∀ z,(nativeTimeComplementFormula a z).depth ≤ 3 :=
    binary_rational_formula_depth false _ _ 2 (fun _=>by simp [depth])
      (fun z=>by
        change (naturalConstantFormula a z).depth+1 ≤ 2
        have hh:=natural_constant_formula_depth a z
        omega)
  exact binary_rational_formula_depth false _ _ 4
    (binary_rational_formula_depth true _ _ 3 hC (hInput g))
    (binary_rational_formula_depth true _ _ 3 hA (hInput f)) x
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def homotopyBaseFormula (a : Word → ℕ) : Word → ConstantFreeRationalFormula Word :=
  binaryRationalFormula false (nativeTimeComplementFormula a)
    (binaryRationalFormula true (naturalConstantFormula a) (fun _=>.input []))
lemma homotopy_base_formula_uniform (a : Word → ℕ)
    (ha : ComputableTidilyInPolyTime a encBits encNat) :
    UniformRationalFormulaFamily (homotopyBaseFormula a) := by
  have hA:=natural_constant_formula_uniform a ha
  have hC:=binary_rational_formula_uniform false _ _ uniform_rational_formula_one
    (uniform_rational_formula_neg _ hA)
  exact binary_rational_formula_uniform false _ _ hC
    (binary_rational_formula_uniform true _ _ hA (uniform_native_input_formula (fun _=>[]) (const [])))
lemma homotopy_base_formula_depth (a : Word → ℕ) (x : Word) :
    (homotopyBaseFormula a x).depth ≤ 4 := by
  have hA : ∀ z,(naturalConstantFormula a z).depth ≤ 2 :=
    fun z=>(natural_constant_formula_depth a z).trans (by omega)
  have hC : ∀ z,(nativeTimeComplementFormula a z).depth ≤ 3 :=
    binary_rational_formula_depth false _ _ 2 (fun _=>by simp [depth])
      (fun z=>by
        change (naturalConstantFormula a z).depth+1 ≤ 2
        have hh:=natural_constant_formula_depth a z
        omega)
  exact binary_rational_formula_depth false _ _ 3 hC
    (binary_rational_formula_depth true _ _ 2 hA (fun _=>by simp [depth])) x
lemma homotopy_base_formula_value (a : Word → ℕ) (x : Word) (v : Word → ℚ) :
    (homotopyBaseFormula a x).eval v=1-(a x : ℚ)+(a x : ℚ)*v [] := by
  simp only [homotopyBaseFormula,nativeTimeComplementFormula,binary_rational_formula_add_value,
    binary_rational_formula_mul_value,eval,natural_constant_formula_value,sub_eq_add_neg]
lemma retained_homotopy_base_evaluation
    (F a : Word → ℕ) (mag sign den : Word → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hMag : ComputableTidilyInPolyTime mag encBits encBits)
    (hSign : ComputableTidilyInPolyTime sign encBits encBits)
    (hDen : ComputableTidilyInPolyTime den encBits encBits)
    (hPositive : ∀ x,0 < F (den x)) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+17760) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 6 true++x)=F x) ∧
      ∀ x,rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
        1-(a x : ℚ)+(a x : ℚ)*
          ((if (F (sign x)).testBit 0 then -(F (mag x) : ℚ) else (F (mag x) : ℚ))/(F (den x) : ℚ)) := by
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle F (homotopyBaseFormula a)
      (fun p : Word × Word=>mag p.1) (fun p : Word × Word=>sign p.1)
      (fun p : Word × Word=>den p.1) 4 j c h hBits hHeight (fun x _=>hPositive x)
      (hMag.comp (fst encBits encBits)) (hSign.comp (fst encBits encBits))
      (hDen.comp (fst encBits encBits)) (homotopy_base_formula_uniform a ha) (homotopy_base_formula_depth a)
  refine ⟨G,C,D,?_,hGHeight,hGPos,hGCarry,?_⟩
  · have hLevel : j+4+4439*4=j+17760:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    have hh:=hValue x
    change rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=_ at hh
    rw [hh,homotopy_base_formula_value]
end APSCounting893.Main
end Component_13

section Component_14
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
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def fastUnaryPrefix (w : Word) : Option (ℕ × Word):=
  let n:=w.idxOf false
  if n < w.length then some (n,w.drop (n+1)) else none

lemma fastUnaryPrefix_eq_readUnary (w : Word) : fastUnaryPrefix w=readUnary w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simp [fastUnaryPrefix,readUnary]
    | true =>
      unfold fastUnaryPrefix at ih ⊢
      simp only [List.idxOf_cons_ne w (show (true:Bool)≠false by decide),List.length_cons]
      rw [readUnary,←ih]
      by_cases h : w.idxOf false < w.length
      · simp [h,List.drop_succ_cons]
      · simp [h,List.drop_succ_cons]

lemma native_fastUnaryPrefix :
    Turing.MultiTapeTM.ComputableTidilyInPolyTime fastUnaryPrefix Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlist := bitsToList
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hidx : ComputableTidilyInPolyTime (fun w : Word=>w.idxOf false) encBits encUnary :=
    (idxOf encBool).comp (hlist.prod (const false))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlen : ComputableTidilyInPolyTime (fun w : Word=>w.length) encBits encUnary:=length_bits
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hnext := unary_add.comp (hidx.prod (const 1))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hrest := bitsDropWithInput (id' (encIn:=encBits)) hnext
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hguard := binary_lt' (unary_to_binary.comp hidx) (unary_to_binary.comp hlen)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hsome := (optionSome (encPair encUnary encBits)).comp (hidx.prod hrest)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  exact hguard.ite_decide hsome (const none)

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma apsCanonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w++[b])=b := by
  induction w with
  | nil => rfl
  | cons a w ih => cases w with
    | nil => rfl
    | cons c w => exact ih

lemma apsCanonicalBits_reverse_getD (w : Word) : canonicalBits w=w.reverse.getD 0 true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [apsCanonicalBits_append_singleton]

lemma native_apsCanonicalBits : ComputableTidilyInPolyTime canonicalBits encBits encBool := by
  have hh:=bitsGetDWithInput bitsReverse (const 0) true
  apply hh.of_enc_eq
  intro w
  rw [apsCanonicalBits_reverse_getD]


def fastBinaryPayload (p : ℕ × Word) : Option (ℕ × Word):=
  if p.1 ≤ p.2.length then
    if canonicalBits (p.2.take p.1) then some (ofBits (p.2.take p.1),p.2.drop p.1) else none
  else none

lemma native_fastBinaryPayload : ComputableTidilyInPolyTime fastBinaryPayload
    (encPair encUnary encBits) (encOption (encPair encNat encBits)) := by
  have hn:=fst encUnary encBits
  have hw:=snd encUnary encBits
  have hlength:=length_bits.comp hw
  have hguard:=binary_le' (unary_to_binary.comp hn) (unary_to_binary.comp hlength)
  have htake:=bitsTakeWithInput hw hn
  have hdrop:=bitsDropWithInput hw hn
  have hvalue:=bitsToNat.comp htake
  have hcanon:=native_apsCanonicalBits.comp htake
  have hsome:=(optionSome (encPair encNat encBits)).comp (hvalue.prod hdrop)
  have hinner:=hcanon.cond hsome (const none)
  exact hguard.ite_decide hinner (const none)

lemma fastBinaryPayload_eq (p : ℕ × Word) : fastBinaryPayload p=
    if p.1 ≤ p.2.length then
      if canonicalBits (p.2.take p.1) then some (bitsValue (p.2.take p.1),p.2.drop p.1) else none
    else none := rfl

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeNat : ComputableTidilyInPolyTime decodeNat encBits
    (encOption (encPair encNat encBits)) := by
  have hbody:=native_fastBinaryPayload.comp (snd encBits (encPair encUnary encBits))
  have hh:=optionElimWithInput (body:=fun (_ : Word) (p : ℕ × Word)=>fastBinaryPayload p)
    native_fastUnaryPrefix (const (none : Option (ℕ × Word))) hbody
  apply hh.of_enc_eq
  intro w
  rw [fastUnaryPrefix_eq_readUnary]
  unfold decodeNat
  cases hp : readUnary w with
  | none => rfl
  | some p =>
    simp only [Option.elim_some,fastBinaryPayload_eq]
    rfl

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 4000000

section CodecPart_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma unaryPrefix_append_injective (a b : ℕ) (u v : Word)
    (h : List.replicate a true ++ false :: u = List.replicate b true ++ false :: v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => simpa using h
      | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
      cases b with
      | zero => simp [List.replicate_succ] at h
      | succ b =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨hab, huv⟩ := ih b h
          exact ⟨congrArg Nat.succ hab, huv⟩

lemma nat_bits_fold (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => simp only [Nat.bits_append_bit n b hn, List.foldr_cons, ih]

lemma encodeNat_append_injective (a b : ℕ) (u v : Word)
    (h : encodeNat a ++ u = encodeNat b ++ v) : a = b ∧ u = v := by
  have hh : List.replicate a.bits.length true ++ false :: (a.bits ++ u) =
      List.replicate b.bits.length true ++ false :: (b.bits ++ v) := by
    simpa only [encodeNat, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h
  obtain ⟨hlen, hsuffix⟩ := unaryPrefix_append_injective _ _ _ _ hh
  have hbits : a.bits = b.bits := by
    have ht := congrArg (List.take a.bits.length) hsuffix
    rw [List.take_left] at ht
    rwa [hlen, List.take_left] at ht
  have hab : a = b := by
    have ht := congrArg (List.foldr Nat.bit 0) hbits
    simpa only [nat_bits_fold] using ht
  subst b
  exact ⟨rfl, List.append_cancel_left hsuffix⟩

lemma encodeNatList_append_injective (l l' : List ℕ) (u v : Word)
    (h : encodeList encodeNat l ++ u = encodeList encodeNat l' ++ v) : l = l' ∧ u = v := by
  have hh : encodeNat l.length ++ (l.flatMap encodeNat ++ u) =
      encodeNat l'.length ++ (l'.flatMap encodeNat ++ v) := by simpa only [encodeList, List.append_assoc] using h
  obtain ⟨hlen, hsuffix⟩ := encodeNat_append_injective _ _ _ _ hh
  clear h hh
  induction l generalizing l' with
  | nil =>
      have hl' : l' = [] := List.length_eq_zero_iff.mp hlen.symm
      subst l'
      exact ⟨rfl, hsuffix⟩
  | cons a l ih =>
      cases l' with
      | nil => simp at hlen
      | cons b l' =>
          have hh : encodeNat a ++ (l.flatMap encodeNat ++ u) =
              encodeNat b ++ (l'.flatMap encodeNat ++ v) := by
            simpa only [List.flatMap_cons, List.append_assoc] using hsuffix
          obtain ⟨hab, hs⟩ := encodeNat_append_injective _ _ _ _ hh
          obtain ⟨hll, huv⟩ := ih l' (Nat.succ.inj hlen) hs
          exact ⟨congrArg₂ List.cons hab hll, huv⟩

lemma coefficientPart_append_injective (p p' : CoefficientPart) (u v : Word)
    (h : p.encode ++ u = p'.encode ++ v) : p = p' ∧ u = v := by
  cases p <;> cases p' <;> simp_all [CoefficientPart.encode]

lemma coefficientQuery_injective {k : ℕ}
    (x x' : Word) (e e' : Fin (k + 1) →₀ ℕ) (part part' : CoefficientPart) (q q' : ℕ)
    (h : coefficientQuery x e part q = coefficientQuery x' e' part' q') :
    x = x' ∧ e = e' ∧ part = part' ∧ q = q' := by
  have hh := encodeNat_append_injective x.length x'.length
    (x ++ encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q)
    (x' ++ encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q')
    (by simpa only [coefficientQuery, List.append_assoc] using h)
  have hx : x = x' := by
    have ht := congrArg (List.take x.length) hh.2
    simp only [List.append_assoc] at ht
    rw [List.take_left] at ht
    rwa [hh.1, List.take_left] at ht
  subst x'
  have hs := List.append_cancel_left (show
    x ++ (encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q) =
    x ++ (encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q') from
      by simpa only [List.append_assoc] using hh.2)
  obtain ⟨helist, hs⟩ := encodeNatList_append_injective _ _
    (part.encode ++ encodeNat q) (part'.encode ++ encodeNat q')
    (by simpa only [List.append_assoc] using hs)
  have he : e = e' := by
    apply Finsupp.ext
    intro i
    exact congrFun (List.ofFn_injective helist) i
  obtain ⟨hpart, hq⟩ := coefficientPart_append_injective _ _ _ _ hs
  have hq' : q = q' := (encodeNat_append_injective q q' [] [] (by simpa using hq)).1
  exact ⟨rfl, he, hpart, hq'⟩

lemma coefficientBitLanguage_query_iff {k : ℕ} (rho : CoefficientRepresentation k)
    (x : Word) (e : Fin (k + 1) →₀ ℕ) (part : CoefficientPart) (q : ℕ) :
    CoefficientBitLanguage rho (coefficientQuery x e part q) ↔ representationBit (rho x e) part q = true := by
  constructor
  · rintro ⟨x', e', part', q', h, hb⟩
    obtain ⟨hx, he, hp, hq⟩ := coefficientQuery_injective _ _ _ _ _ _ _ _ h
    subst x'; subst e'; subst part'; subst q'
    exact hb
  · intro h
    exact ⟨x, e, part, q, rfl, h⟩

end APSCounting893.Main
end CodecPart_0

section CodecPart_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSCounting893.Main

def incrementBits : Word → Word
  | [] => [true]
  | false :: w => true :: w
  | true :: w => false :: incrementBits w

lemma incrementBits_length_le (w : Word) : (incrementBits w).length ≤ w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [incrementBits] <;> omega

lemma incrementBits_nat_bits (n : ℕ) : incrementBits n.bits = (n + 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      cases b with
      | false =>
          rw [Nat.bits_append_bit n false hn]
          have heq : Nat.bit false n + 1 = Nat.bit true n := by simp [Nat.bit_val]
          rw [heq, Nat.bits_append_bit n true (by intro; rfl)]
          rfl
      | true =>
          rw [Nat.bits_append_bit n true hn]
          change false :: incrementBits n.bits = _
          rw [ih]
          have heq : Nat.bit true n + 1 = Nat.bit false (n + 1) := by simp [Nat.bit_val]; omega
          rw [heq, Nat.bits_append_bit (n + 1) false (by intro h; omega)]

lemma incrementBits_ne_nil (w : Word) : incrementBits w ≠ [] := by
  cases w with
  | nil => decide
  | cons b w => cases b <;> simp [incrementBits]

lemma canonicalBits_tail (b : Bool) (w : Word) (h : canonicalBits (b :: w) = true) :
    canonicalBits w = true := by
  cases w <;> simpa [canonicalBits] using h

lemma bitsValue_pos_of_canonical {w : Word} (h : canonicalBits w = true) (hne : w ≠ []) :
    0 < bitsValue w := by
  induction w with
  | nil => exact (hne rfl).elim
  | cons b w ih =>
      cases w with
      | nil =>
          have hb : b = true := h
          subst b
          decide
      | cons c w =>
          have ht : 0 < bitsValue (c :: w) := ih (canonicalBits_tail b _ h) (by simp)
          cases b <;> simp only [bitsValue, List.foldr_cons, Nat.bit_val] at ht ⊢ <;> omega

lemma bitsValue_bits_of_canonical (w : Word) (h : canonicalBits w = true) :
    (bitsValue w).bits = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      have hw := canonicalBits_tail b w h
      change (Nat.bit b (bitsValue w)).bits = b :: w
      rw [Nat.bits_append_bit (bitsValue w) b]
      · rw [ih hw]
      · intro hn
        by_cases hz : w = []
        · subst w
          exact h
        · exact ((bitsValue_pos_of_canonical hw hz).ne' hn).elim

lemma canonicalBits_nat_bits (n : ℕ) : canonicalBits n.bits = true := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      by_cases hz : n = 0
      · subst n
        exact hn rfl
      · have hnil : n.bits ≠ [] := by
          intro heq
          have hv := nat_bits_fold n
          rw [heq] at hv
          exact hz hv.symm
        cases hw : n.bits with
        | nil => exact (hnil hw).elim
        | cons c w => simpa [canonicalBits, hw] using ih

lemma canonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w ++ [b]) = b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases w with
      | nil => rfl
      | cons c w => exact ih

lemma canonicalBits_eq_reverse_headD (w : Word) : canonicalBits w = w.reverse.headD true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [canonicalBits_append_singleton]

lemma nat_bits_reverse_head (n : ℕ) : n.bits.reverse.headD true = true := by
  rw [← canonicalBits_eq_reverse_headD, canonicalBits_nat_bits]

end APSCounting893.Main
end CodecPart_1

section CodecPart_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

lemma readUnary_code (k : ℕ) (rest : Word) :
    readUnary (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, readUnary, ih, Option.map_some]

lemma readUnary_inverse (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w = List.replicate k true ++ false :: rest := by
  induction w generalizing k rest with
  | nil => simp [readUnary] at h
  | cons b w ih =>
      cases b with
      | false =>
          have heq : (0, w) = (k, rest) := by simpa [readUnary] using h
          cases heq
          rfl
      | true =>
          cases hw : readUnary w with
          | none => simp [readUnary, hw] at h
          | some p =>
              have heq : (p.1 + 1, p.2) = (k, rest) := by simpa [readUnary, hw] using h
              obtain ⟨hk, hr⟩ := Prod.mk.inj heq
              subst k
              rw [← hr, ih p.1 p.2 hw]
              simp [List.replicate_succ]

lemma decodeNat_code (n : ℕ) (rest : Word) : decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  have hw : encodeNat n ++ rest = List.replicate n.bits.length true ++ false :: (n.bits ++ rest) := by
    simp [encodeNat, List.append_assoc]
  rw [hw]
  simp [decodeNat, readUnary_code, List.take_left, canonicalBits_nat_bits, bitsValue, nat_bits_fold]

lemma decodeNat_inverse (w : Word) (n : ℕ) (rest : Word) (h : decodeNat w = some (n, rest)) :
    w = encodeNat n ++ rest := by
  cases hu : readUnary w with
  | none => simp [decodeNat, hu] at h
  | some p =>
      have hw := readUnary_inverse w p.1 p.2 hu
      by_cases hlen : p.1 ≤ p.2.length
      · by_cases hc : canonicalBits (p.2.take p.1) = true
        · have heq : (bitsValue (p.2.take p.1), p.2.drop p.1) = (n, rest) := by
            simpa [decodeNat, hu, hlen, hc] using h
          obtain ⟨hn, hr⟩ := Prod.mk.inj heq
          have hb : n.bits = p.2.take p.1 := by rw [← hn]; exact bitsValue_bits_of_canonical _ hc
          have hk : n.bits.length = p.1 := by rw [hb, List.length_take, Nat.min_eq_left hlen]
          rw [hw]
          simp only [encodeNat, hk]
          rw [hb, ← hr]
          simp [List.append_assoc]
        · simp [decodeNat, hu, hlen, hc] at h
      · simp [decodeNat, hu, hlen] at h

lemma readUnary_none_iff (w : Word) : readUnary w = none ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp [readUnary]
  | cons b w ih =>
      cases b with
      | false => simp [readUnary, List.replicate_succ]
      | true => simpa [readUnary, List.replicate_succ] using ih

lemma readUnary_length (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w.length = k + 1 + rest.length := by
  rw [readUnary_inverse w k rest h]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end APSCounting893.Main
end CodecPart_2
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace APSCounting893.Main
open Cslib.BitString
open Turing.MultiTapeTM

lemma ofBits_eq_lsbValue (w : Word) : ofBits w=lsbValue w := by
  exact (lsbValue_eq_foldr_bit w).symm

lemma words_below_threshold_ncard (s t : ℕ) (ht : t ≤ 2^s) :
    Set.ncard {w : Word | w.length=s ∧ ofBits w < t}=t := by
  have he : {w : Word | w.length=s ∧ ofBits w < t}=
      lowBits s '' {n : ℕ | n < t} := by
    ext w
    constructor
    · rintro ⟨hlen,hval⟩
      refine ⟨ofBits w,hval,?_⟩
      rw [ofBits_eq_lsbValue,←hlen,lowBits_lsbValue]
    · rintro ⟨n,hn,rfl⟩
      refine ⟨length_lowBits _ _,?_⟩
      rw [ofBits_eq_lsbValue,lsbValue_lowBits (hn.trans_le ht)]
      exact hn
  have hi : Set.InjOn (lowBits s) {n : ℕ | n < t} := by
    intro n hn m hm he
    have hv := congrArg lsbValue he
    simpa only [lsbValue_lowBits (hn.trans_le ht),lsbValue_lowBits (hm.trans_le ht)] using hv
  rw [he,hi.ncard_image]
  have hr : {n : ℕ | n < t}=(Finset.range t : Set ℕ) := by ext n;simp
  rw [hr]
  simp

lemma words_fixed_length_ncard (s : ℕ) : Set.ncard {w : Word | w.length=s}=2^s := by
  have he : {w : Word | w.length=s}={w : Word | w.length=s ∧ ofBits w < 2^s} := by
    ext w
    constructor
    · intro h
      have hlen : w.length=s := h
      exact ⟨h,by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w⟩
    · exact And.left
  rw [he,words_below_threshold_ncard s (2^s) le_rfl]

lemma words_at_least_threshold_ncard (s t : ℕ) :
    Set.ncard {w : Word | w.length=s ∧ t ≤ ofBits w}=2^s-t := by
  classical
  let U : Set Word := {w | w.length=s}
  let V : Set Word := {w | w.length=s ∧ ofBits w < t}
  have hu : U.Finite := by
    apply Set.finite_of_ncard_ne_zero
    apply Nat.ne_of_gt
    rw [show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    positivity
  have hv : V ⊆ U := fun _ h => h.1
  have he : {w : Word | w.length=s ∧ t ≤ ofBits w}=U\V := by ext w;simp [U,V];omega
  rw [he,Set.ncard_sdiff hv (hu.subset hv),show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
  by_cases ht : t ≤ 2^s
  · rw [show V={w : Word | w.length=s ∧ ofBits w < t} by rfl,words_below_threshold_ncard s t ht]
  · have hV : V=U := by
      ext w
      constructor
      · exact fun h => h.1
      · intro h;refine ⟨h,?_⟩
        have hlen : w.length=s := h
        have hb : ofBits w < 2^s := by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w
        omega
    rw [hV,show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    omega

end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma naturalBitQuery_correct (F : Word → ℕ) (x : Word) (q : ℕ) :
    NaturalBitLanguage F (naturalBitQuery x q) ↔ (F x).testBit q=true := by
  constructor
  · rintro ⟨y,r,he,hbit⟩
    have hframe := Turing.MultiTapeTM.frame_append_inj he
    have hy : x=y := hframe.1
    have hq : q=r := (encodeNat_append_injective q r [] [] (by simpa only [List.append_nil] using hframe.2)).1
    simpa only [hy,hq] using hbit
  · intro h;exact ⟨x,q,rfl,h⟩

end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def parseNaturalBitQuery (z : Word) : Option (Word × ℕ) :=
  (decodeNat (Turing.MultiTapeTM.dropFrame z)).bind fun qr =>
    if qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
      then some (Turing.MultiTapeTM.unframe z,qr.1) else none

lemma native_parseNaturalBitQuery : ComputableTidilyInPolyTime parseNaturalBitQuery encBits
    (encOption (encPair encBits encNat)) := by
  have hdecode := native_decodeNat.comp ComputableTidilyInPolyTime.dropFrame
  have hs := fst encBits (encPair encNat encBits)
  have hqr := snd encBits (encPair encNat encBits)
  have htail := decide_eq' hqr.snd' (const [])
  have hcode := bitsAppend ((bitsFrame encBits).comp (ComputableTidilyInPolyTime.unframe.comp hs))
    (ComputableTidilyInPolyTime.dropFrame.comp hs)
  have hguard := decide_and htail (decide_eq' hs hcode)
  have hresult := (optionSome (encPair encBits encNat)).comp
    ((ComputableTidilyInPolyTime.unframe.comp hs).prod hqr.fst')
  have hbody := ite_decide hguard hresult (const (none : Option (Word × ℕ)))
  have hh := optionElimWithInput
    (body:=fun (z : Word) (qr : ℕ × Word) =>
      if qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
        then some (Turing.MultiTapeTM.unframe z,qr.1) else none)
    hdecode (const (none : Option (Word × ℕ))) hbody
  apply hh.of_enc_eq
  intro z
  unfold parseNaturalBitQuery
  dsimp only [Function.comp_apply]
  cases decodeNat (Turing.MultiTapeTM.dropFrame z) <;> rfl

lemma parseNaturalBitQuery_code (x : Word) (q : ℕ) :
    parseNaturalBitQuery (naturalBitQuery x q)=some (x,q) := by
  simp only [parseNaturalBitQuery,naturalBitQuery,unframe_frame_append,dropFrame_frame_append]
  have hd : decodeNat (encodeNat q)=some (q,[]) := by simpa only [List.append_nil] using decodeNat_code q []
  rw [hd]
  simp

lemma parseNaturalBitQuery_inverse (z x : Word) (q : ℕ)
    (hp : parseNaturalBitQuery z=some (x,q)) : z=naturalBitQuery x q := by
  unfold parseNaturalBitQuery at hp
  cases hd : decodeNat (Turing.MultiTapeTM.dropFrame z) with
  | none => simp only [hd,Option.bind_none] at hp;cases hp
  | some qr =>
    simp only [hd,Option.bind_some] at hp
    by_cases h : qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
    · rw [if_pos h] at hp
      have heq : (Turing.MultiTapeTM.unframe z,qr.1)=(x,q) := Option.some.inj hp
      have hx : Turing.MultiTapeTM.unframe z=x := congrArg Prod.fst heq
      have hq : qr.1=q := congrArg Prod.snd heq
      have ht := decodeNat_inverse _ _ _ hd
      rw [h.1,List.append_nil] at ht
      unfold naturalBitQuery
      calc
        z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z := h.2
        _=Turing.MultiTapeTM.frame x++encodeNat q := by rw [hx,ht,hq]
    · rw [if_neg h] at hp
      cases hp


end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_binary_bit_read : ComputableTidilyInPolyTime
    (fun x : ℕ × ℕ => x.1.testBit x.2) (encPair encNat encNat) encBool := by
  have hs := Turing.MultiTapeTM.ComputableInPolyTime.binary_shiftRight.tidy
  have hm := binary_mod' hs (const 2)
  have hh := decide_eq' hm (const 1)
  apply hh.of_enc_eq
  intro x
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow,Function.comp_apply]

end APSCounting893.Main
end Component_22

section Component_23

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

noncomputable def haltMachine (b : Bool) : OracleMachine where
  states := 1
  alphabet := 0
  tapes := 4
  inputTape := 0
  randomTape := 1
  queryTape := 2
  outputTape := 3
  distinctTapes := by decide
  initial := 0
  transition := fun _ _ => .halt b

lemma haltMachine_answer_one (b : Bool) (A : Language) (x w : Word) :
    (machineRun (haltMachine b) A x w 1).answer = some b := rfl

lemma constant_inOracleP (A : Language) (b : Bool) : InOracleP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, ?_⟩
  intro x
  exact ⟨b, haltMachine_answer_one b A x [], Iff.rfl⟩

lemma constant_inOraclePP (A : Language) (b : Bool) : InOraclePP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, 0, 0, ?_, ?_⟩
  · intro x w hw
    rw [show polyBound 1 0 x.length = 1 by simp [polyBound], haltMachine_answer_one]
    rfl
  · intro x
    simp only [polyBound, pow_zero, mul_one, zero_mul, pow_zero, haltMachine_answer_one]
    cases b <;> simp

lemma constant_inCountingHierarchy (b : Bool) : InCountingHierarchy (fun _ => b = true) := by
  exact ⟨0, constant_inOracleP (fun _ => False) b⟩

lemma constant_atCHLevel (j : ℕ) (b : Bool) : AtCHLevel j (fun _ => b = true) := by
  induction j with
  | zero => exact constant_inOracleP _ b
  | succ j ih => exact ⟨fun _ => b = true, ih, constant_inOraclePP _ b⟩

lemma machineStep_halted (M : OracleMachine) (A : Language) (cfg : MachineConfig M)
    (h : cfg.answer.isSome) : machineStep M A cfg = cfg := by
  simp only [machineStep, if_pos h]

lemma machineRun_succ (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun M A x w (t + 1) = machineStep M A (machineRun M A x w t) := by
  exact Function.iterate_succ_apply' _ _ _

lemma machineRun_halted_persistent (M : OracleMachine) (A : Language) (x w : Word)
    (t s : ℕ) (h : (machineRun M A x w t).answer.isSome) :
    machineRun M A x w (t + s) = machineRun M A x w t := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Nat.add_succ]
      rw [machineRun_succ]
      rw [ih, machineStep_halted M A _ h]

end APSCounting893.Main
end Component_23

section Component_24

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def negateMachine (M : OracleMachine) : OracleMachine :=
  { M with transition := fun q symbols => match M.transition q symbols with
    | .step q write move => .step q write move
    | .query yes no => .query yes no
    | .halt b => .halt (!b) }

def negateConfig (M : OracleMachine) (cfg : MachineConfig M) : MachineConfig (negateMachine M) where
  state := cfg.state
  tapes := cfg.tapes
  answer := cfg.answer.map Bool.not

lemma negateMachine_step (M : OracleMachine) (A : Language) (cfg : MachineConfig M) :
    machineStep (negateMachine M) A (negateConfig M cfg) = negateConfig M (machineStep M A cfg) := by
  classical
  rcases cfg with ⟨q, tapes, answer⟩
  cases answer with
  | some b => rfl
  | none =>
      cases h : M.transition q (fun j => (tapes j).read (tapes j).head) with
      | step q' write move => simp [machineStep, negateMachine, negateConfig, h]
      | query yes no => simp [machineStep, negateMachine, negateConfig, h]
      | halt b => simp [machineStep, negateMachine, negateConfig, h]

lemma negateMachine_initial (M : OracleMachine) (x w : Word) :
    initialConfig (negateMachine M) x w = negateConfig M (initialConfig M x w) := rfl

lemma negateMachine_run (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun (negateMachine M) A x w t = negateConfig M (machineRun M A x w t) := by
  induction t with
  | zero => exact negateMachine_initial M x w
  | succ t ih =>
      rw [machineRun_succ, machineRun_succ, ih, negateMachine_step]

lemma InOracleP.compl {A L : Language} (hL : InOracleP A L) : InOracleP A (fun x => ¬ L x) := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨negateMachine M, c, d, ?_⟩
  intro x
  obtain ⟨b, hb, hbx⟩ := hM x
  refine ⟨!b, ?_, ?_⟩
  · rw [negateMachine_run]
    change (machineRun M A x [] (polyBound c d x.length)).answer.map Bool.not = some (!b)
    rw [hb]
    rfl
  · cases b <;> simp_all

lemma InOracleP.inOraclePP {A L : Language} (hL : InOracleP A L) : InOraclePP A L := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨M, c, d, 0, 0, ?_, ?_⟩
  · intro x w hw
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by simpa [polyBound] using hw)
    subst w
    obtain ⟨b, hb, _⟩ := hM x
    rw [hb]
    rfl
  · intro x
    obtain ⟨b, hb, hbx⟩ := hM x
    have hset : {w : Word | w.length = polyBound 0 0 x.length ∧
        (machineRun M A x w (polyBound c d x.length)).answer = some true} =
        if b then {[]} else ∅ := by
      ext w
      simp only [polyBound, zero_mul, List.length_eq_zero_iff, Set.mem_setOf_eq]
      by_cases hw : w = []
      · subst w
        dsimp [polyBound] at hb
        cases b <;> simp [hb]
      · simp [hw]
    rw [hset]
    cases b <;> simp_all [polyBound]

end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def taggedOracle (A : Language) : Language
  | false::false::rest => A rest
  | false::true::rest => ¬ A rest
  | true::b::_ => b=true
  | _ => False

def taggedOracleProgram : StackProgram (Fin 7) 0 where
  initial:=0
  transition:=fun q =>
    if q=0 then .pop 0 1 2 6
    else if q=1 then .pop 0 3 4 6
    else if q=2 then .pop 0 6 5 6
    else if q=3 then .query 0 5 6
    else if q=4 then .query 0 6 5
    else .halt (decide (q=5))

lemma taggedOracleProgram_answer (A : Language) (x : Word) :
    (taggedOracleProgram.run A x [] 4).answer=
      some (@decide (taggedOracle A x) (Classical.propDecidable _)) := by
  classical
  cases x with
  | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
      StackProgram.initialConfig,Function.iterate_succ_apply']
  | cons b rest =>
    cases b with
    | false =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons mode rest =>
        cases mode <;> by_cases ha : A rest <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply',ha]
    | true =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons b rest => cases b <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply']

lemma taggedOracle_inOracleP (A : Language) : InOracleP A (taggedOracle A) := by
  apply stack_program_polynomial_simulation taggedOracleProgram A (taggedOracle A) 4 0
  intro x
  refine ⟨@decide (taggedOracle A x) (Classical.propDecidable _),?_,by simp⟩
  simpa only [polyBound,pow_zero,mul_one] using taggedOracleProgram_answer A x

lemma AtCHLevel.tagged {j : ℕ} {A : Language} (hA : AtCHLevel j A) :
    AtCHLevel (j+1) (taggedOracle A) := ⟨A,hA,(taggedOracle_inOracleP A).inOraclePP⟩

end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_preimage {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :
    AtCHLevel (j+2) (fun x => taggedOracle A (f x)) := by
  exact ⟨taggedOracle A,hA.tagged,(native_polynomial_oracle_preimage f hf (taggedOracle A)).inOraclePP⟩

lemma AtCHLevel.native_tagged_majority {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) :
    AtCHLevel (j+3) (fun x => 2^polyBound a b x.length <
      2*Set.ncard {w : Word | w.length=polyBound a b x.length ∧ taggedOracle A (f (pairWord x w))}) := by
  exact ⟨fun z => taggedOracle A (f z),hA.native_tagged_preimage f hf,
    bounded_majority_oracle_pp _ a b⟩

end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_exists {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ∃ w : Word,w.length=polyBound a b x.length ∧
      taggedOracle A (f (pairWord x w))) := by
  have hp := hA.native_tagged_preimage f hf
  exact ⟨_,hp,(bounded_quantification_oracle_pp _ a b ha).1⟩

lemma AtCHLevel.native_tagged_forall {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ∀ w : Word,w.length=polyBound a b x.length →
      taggedOracle A (f (pairWord x w))) := by
  have hp := hA.native_tagged_preimage f hf
  exact ⟨_,hp,(bounded_quantification_oracle_pp _ a b ha).2⟩

end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_graph_encodeNat : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have hbits := natBits
  have hprefix := (bitsReplicate true).comp (length_bits.comp hbits)
  have hh := bitsAppend hprefix (bitsAppend (const [false]) hbits)
  apply hh.of_enc_eq
  intro n
  simp [encodeNat,Function.comp_def,List.append_assoc]

def naturalGraphQuery (z : Word) : Word :=
  let whole := Turing.MultiTapeTM.unframe z
  let x := Turing.MultiTapeTM.unframe whole
  let v := ofBits (Turing.MultiTapeTM.dropFrame whole)
  let q := ofBits (Turing.MultiTapeTM.dropFrame z)
  [false,!(v.testBit q)]++naturalBitQuery x q

lemma native_naturalGraphQuery : ComputableTidilyInPolyTime naturalGraphQuery encBits encBits := by
  have hwhole := ComputableTidilyInPolyTime.unframe
  have hx := ComputableTidilyInPolyTime.unframe.comp hwhole
  have hv := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hwhole)
  have hq := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hb := native_binary_bit_read.comp (hv.prod hq)
  have hmode := bool_not.comp hb
  have hquery := bitsAppend ((bitsFrame encBits).comp hx) (native_graph_encodeNat.comp hq)
  have hh := bitsCons (const false) (bitsCons hmode hquery)
  exact hh.of_enc_eq (fun z => rfl)

lemma naturalGraphQuery_semantics (F : Word → ℕ) (z w : Word) :
    taggedOracle (NaturalBitLanguage F) (naturalGraphQuery (pairWord z w)) ↔
      (F (Turing.MultiTapeTM.unframe z)).testBit (ofBits w)=
        (ofBits (Turing.MultiTapeTM.dropFrame z)).testBit (ofBits w) := by
  have he : pairWord z w=Turing.MultiTapeTM.frame z++w := rfl
  rw [he]
  simp only [naturalGraphQuery,unframe_frame_append,dropFrame_frame_append]
  cases hf : (F (Turing.MultiTapeTM.unframe z)).testBit (ofBits w) <;>
    cases hv : (ofBits (Turing.MultiTapeTM.dropFrame z)).testBit (ofBits w) <;>
    simp [taggedOracle,naturalBitQuery_correct,hf,hv]

end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def mappedNaturalBitQuery (phi : Word × ℕ → Option (Word × ℕ)) (z : Word) : Word :=
  (parseNaturalBitQuery z).elim [true,false] fun u =>
    (phi u).elim [true,false] fun v => [false,false]++naturalBitQuery v.1 v.2

lemma native_mappedNaturalBitQuery (phi : Word × ℕ → Option (Word × ℕ))
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat)
      (encOption (encPair encBits encNat))) :
    ComputableTidilyInPolyTime (mappedNaturalBitQuery phi) encBits encBits := by
  let encI := encPair encBits encNat
  have hv := snd encI encI
  have htarget := bitsAppend (const [false,false]) (bitsAppend
    ((bitsFrame encBits).comp hv.fst') (native_graph_encodeNat.comp hv.snd'))
  have hinner := optionElimWithInput
    (body:=fun (_ : Word × ℕ) (v : Word × ℕ) => [false,false]++naturalBitQuery v.1 v.2)
    hphi (const [true,false]) htarget
  have hbody := hinner.comp (snd encBits encI)
  exact optionElimWithInput
    (body:=fun (_ : Word) (u : Word × ℕ) => (phi u).elim [true,false]
      (fun v => [false,false]++naturalBitQuery v.1 v.2))
    native_parseNaturalBitQuery (const [true,false]) hbody

lemma mappedNaturalBitQuery_correct (F G : Word → ℕ)
    (phi : Word × ℕ → Option (Word × ℕ))
    (hbits : ∀ x q,(G x).testBit q=(phi (x,q)).elim false (fun v => (F v.1).testBit v.2))
    (z : Word) :
    NaturalBitLanguage G z ↔ taggedOracle (NaturalBitLanguage F) (mappedNaturalBitQuery phi z) := by
  have hi (u : Word × ℕ) :
      taggedOracle (NaturalBitLanguage F)
        ((phi u).elim [true,false] (fun v => [false,false]++naturalBitQuery v.1 v.2)) ↔
          (G u.1).testBit u.2=true := by
    rw [hbits]
    cases hm : phi u with
    | none => simp [taggedOracle]
    | some v => simp only [Option.elim_some,List.cons_append,List.nil_append,taggedOracle,naturalBitQuery_correct]
  unfold mappedNaturalBitQuery
  cases hp : parseNaturalBitQuery z with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,iff_false]
    rintro ⟨x,q,hz,hbit⟩
    rw [hz,parseNaturalBitQuery_code] at hp
    cases hp
  | some u =>
    simp only [Option.elim_some]
    rw [hi u]
    have hz := parseNaturalBitQuery_inverse z u.1 u.2 hp
    rw [hz,naturalBitQuery_correct]

lemma AtCHLevel.natural_bit_map {F G : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (phi : Word × ℕ → Option (Word × ℕ))
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat)
      (encOption (encPair encBits encNat)))
    (hbits : ∀ x q,(G x).testBit q=(phi (x,q)).elim false (fun v => (F v.1).testBit v.2)) :
    AtCHLevel (j+2) (NaturalBitLanguage G) := by
  have hh := hF.native_tagged_preimage (mappedNaturalBitQuery phi)
    (native_mappedNaturalBitQuery phi hphi).computableInPolyTime
  have he : (fun z => taggedOracle (NaturalBitLanguage F) (mappedNaturalBitQuery phi z))=
      NaturalBitLanguage G := by
    funext z
    exact propext (mappedNaturalBitQuery_correct F G phi hbits z).symm
  rw [he] at hh
  exact hh

end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma AtCHLevel.natural_bit_native_precomposition {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (source : Word → Word)
    (hs : ComputableTidilyInPolyTime source encBits encBits) :
    AtCHLevel (j+2) (NaturalBitLanguage (fun x => F (source x))) := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hm := (optionSome (encPair encBits encNat)).comp ((hs.comp hi.fst').prod hi.snd')
  exact hF.natural_bit_map (fun q => some (source q.1,q.2)) hm (fun _ _ => rfl)
end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma native_precomposition_exponential_height (F : Word → ℕ) (source : Word → Word) (c d : ℕ)
    (hs : ComputableTidilyInPolyTime source encBits encBits)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    ∃ e f,∀ x,(F (source x)).bits.length ≤ 2^polyBound e f x.length := by
  obtain ⟨u,v,hlen⟩ := hs.polyBounded_length.exists_le
  have hlen' : ∀ x,(source x).length ≤ polyBound u v x.length := by
    simpa only [encBits_apply,polyBound] using hlen
  refine ⟨c*(u+1)^d,v*d,?_⟩
  intro x
  have hslen : (source x).length+1 ≤ (u+1)*(x.length+1)^v := by
    have hh := hlen' x
    have hp : 1 ≤ (x.length+1)^v := Nat.one_le_pow _ _ (by omega)
    simp only [polyBound] at hh
    nlinarith
  have hclock : polyBound c d (source x).length ≤ polyBound (c*(u+1)^d) (v*d) x.length := by
    have hh := Nat.pow_le_pow_left hslen d
    rw [mul_pow,←pow_mul] at hh
    simp only [polyBound]
    nlinarith
  exact (hF _).trans (Nat.pow_le_pow_right (by decide) hclock)
end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def carriedNodeFieldSource (mag sign den : Word → Word) (z : Word) : Word :=
  if z.headD false then z.tail
  else if z.tail.headD false then
    if z.tail.tail.headD false then den (rationalNodePayload z) else sign (rationalNodePayload z)
  else mag (rationalNodePayload z)
def carriedRationalNodeCopy (F : Word → ℕ) (mag sign den : Word → Word) : Word → ℕ :=
  F ∘ carriedNodeFieldSource mag sign den
lemma native_carriedNodeFieldSource (mag sign den : Word → Word)
    (hm : ComputableTidilyInPolyTime mag encBits encBits)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hd : ComputableTidilyInPolyTime den encBits encBits) :
    ComputableTidilyInPolyTime (carriedNodeFieldSource mag sign den) encBits encBits := by
  have hHead:=headD (encA:=encBool) (encL:=encBits) false
  exact (hHead.cond bitsTail
    ((hHead.comp bitsTail).cond
      ((hHead.comp (bitsTail.comp bitsTail)).cond
        (hd.comp native_rationalNodePayload) (hs.comp native_rationalNodePayload))
      (hm.comp native_rationalNodePayload))).of_enc_eq (fun _=>rfl)
lemma AtCHLevel.carried_rational_node_copy {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (mag sign den : Word → Word)
    (hm : ComputableTidilyInPolyTime mag encBits encBits)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hd : ComputableTidilyInPolyTime den encBits encBits) :
    AtCHLevel (j+2) (NaturalBitLanguage (carriedRationalNodeCopy F mag sign den)) :=
  hF.natural_bit_native_precomposition _ (native_carriedNodeFieldSource mag sign den hm hs hd)
lemma carriedRationalNodeCopy_carry (F : Word → ℕ) (mag sign den : Word → Word) (x : Word) :
    carriedRationalNodeCopy F mag sign den (true::x)=F x := rfl
lemma carriedRationalNodeCopy_value (F : Word → ℕ) (mag sign den : Word → Word) (x : Word) :
    rationalNodeValue (carriedRationalNodeCopy F mag sign den) x=
      (if (F (sign x)).testBit 0 then -(F (mag x) : ℚ) else (F (mag x) : ℚ))/
        (F (den x) : ℚ) := rfl
lemma carriedRationalNodeCopy_positive (F : Word → ℕ) (mag sign den : Word → Word)
    (hDen : ∀ x,0 < F (den x)) :
    RationalNodeDenominatorsPositive (carriedRationalNodeCopy F mag sign den) := hDen
lemma carriedRationalNodeCopy_height (F : Word → ℕ) (mag sign den : Word → Word) (c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hm : ComputableTidilyInPolyTime mag encBits encBits)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hd : ComputableTidilyInPolyTime den encBits encBits) :
    ∃ C E : ℕ,∀ z,(carriedRationalNodeCopy F mag sign den z).bits.length ≤
      2^polyBound C E z.length :=
  native_precomposition_exponential_height F _ c d (native_carriedNodeFieldSource mag sign den hm hs hd) hF
end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def mergeRetainedNodeField (k : ℕ) (field : Word → Word) (u : Word) : Word :=
  if u.headD false then List.replicate k true++field u.tail else field u.tail
lemma native_mergeRetainedNodeField (k : ℕ) (field : Word → Word)
    (hf : ComputableTidilyInPolyTime field encBits encBits) :
    ComputableTidilyInPolyTime (mergeRetainedNodeField k field) encBits encBits :=
  (headD (encA:=encBool) (encL:=encBits) false).cond
    (bitsAppend (const (List.replicate k true)) (hf.comp bitsTail)) (hf.comp bitsTail)
lemma merge_retained_rational_nodes
    (F J : Word → ℕ) (k j c d : ℕ)
    (hJ : AtCHLevel j (NaturalBitLanguage J))
    (hHeight : ∀ z,(J z).bits.length ≤ 2^polyBound c d z.length)
    (hFPositive : RationalNodeDenominatorsPositive F)
    (hJPositive : RationalNodeDenominatorsPositive J)
    (hCarry : ∀ x,J (List.replicate k true++x)=F x) :
    ∃ (K : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+2) (NaturalBitLanguage K) ∧
      (∀ z,(K z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive K ∧
      (∀ x,K (true::x)=J x) ∧
      (∀ u,rationalNodeValue K (true::u)=rationalNodeValue F u) ∧
      (∀ u,rationalNodeValue K (false::u)=rationalNodeValue J u) := by
  let mag:=mergeRetainedNodeField k rationalNodeMagnitude
  let sign:=mergeRetainedNodeField k rationalNodeSign
  let den:=mergeRetainedNodeField k rationalNodeDenominator
  have hm:=native_mergeRetainedNodeField k rationalNodeMagnitude native_rationalNodeMagnitude
  have hs:=native_mergeRetainedNodeField k rationalNodeSign native_rationalNodeSign
  have hd:=native_mergeRetainedNodeField k rationalNodeDenominator native_rationalNodeDenominator
  let K:=carriedRationalNodeCopy J mag sign den
  obtain ⟨C,D,hKHeight⟩:=carriedRationalNodeCopy_height J mag sign den c d hHeight hm hs hd
  refine ⟨K,C,D,hJ.carried_rational_node_copy mag sign den hm hs hd,hKHeight,?_,?_,?_,?_⟩
  · apply carriedRationalNodeCopy_positive
    intro u
    dsimp only [den,mergeRetainedNodeField]
    split_ifs
    · rw [hCarry]
      exact hFPositive _
    · exact hJPositive _
  · intro x
    rfl
  · intro u
    rw [carriedRationalNodeCopy_value]
    simp only [mag,sign,den,mergeRetainedNodeField,List.headD_cons,List.tail_cons,ite_true,hCarry]
    rfl
  · intro u
    rw [carriedRationalNodeCopy_value]
    simp only [mag,sign,den,mergeRetainedNodeField,List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false]
    rfl
end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma attach_homotopy_base_packets
    (F J : Word → ℕ) (k j c h : ℕ) (a : Word → ℕ)
    (mag sign den : Word → Word) (work : Word × (ℕ × ℕ) → Word)
    (hBits : AtCHLevel j (NaturalBitLanguage J))
    (hHeight : ∀ x,(J x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive J)
    (hCarry : ∀ x,J (List.replicate k true++x)=F x)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hMag : ComputableTidilyInPolyTime mag encBits encBits)
    (hSign : ComputableTidilyInPolyTime sign encBits encBits)
    (hDen : ComputableTidilyInPolyTime den encBits encBits)
    (hWork : ComputableTidilyInPolyTime work (encPair encBits (encPair encNat encNat)) encBits)
    (hDenPositive : ∀ x,0 < F (den x)) :
    ∃ (G : Word → ℕ) (base : Word → Word) (factor : Word × (ℕ × ℕ) → Word) (C D : ℕ),
      AtCHLevel (j+17762) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate (k+7) true++x)=F x) ∧
      ComputableTidilyInPolyTime base encBits encBits ∧
      ComputableTidilyInPolyTime factor (encPair encBits (encPair encNat encNat)) encBits ∧
      (∀ x,rationalNodeValue G (base x)=1-(a x : ℚ)+(a x : ℚ)*
        ((if (F (sign x)).testBit 0 then -(F (mag x) : ℚ) else (F (mag x) : ℚ))/(F (den x) : ℚ))) ∧
      ∀ q,rationalNodeValue G (factor q)=
        rationalNodeValue J (encPair encBits (encList encNat) (work q,[])) := by
  let oldMag:=fun x=>List.replicate k true++mag x
  let oldSign:=fun x=>List.replicate k true++sign x
  let oldDen:=fun x=>List.replicate k true++den x
  obtain ⟨K,ck,dk,hK,hKHeight,hKPos,hKCarry,hKValue⟩:=
    retained_homotopy_base_evaluation J a oldMag oldSign oldDen j c h hBits hHeight ha
      (bitsAppend (const (List.replicate k true)) hMag)
      (bitsAppend (const (List.replicate k true)) hSign)
      (bitsAppend (const (List.replicate k true)) hDen)
      (by intro x;dsimp only [oldDen];rw [hCarry];exact hDenPositive x)
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGRaw,hGOld,hGNew⟩:=
    merge_retained_rational_nodes J K 6 (j+17760) ck dk hK hKHeight hPositive hKPos hKCarry
  let base : Word → Word:=fun x=>false::formulaNodeCode x []
  let factor : Word × (ℕ × ℕ) → Word:=fun q=>true::formulaNodeCode (work q) []
  have hNode : ComputableTidilyInPolyTime (fun w : Word=>formulaNodeCode w []) encBits encBits:=
    native_formulaNodeCode.comp ((id' (encIn:=encBits)).prod (const (encMid:=encList encNat) []))
  have hBase : ComputableTidilyInPolyTime base encBits encBits:=
    (bitsAppend (const [false]) hNode).of_enc_eq (fun _=>rfl)
  have hFactor : ComputableTidilyInPolyTime factor (encPair encBits (encPair encNat encNat)) encBits:=
    (bitsAppend (const [true]) (hNode.comp hWork)).of_enc_eq (fun _=>rfl)
  refine ⟨G,base,factor,C,D,?_,hGHeight,hGPos,?_,hBase,hFactor,?_,?_⟩
  · have hLevel : j+17760+2=j+17762:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    have hPrefix : List.replicate (k+7) true++x=
        true::(List.replicate 6 true++(List.replicate k true++x)) := by
      rw [show k+7=1+(6+k) by omega,List.replicate_add,List.replicate_add]
      rfl
    rw [hPrefix,hGRaw,hKCarry,hCarry]
  · intro x
    have hh:=hKValue x
    simp only [oldMag,oldSign,oldDen,hCarry] at hh
    exact (hGNew (formulaNodeCode x [])).trans hh
  · intro q
    exact hGOld (formulaNodeCode (work q) [])
end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma actual_homotopy_product_packets_proof
    (F N d M : Word → ℕ) (degree : Word × ℕ → ℕ)
    (mag sign den : Word × (ℕ × (ℕ × ℕ)) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hM : ComputableTidilyInPolyTime M encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hMag : ComputableTidilyInPolyTime mag (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hSign : ComputableTidilyInPolyTime sign (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hDen : ComputableTidilyInPolyTime den (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hDenPositive : ∀ x s k t,0 < F (den (x,(s,(k,t))))) :
    ∃ (G : Word → ℕ) (base : Word → Word) (factor : Word × (ℕ × ℕ) → Word) (C D : ℕ),
      AtCHLevel (j+410358) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 189 true++x)=F x) ∧
      ComputableTidilyInPolyTime base encBits encBits ∧
      ComputableTidilyInPolyTime factor (encPair encBits (encPair encNat encNat)) encBits ∧
      ∀ (x : Word) (P : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin s) ℚ)
        (rho : (s : ℕ) → ℕ → Fin s → PowerSeries ℚ),
        N x+1 ≤ x.length →
        (∀ k,k ≤ N x → 0 < degree (x,k)) →
        (∀ k,k ≤ N x → degree (x,k) ≤ d x) →
        (∀ s,s ≤ N x → ∀ k,(P s k).totalDegree ≤ d x) →
        (∀ (s : ℕ),s ≤ N x → ∀ (k : Fin (s+1)) (t : Fin ((d x+2)^s)),
          (if (F (sign (x,(s,(k.val,t.val))))).testBit 0 then
            -(F (mag (x,(s,(k.val,t.val)))) : ℚ) else (F (mag (x,(s,(k.val,t.val)))) : ℚ))/
            (F (den (x,(s,(k.val,t.val)))) : ℚ)=
              (P s k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        (∀ s,0 < s → s ≤ N x → ∀ t (ht : t < ∏ i : Fin s,degree (x,i.val)),
          let u:=(finPiFinEquiv (n:=fun k : Fin s=>degree (x,k.val))).symm ⟨t,ht⟩
          (∀ k,PowerSeries.constantCoeff (rho s t k)=initialRootCoordinates (fun l : Fin s=>
            ((degreeOffset (fun a=>degree (x,a)) l.val+(u l).val+1 : ℕ) : ℚ)) k) ∧
          ∀ k : Fin s,MvPolynomial.aeval (rho s t)
            ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
                (initialAffineSystemEquation (degreeInitialSet (fun a=>degree (x,a)) k.val))+
              MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (P s k.castSucc))=0) →
        ∀ v : ℕ,
          let y:=frame x++v.bits
          rationalNodeValue G (base y)=
            Polynomial.eval ((v : ℚ)+1) (1-Polynomial.X+Polynomial.X*Polynomial.C ((P 0 0).coeff 0)) ∧
          ∀ s,s < N x → ∀ t,t < (∏ i : Fin (s+1),degree (x,i.val)) →
            rationalNodeValue G (factor (y,(s,t)))=
              Polynomial.eval ((v : ℚ)+1) (MvPolynomial.eval
                (fun i : Fin (s+1)=>PowerSeries.trunc (M x+1) (rho (s+1) t i))
                ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
                    (initialAffineSystemEquation (degreeInitialSet (fun a=>degree (x,a)) (s+1)))+
                  MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (P (s+1) (Fin.last (s+1))))) := by
  let cmag:=homotopyPacketCoefficient mag
  let csign:=homotopyPacketCoefficient sign
  let cden:=homotopyPacketCoefficient den
  let pmag:=homotopyPacketLastCoefficient mag
  let psign:=homotopyPacketLastCoefficient sign
  let pden:=homotopyPacketLastCoefficient den
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPos,hJCarry,hFactorValue⟩:=
    canonical_homotopy_factor_query_oracle F d M degree mag sign den j c h
      hBits hHeight hd hM hDegree hMag hSign hDen hDenPositive
  let point : Word → ℕ:=fun y=>ofBits (dropFrame y)+1
  have hPoint : ComputableTidilyInPolyTime point encBits encNat:=
    binary_add' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame) (const 1)
  obtain ⟨G,base,factor,C,D,hG,hGHeight,hGPos,hGCarry,hBase,hFactor,hBaseValue,hFactorNode⟩:=
    attach_homotopy_base_packets F J 182 (j+392596) cj dj point
      (homotopyPacketBaseCoefficient mag) (homotopyPacketBaseCoefficient sign)
      (homotopyPacketBaseCoefficient den) homotopyPacketWork hJ hJHeight hJPos hJCarry hPoint
      (native_homotopyPacketBaseCoefficient mag hMag) (native_homotopyPacketBaseCoefficient sign hSign)
      (native_homotopyPacketBaseCoefficient den hDen) native_homotopyPacketWork
      (fun x=>hDenPositive _ _ _ _)
  refine ⟨G,base,factor,C,D,?_,hGHeight,hGPos,hGCarry,hBase,hFactor,?_⟩
  · have hLevel : j+392596+17762=j+410358:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x P rho hLength hPositive hDegreeBound hPolynomialDegree hCoefficients hRoots v
    dsimp only
    let y:=frame x++v.bits
    refine ⟨?_,?_⟩
    · have hBaseCoefficient:=hCoefficients 0 (by omega) (0 : Fin 1) (0 : Fin 1)
      have hExponentZero :
          (Finsupp.equivFunOnFinite.symm (fun l : Fin 0=>(0 : ℕ)/(d x+2)^l.val%(d x+2)))=0 := by
        ext l
        exact Fin.elim0 l
      simp only [Fin.val_zero,hExponentZero] at hBaseCoefficient
      have hh:=hBaseValue y
      simp only [point,homotopyPacketBaseCoefficient,y,unframe_frame_append,
        dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,Nat.cast_add,Nat.cast_one] at hh
      rw [hBaseCoefficient] at hh
      simpa only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
        Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_C] using hh
    · intro s hs t ht
      rw [hFactorNode]
      let w:=homotopyPacketWork (y,(s,t))
      have hRoot : homotopyPacketRoot w=x := by
        simp only [w,homotopyPacketWork,homotopyPacketRoot,y,unframe_frame_append]
      have hDim : homotopyPacketDimension w=s := by
        simp only [w,homotopyPacketWork,homotopyPacketDimension,unframe_frame_append,
          dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
      have hTuple : homotopyPacketTuple w=t := by
        simp only [w,homotopyPacketWork,homotopyPacketTuple,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
      have hPointValue : homotopyPacketPoint w=v+1 := by
        simp only [w,homotopyPacketWork,homotopyPacketPoint,y,unframe_frame_append,
          dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
      have hWorkLength : s+2 ≤ w.length := by
        simp only [w,homotopyPacketWork,y,List.length_append,length_frame]
        omega
      let Spec:=homotopyFactorQuerySpec F J d M degree mag sign den w
      have hSpec : Spec (homotopyPacketRoot w,homotopyPacketDimension w):=hFactorValue w
      have hData : (homotopyPacketRoot w,homotopyPacketDimension w)=(x,s):=Prod.ext hRoot hDim
      have hDecoded : Spec (x,s):=Eq.mp (congrArg Spec hData) hSpec
      have hPosFirst : ∀ k : Fin (s+1),0 < degree (x,k.val) := by
        intro k
        exact hPositive k.val (by have hk:=k.isLt;omega)
      have hBoundFirst : ∀ k : Fin (s+1),degree (x,k.val) ≤ d x := by
        intro k
        exact hDegreeBound k.val (by have hk:=k.isLt;omega)
      have hTupleBound : homotopyPacketTuple w < ∏ k : Fin (s+1),degree (x,k.val) := by
        simpa only [hTuple] using ht
      have hVCoef : ∀ (k : Fin (s+1)) (a : Fin ((d x+2)^(s+1))),
          (if (F (csign (w,(k.val,a.val)))).testBit 0 then
            -(F (cmag (w,(k.val,a.val))) : ℚ) else (F (cmag (w,(k.val,a.val))) : ℚ))/
            (F (cden (w,(k.val,a.val))) : ℚ)=
              (P (s+1) k.castSucc).coeff
                (Finsupp.equivFunOnFinite.symm (fun l=>a.val/(d x+2)^l.val%(d x+2))) := by
        intro k a
        simpa only [cmag,csign,cden,homotopyPacketCoefficient,hRoot,hDim,Fin.val_castSucc] using
          hCoefficients (s+1) (by omega) k.castSucc a
      have hPCoef : ∀ a : Fin ((d x+2)^(s+1)),
          (if (F (psign (w,a.val))).testBit 0 then -(F (pmag (w,a.val)) : ℚ)
            else (F (pmag (w,a.val)) : ℚ))/(F (pden (w,a.val)) : ℚ)=
              (P (s+1) (Fin.last (s+1))).coeff
                (Finsupp.equivFunOnFinite.symm (fun l=>a.val/(d x+2)^l.val%(d x+2))) := by
        intro a
        simpa only [pmag,psign,pden,homotopyPacketLastCoefficient,hRoot,hDim,Fin.val_last] using
          hCoefficients (s+1) (by omega) (Fin.last (s+1)) a
      obtain ⟨hConst,hEquation⟩:=hRoots (s+1) (by omega) (by omega) t ht
      have hConstWork :
          let u:=(finPiFinEquiv (n:=fun k : Fin (s+1)=>degree (x,k.val))).symm
            ⟨homotopyPacketTuple w,hTupleBound⟩
          ∀ k,PowerSeries.constantCoeff (rho (s+1) t k)=initialRootCoordinates (fun l : Fin (s+1)=>
            ((degreeOffset (fun a=>degree (x,a)) l.val+(u l).val+1 : ℕ) : ℚ)) k := by
        simpa only [hTuple] using hConst
      have hh:=hDecoded hWorkLength hPosFirst hBoundFirst hTupleBound
        (fun k=>P (s+1) k.castSucc) (rho (s+1) t) (P (s+1) (Fin.last (s+1)))
        (hPositive (s+1) (by omega))
        (fun k=>hPolynomialDegree (s+1) (by omega) k.castSucc)
        (hPolynomialDegree (s+1) (by omega) (Fin.last (s+1)))
        hVCoef hPCoef hConstWork hEquation
      rw [hPointValue] at hh
      simpa only [Nat.cast_add,Nat.cast_one,formulaNodeCode,w,y] using hh
end APSCounting893.Main
end Component_35

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F N d M : Word → ℕ) (degree : Word × ℕ → ℕ)
    (mag sign den : Word × (ℕ × (ℕ × ℕ)) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hM : ComputableTidilyInPolyTime M encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hMag : ComputableTidilyInPolyTime mag (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hSign : ComputableTidilyInPolyTime sign (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hDen : ComputableTidilyInPolyTime den (encPair encBits (encPair encNat (encPair encNat encNat))) encBits)
    (hDenPositive : ∀ x s k t,0 < F (den (x,(s,(k,t))))) :
    ∃ (G : Word → ℕ) (base : Word → Word) (factor : Word × (ℕ × ℕ) → Word) (C D : ℕ),
      AtCHLevel (j+410358) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 189 true++x)=F x) ∧
      ComputableTidilyInPolyTime base encBits encBits ∧
      ComputableTidilyInPolyTime factor (encPair encBits (encPair encNat encNat)) encBits ∧
      ∀ (x : Word) (P : (s : ℕ) → Fin (s+1) → MvPolynomial (Fin s) ℚ)
        (rho : (s : ℕ) → ℕ → Fin s → PowerSeries ℚ),
        N x+1 ≤ x.length →
        (∀ k,k ≤ N x → 0 < degree (x,k)) →
        (∀ k,k ≤ N x → degree (x,k) ≤ d x) →
        (∀ s,s ≤ N x → ∀ k,(P s k).totalDegree ≤ d x) →
        (∀ (s : ℕ),s ≤ N x → ∀ (k : Fin (s+1)) (t : Fin ((d x+2)^s)),
          (if (F (sign (x,(s,(k.val,t.val))))).testBit 0 then
            -(F (mag (x,(s,(k.val,t.val)))) : ℚ) else (F (mag (x,(s,(k.val,t.val)))) : ℚ))/
            (F (den (x,(s,(k.val,t.val)))) : ℚ)=
              (P s k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        (∀ s,0 < s → s ≤ N x → ∀ t (ht : t < ∏ i : Fin s,degree (x,i.val)),
          let u:=(finPiFinEquiv (n:=fun k : Fin s=>degree (x,k.val))).symm ⟨t,ht⟩
          (∀ k,PowerSeries.constantCoeff (rho s t k)=initialRootCoordinates (fun l : Fin s=>
            ((degreeOffset (fun a=>degree (x,a)) l.val+(u l).val+1 : ℕ) : ℚ)) k) ∧
          ∀ k : Fin s,MvPolynomial.aeval (rho s t)
            ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
                (initialAffineSystemEquation (degreeInitialSet (fun a=>degree (x,a)) k.val))+
              MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (P s k.castSucc))=0) →
        ∀ v : ℕ,
          let y:=frame x++v.bits
          rationalNodeValue G (base y)=
            Polynomial.eval ((v : ℚ)+1) (1-Polynomial.X+Polynomial.X*Polynomial.C ((P 0 0).coeff 0)) ∧
          ∀ s,s < N x → ∀ t,t < (∏ i : Fin (s+1),degree (x,i.val)) →
            rationalNodeValue G (factor (y,(s,t)))=
              Polynomial.eval ((v : ℚ)+1) (MvPolynomial.eval
                (fun i : Fin (s+1)=>PowerSeries.trunc (M x+1) (rho (s+1) t i))
                ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C
                    (initialAffineSystemEquation (degreeInitialSet (fun a=>degree (x,a)) (s+1)))+
                  MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C (P (s+1) (Fin.last (s+1))))) := by
  exact actual_homotopy_product_packets_proof F N d M degree mag sign den j c h hBits hHeight hN hd hM hDegree hMag hSign hDen hDenPositive
