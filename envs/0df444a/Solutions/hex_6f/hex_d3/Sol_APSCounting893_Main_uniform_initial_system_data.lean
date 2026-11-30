-- Prove2me | solution 1 for APSCounting893.Main.uniform_initial_system_data
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T02:19:58.724877+00:00
-- url     : https://prove2.me/submissions/04bb9d44-fb94-4349-93c5-3bd261fa5381

import Theorems.hex_cc.hex_63.Thm_APSCounting893_Main_degree_initial_sets_properties
import Theorems.hex_4a.hex_09.Thm_APSCounting893_Main_initial_root_inverse_dictionary
import Theorems.hex_d5.hex_c5.Thm_APSCounting893_Main_uniform_initial_tuple_enumeration
import Theorems.hex_23.hex_62.Thm_APSCounting893_Main_uniform_resultant_degree_metadata
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_initial_system_data_proof
    (F m T row col : Word → ℕ) (degree : Word × ℕ → ℕ) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hRow : ComputableTidilyInPolyTime row encBits encNat)
    (hCol : ComputableTidilyInPolyTime col encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (G count : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+28778) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 13 true++x)=F x) ∧
      ComputableTidilyInPolyTime count encBits encNat ∧
      (∀ x,m x+1 ≤ x.length → count x=∏ i : Fin (m x+1),degree (x,i.val)) ∧
      ∀ (x : Word) (hLength : m x+1 ≤ x.length)
        (hPositiveDegrees : ∀ i : Fin (m x+1),0 < degree (x,i.val))
        (hTuple : T x < ∏ i : Fin (m x+1),degree (x,i.val)),
        let a:=(finPiFinEquiv (n:=fun i : Fin (m x+1)=>degree (x,i.val))).symm ⟨T x,hTuple⟩
        let d : ℕ → ℕ:=fun k=>degree (x,k)
        let r : Fin (m x+1) → ℚ:=fun i=>((degreeOffset d i.val+(a i).val+1 : ℕ) : ℚ)
        let A : Fin (m x+1) → Finset ℚ:=fun i=>degreeInitialSet d i.val
        (∀ i : Fin (m x+1),
          rationalNodeValue G (true::(frame x++i.val.bits))=initialRootCoordinates r i) ∧
        ∀ (i k : Fin (m x+1)),row x=i.val → col x=k.val →
          let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun u v=>
            MvPolynomial.eval (initialRootCoordinates r) (MvPolynomial.pderiv v (initialAffineSystemEquation (A u))))
          rationalNodeValue G (false::x)=J⁻¹ i k := by
  have hn:=binary_add' hm (const 1)
  obtain ⟨count,bound,digit,root,hCount,hBound,hDigit,hRoot,hRootBound,hTupleData⟩:=
    uniform_initial_tuple_enumeration (fun x=>m x+1) degree hn hDegree
  obtain ⟨P,S,M,hP,hS,hM,hPrefixes,hDegreeSum⟩:=
    uniform_resultant_degree_metadata (fun x=>m x+1) degree hn hDegree
  let roots : Word × ℕ → ℕ:=fun q=>root (q.1,(T q.1,q.2))
  let delta : Word → ℕ:=fun x=>degree (x,col x)-1
  let shift : Word → ℕ:=fun x=>S (x,col x)
  let choice : Word → ℕ:=fun x=>digit (x,(T x,col x))
  have hRoots : ComputableTidilyInPolyTime roots (encPair encBits encNat) encNat :=
    hRoot.comp ((fst encBits encNat).prod ((hT.comp (fst encBits encNat)).prod (snd encBits encNat)))
  have hDelta : ComputableTidilyInPolyTime delta encBits encNat :=
    binary_sub' (hDegree.comp ((id' (encIn:=encBits)).prod hCol)) (const 1)
  have hShift : ComputableTidilyInPolyTime shift encBits encNat :=
    hS.comp ((id' (encIn:=encBits)).prod hCol)
  have hChoice : ComputableTidilyInPolyTime choice encBits encNat :=
    hDigit.comp ((id' (encIn:=encBits)).prod (hT.prod hCol))
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hCarry,hRootValue,hInverse⟩:=
    initial_root_inverse_dictionary F m delta shift choice row col bound roots j c h
      hBits hHeight hm hDelta hShift hChoice hRow hCol hBound hRoots
      (fun x t ht=>hRootBound x (T x) t)
  refine ⟨G,count,C,D,hG,hGHeight,hGPos,hCarry,hCount,?_,?_⟩
  · intro x hx
    exact (hTupleData x hx).1
  · intro x hLength hPositiveDegrees hTuple
    dsimp only
    let t : Fin (∏ i : Fin (m x+1),degree (x,i.val)):=⟨T x,hTuple⟩
    let a:=(finPiFinEquiv (n:=fun i : Fin (m x+1)=>degree (x,i.val))).symm t
    let d : ℕ → ℕ:=fun k=>degree (x,k)
    let r : Fin (m x+1) → ℚ:=fun i=>((degreeOffset d i.val+(a i).val+1 : ℕ) : ℚ)
    let A : Fin (m x+1) → Finset ℚ:=fun i=>degreeInitialSet d i.val
    have hMeta:=hTupleData x hLength
    have hPrefix (k : ℕ) (hk : k ≤ x.length) : S (x,k)=degreeOffset d k := by
      calc
        S (x,k)=∑ u : Fin k,degree (x,u.val):=(hPrefixes x k hk).2
        _ =degreeOffset d k:=Fin.sum_univ_eq_sum_range (fun u=>degree (x,u)) k
    have hDigitValue (i : Fin (m x+1)) : digit (x,(T x,i.val))=(a i).val :=
      (hMeta.2.2 t i).1
    have hRootValueNat (i : Fin (m x+1)) :
        roots (x,i.val)=degreeOffset d i.val+(a i).val+1 := by
      have hh:=(hMeta.2.2 t i).2
      rw [Fin.sum_univ_eq_sum_range (fun u=>degree (x,u)) i.val] at hh
      exact hh
    have hRFun : (fun i : Fin (m x+1)=>(roots (x,i.val) : ℚ))=r := by
      funext i
      change (roots (x,i.val) : ℚ)=_
      rw [hRootValueNat]
    have hProps:=degree_initial_sets_properties d
    have hDisjoint : ∀ i k : Fin (m x+1),i≠k → Disjoint (A i) (A k) := by
      intro i k hik
      exact hProps.2.1 i.val k.val (fun he=>hik (Fin.ext he))
    have hMember : ∀ i : Fin (m x+1),(roots (x,i.val) : ℚ)∈A i := by
      intro i
      rw [hRootValueNat]
      exact hProps.2.2.1 i.val (a i)
    refine ⟨?_,?_⟩
    · intro i
      have hh:=hRootValue x i
      rw [hRFun] at hh
      exact hh
    · intro i k hRowValue hColValue
      have hShiftValue : shift x=degreeOffset d k.val := by
        change S (x,col x)=_
        rw [hColValue]
        exact hPrefix k.val (by have hk:=k.isLt;omega)
      have hChoiceValue : choice x=(a k).val := by
        change digit (x,(T x,col x))=_
        rw [hColValue]
        exact hDigitValue k
      have hDeltaValue : delta x=degree (x,k.val)-1 := by
        change degree (x,col x)-1=_
        rw [hColValue]
      have hChoiceBound : choice x < delta x+1 := by
        rw [hChoiceValue,hDeltaValue]
        have hPositive:=hPositiveDegrees k
        have hk:=(a k).isLt
        omega
      have hSelected : roots (x,k.val)=shift x+choice x+1 := by
        rw [hRootValueNat,hShiftValue,hChoiceValue]
      let interval (s z : ℕ) : Finset ℚ:=
        Finset.univ.image (fun u : Fin (z+1)=>((s+u.val+1 : ℕ) : ℚ))
      have hIntervalMath : A k=interval (degreeOffset d k.val) (degree (x,k.val)-1) :=
        hProps.2.2.2.2 k.val (hPositiveDegrees k)
      have hInterval : A k=interval (shift x) (delta x) := by
        rw [hShiftValue,hDeltaValue]
        exact hIntervalMath
      have hOut:=hInverse x A hDisjoint hMember i k hRowValue hColValue
        hChoiceBound hSelected hInterval
      dsimp only at hOut
      rw [hRFun] at hOut
      exact hOut
end APSCounting893.Main
end Component_0

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F m T row col : Word → ℕ) (degree : Word × ℕ → ℕ) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hRow : ComputableTidilyInPolyTime row encBits encNat)
    (hCol : ComputableTidilyInPolyTime col encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (G count : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+28778) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 13 true++x)=F x) ∧
      ComputableTidilyInPolyTime count encBits encNat ∧
      (∀ x,m x+1 ≤ x.length → count x=∏ i : Fin (m x+1),degree (x,i.val)) ∧
      ∀ (x : Word) (hLength : m x+1 ≤ x.length)
        (hPositiveDegrees : ∀ i : Fin (m x+1),0 < degree (x,i.val))
        (hTuple : T x < ∏ i : Fin (m x+1),degree (x,i.val)),
        let a:=(finPiFinEquiv (n:=fun i : Fin (m x+1)=>degree (x,i.val))).symm ⟨T x,hTuple⟩
        let d : ℕ → ℕ:=fun k=>degree (x,k)
        let r : Fin (m x+1) → ℚ:=fun i=>((degreeOffset d i.val+(a i).val+1 : ℕ) : ℚ)
        let A : Fin (m x+1) → Finset ℚ:=fun i=>degreeInitialSet d i.val
        (∀ i : Fin (m x+1),
          rationalNodeValue G (true::(frame x++i.val.bits))=initialRootCoordinates r i) ∧
        ∀ (i k : Fin (m x+1)),row x=i.val → col x=k.val →
          let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun u v=>
            MvPolynomial.eval (initialRootCoordinates r) (MvPolynomial.pderiv v (initialAffineSystemEquation (A u))))
          rationalNodeValue G (false::x)=J⁻¹ i k := by
  exact uniform_initial_system_data_proof F m T row col degree j c h hBits hHeight hm hT hRow hCol hDegree
