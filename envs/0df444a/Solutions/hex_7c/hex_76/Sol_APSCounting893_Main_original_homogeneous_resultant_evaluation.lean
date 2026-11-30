-- Prove2me | solution 1 for APSCounting893.Main.original_homogeneous_resultant_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T04:13:21.644434+00:00
-- url     : https://prove2.me/submissions/e298189d-dc08-40d6-9d44-d40da2008c63

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Theorems.hex_3c.hex_56.Thm_APSCounting893_Main_canonical_resultant_evaluation
import Theorems.hex_90.hex_22.Thm_APSCounting893_Main_homogeneous_affine_coefficient
import Theorems.hex_01.hex_71.Thm_APSCounting893_Main_homogeneous_prefix_system_data
import Theorems.hex_dd.hex_48.Thm_APSCounting893_Main_native_homogeneous_prefix_address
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
abbrev PrefixCoefficientQuery := Word × (ℕ × (ℕ × ℕ))
def encPrefixCoefficientQuery : PrefixCoefficientQuery ↪ Word:=
  encPair encBits (encPair encNat (encPair encNat encNat))
def prefixCoefficientWorkWord (q : PrefixCoefficientQuery) : Word:=
  frame (frame (frame q.1++q.2.1.bits)++q.2.2.1.bits)++q.2.2.2.bits
def prefixCoefficientRoot (w : Word) : Word:=unframe (unframe (unframe w))
def prefixCoefficientStage (w : Word) : ℕ:=ofBits (dropFrame (unframe (unframe w)))
def prefixCoefficientRow (w : Word) : ℕ:=ofBits (dropFrame (unframe w))
def prefixCoefficientIndex (w : Word) : ℕ:=ofBits (dropFrame w)
def prefixCoefficientDecodedQuery (w : Word) : PrefixCoefficientQuery:=
  (prefixCoefficientRoot w,(prefixCoefficientStage w,(prefixCoefficientRow w,prefixCoefficientIndex w)))
lemma native_prefixCoefficientWorkWord : ComputableTidilyInPolyTime prefixCoefficientWorkWord
    encPrefixCoefficientQuery encBits := by
  have hq:=id' (encIn:=encPrefixCoefficientQuery)
  have hs:=bitsAppend ((bitsFrame encBits).comp hq.fst') (natBits.comp hq.snd'.fst')
  have hk:=bitsAppend ((bitsFrame encBits).comp hs) (natBits.comp hq.snd'.snd'.fst')
  exact bitsAppend ((bitsFrame encBits).comp hk) (natBits.comp hq.snd'.snd'.snd')
lemma native_prefixCoefficientRoot : ComputableTidilyInPolyTime prefixCoefficientRoot encBits encBits:=
  ComputableTidilyInPolyTime.unframe.comp
    (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe)
lemma native_prefixCoefficientStage : ComputableTidilyInPolyTime prefixCoefficientStage encBits encNat:=
  bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp
    (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe))
lemma native_prefixCoefficientRow : ComputableTidilyInPolyTime prefixCoefficientRow encBits encNat:=
  bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.unframe)
lemma native_prefixCoefficientIndex : ComputableTidilyInPolyTime prefixCoefficientIndex encBits encNat:=
  bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
lemma prefixCoefficientDecodedQuery_work (q : PrefixCoefficientQuery) :
    prefixCoefficientDecodedQuery (prefixCoefficientWorkWord q)=q := by
  simp only [prefixCoefficientDecodedQuery,prefixCoefficientRoot,prefixCoefficientStage,
    prefixCoefficientRow,prefixCoefficientIndex,prefixCoefficientWorkWord,unframe_frame_append,
    dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
lemma prefixCoefficientWorkWord_length (q : PrefixCoefficientQuery) :
    q.1.length ≤ (prefixCoefficientWorkWord q).length := by
  simp only [prefixCoefficientWorkWord,List.length_append,length_frame]
  omega

def prefixPackedAddressSpec (N d : Word → ℕ) (degree : Word × ℕ → ℕ)
    (q : PrefixCoefficientQuery) (code : ℕ) : Prop:=
  code < (d q.1+2)^(N q.1+1) ∧
    ∀ i : Fin (N q.1+1),code/(d q.1+2)^i.val%(d q.1+2)=
      if i.val < q.2.1 then q.2.2.2/(d q.1+2)^i.val%(d q.1+2) else
        if i.val=q.2.1 then degree (q.1,q.2.2.1)-
          (∑ k : Fin q.2.1,q.2.2.2/(d q.1+2)^k.val%(d q.1+2)) else 0

lemma native_prefix_word_coefficient_address (N d : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ A : Word → ℕ,ComputableTidilyInPolyTime A encBits encNat ∧
      ∀ w,N (prefixCoefficientRoot w)+1 ≤ w.length →
        prefixCoefficientStage w ≤ N (prefixCoefficientRoot w) →
        degree (prefixCoefficientRoot w,prefixCoefficientRow w) ≤ d (prefixCoefficientRoot w) →
        prefixPackedAddressSpec N d degree (prefixCoefficientDecodedQuery w) (A w) := by
  obtain ⟨A,hA,hValue⟩:=native_homogeneous_prefix_address
    (fun w=>N (prefixCoefficientRoot w)) prefixCoefficientStage
    (fun w=>d (prefixCoefficientRoot w))
    (fun w=>degree (prefixCoefficientRoot w,prefixCoefficientRow w)) prefixCoefficientIndex
    (hN.comp native_prefixCoefficientRoot) native_prefixCoefficientStage
    (hd.comp native_prefixCoefficientRoot)
    (hDegree.comp (native_prefixCoefficientRoot.prod native_prefixCoefficientRow)) native_prefixCoefficientIndex
  exact ⟨A,hA,fun w=>hValue w⟩

lemma native_prefix_coefficient_addresses (N d : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ address : PrefixCoefficientQuery → ℕ,
      ComputableTidilyInPolyTime address encPrefixCoefficientQuery encNat ∧
      ∀ q,N q.1+1 ≤ q.1.length → q.2.1 ≤ N q.1 → degree (q.1,q.2.2.1) ≤ d q.1 →
        prefixPackedAddressSpec N d degree q (address q) := by
  obtain ⟨A,hA,hValue⟩:=native_prefix_word_coefficient_address N d degree hN hd hDegree
  refine ⟨fun q=>A (prefixCoefficientWorkWord q),hA.comp native_prefixCoefficientWorkWord,?_⟩
  intro q hLength hStage hBound
  let w:=prefixCoefficientWorkWord q
  let data:=prefixCoefficientDecodedQuery w
  have hDecoded : data=q:=prefixCoefficientDecodedQuery_work q
  have hLength' : N data.1+1 ≤ w.length:=by
    rw [hDecoded]
    exact hLength.trans (prefixCoefficientWorkWord_length q)
  have hStage' : data.2.1 ≤ N data.1:=by rw [hDecoded];exact hStage
  have hBound' : degree (data.1,data.2.2.1) ≤ d data.1:=by rw [hDecoded];exact hBound
  have hSpec : prefixPackedAddressSpec N d degree data (A w):=
    hValue w hLength' hStage' hBound'
  exact Eq.mp (congrArg (fun z=>prefixPackedAddressSpec N d degree z (A w)) hDecoded) hSpec
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma homogeneous_affine_coefficient_unconditional {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) R) (d : ℕ) (hp : p.IsHomogeneous d)
    (e : Fin n →₀ ℕ) :
    (MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin n=>MvPolynomial.X i)) p).coeff e=
      p.coeff (e.mapDomain Fin.castSucc+Finsupp.single (Fin.last n) (d-e.degree)) := by
  rw [homogeneous_affine_coefficient p d hp e]
  split_ifs with he
  · rfl
  · symm
    apply hp.coeff_eq_zero
    rw [map_add,Finsupp.degree_mapDomain,Finsupp.degree_single,Nat.sub_eq_zero_of_le (by omega : d ≤ e.degree),add_zero]
    omega

lemma prefix_lift_exponent_coordinates (N s d : ℕ) (hs : s ≤ N) (e : Fin s →₀ ℕ)
    (i : Fin (N+1)) :
    ((e.mapDomain Fin.castSucc+Finsupp.single (Fin.last s) (d-e.degree)).mapDomain
      (Fin.castLE (Nat.add_le_add_right hs 1))) i=
      if hi : i.val < s then e ⟨i.val,hi⟩ else
        if i.val=s then d-e.degree else 0 := by
  classical
  by_cases hi : i.val < s+1
  · let k : Fin (s+1):=⟨i.val,hi⟩
    have hIndex : Fin.castLE (Nat.add_le_add_right hs 1) k=i := Fin.ext rfl
    rw [←hIndex,Finsupp.mapDomain_apply (Fin.castLE_injective _)]
    simp only [Fin.coe_castLE]
    refine Fin.lastCases ?_ (fun j=>?_) k
    · have hZero : (e.mapDomain Fin.castSucc) (Fin.last s)=0 := by
        apply Finsupp.mapDomain_of_notMem_range
        rintro ⟨j,hj⟩
        exact Fin.castSucc_ne_last j hj
      simp only [Finsupp.add_apply,hZero,Finsupp.single_eq_same,zero_add,Fin.val_last,
        lt_self_iff_false,dite_false,ite_true]
    · rw [Finsupp.add_apply,Finsupp.mapDomain_apply (Fin.castSucc_injective s),
        Finsupp.single_apply,if_neg (Fin.castSucc_ne_last j).symm,add_zero]
      simp only [Fin.val_castSucc,dif_pos j.isLt]
  · have hRange : i ∉ Set.range (Fin.castLE (Nat.add_le_add_right hs 1)) := by
      rintro ⟨j,hj⟩
      have hh:=congrArg Fin.val hj
      have hk:=j.isLt
      simp only [Fin.coe_castLE] at hh
      omega
    rw [Finsupp.mapDomain_of_notMem_range _ _ hRange,dif_neg (by omega : ¬i.val < s),if_neg (by omega : i.val ≠ s)]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma original_homogeneous_resultant_evaluation_proof
    (F N d : Word → ℕ) (degree : Word × ℕ → ℕ)
    (mag sign den : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hMag : ComputableTidilyInPolyTime mag (encPair encBits (encPair encNat encNat)) encBits)
    (hSign : ComputableTidilyInPolyTime sign (encPair encBits (encPair encNat encNat)) encBits)
    (hDen : ComputableTidilyInPolyTime den (encPair encBits (encPair encNat encNat)) encBits)
    (hDenPositive : ∀ x k t,0 < F (den (x,(k,t)))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+442512) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 204 true++x)=F x) ∧
      ∀ (x : Word) (U : Fin (N x+1) → MvPolynomial (Fin (N x+1)) ℚ),
        N x+1 ≤ x.length →
        (∀ k,k ≤ N x → 0 < degree (x,k)) →
        (∀ k,k ≤ N x → degree (x,k) ≤ d x) →
        (∀ k,(U k).IsHomogeneous (degree (x,k.val))) →
        (∀ (k : Fin (N x+1)) (t : Fin ((d x+2)^(N x+1))),
          (if (F (sign (x,(k.val,t.val)))).testBit 0 then
            -(F (mag (x,(k.val,t.val))) : ℚ) else (F (mag (x,(k.val,t.val))) : ℚ))/
            (F (den (x,(k.val,t.val))) : ℚ)=
              (U k).coeff (Finsupp.equivFunOnFinite.symm
                (fun i=>t.val/(d x+2)^i.val%(d x+2)))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          homogeneousResultant (fun k : Fin (N x+1)=>degree (x,k.val)) U := by
  obtain ⟨address,hAddress,hAddressValue⟩:=native_prefix_coefficient_addresses N d degree hN hd hDegree
  let mag' : PrefixCoefficientQuery → Word:=fun q=>mag (q.1,(q.2.2.1,address q))
  let sign' : PrefixCoefficientQuery → Word:=fun q=>sign (q.1,(q.2.2.1,address q))
  let den' : PrefixCoefficientQuery → Word:=fun q=>den (q.1,(q.2.2.1,address q))
  have hq:=id' (encIn:=encPrefixCoefficientQuery)
  have hFields:=hq.fst'.prod (hq.snd'.snd'.fst'.prod hAddress)
  have hMag' : ComputableTidilyInPolyTime mag' encPrefixCoefficientQuery encBits:=hMag.comp hFields
  have hSign' : ComputableTidilyInPolyTime sign' encPrefixCoefficientQuery encBits:=hSign.comp hFields
  have hDen' : ComputableTidilyInPolyTime den' encPrefixCoefficientQuery encBits:=hDen.comp hFields
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hCarry,hValue⟩:=
    canonical_resultant_evaluation F N d degree mag' sign' den' j c h hBits hHeight
      hN hd hDegree hMag' hSign' hDen' (fun x s k t=>hDenPositive x k (address (x,(s,(k,t)))))
  refine ⟨G,C,D,hG,hGHeight,hGPos,hCarry,?_⟩
  intro x U hLength hPositive hBound hHomogeneous hCoefficients
  obtain ⟨V,hTop,hVH,hRestrict,hPrefixCoefficients⟩:=
    homogeneous_prefix_system_data (N x) (fun k=>degree (x,k)) U hHomogeneous
  have hOriginal : rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
      homogeneousResultant (fun k : Fin (N x+1)=>degree (x,k.val)) (V (N x)) := by
    apply hValue x V hLength hPositive hBound hVH hRestrict
    dsimp only
    intro s hs k t
    let q : PrefixCoefficientQuery:=(x,(s,(k.val,t.val)))
    have hk : k.val ≤ N x:=by have hh:=k.isLt;omega
    have hAddr:=hAddressValue q hLength hs (hBound k.val hk)
    let code : Fin ((d x+2)^(N x+1)):=⟨address q,hAddr.1⟩
    let e : Fin s →₀ ℕ:=Finsupp.equivFunOnFinite.symm (fun i=>t.val/(d x+2)^i.val%(d x+2))
    let lift : Fin (N x+1) →₀ ℕ:=
      (e.mapDomain Fin.castSucc+Finsupp.single (Fin.last s) (degree (x,k.val)-e.degree)).mapDomain
        (Fin.castLE (Nat.add_le_add_right hs 1))
    have hExponents : (Finsupp.equivFunOnFinite.symm
        (fun i : Fin (N x+1)=>code.val/(d x+2)^i.val%(d x+2)))=lift := by
      apply Finsupp.ext
      intro i
      change address q/(d x+2)^i.val%(d x+2)=lift i
      rw [show lift i=_ from prefix_lift_exponent_coordinates (N x) s (degree (x,k.val)) hs e i]
      have hh:=hAddr.2 i
      by_cases hi : i.val < s
      · simpa only [prefixPackedAddressSpec,q,e,Finsupp.coe_equivFunOnFinite_symm,Finsupp.degree_eq_sum,dif_pos hi,if_pos hi] using hh
      · simpa only [prefixPackedAddressSpec,q,e,Finsupp.coe_equivFunOnFinite_symm,Finsupp.degree_eq_sum,dif_neg hi,if_neg hi] using hh
    have hOriginalCoefficient:=hCoefficients (Fin.castLE (Nat.add_le_add_right hs 1) k) code
    rw [hExponents] at hOriginalCoefficient
    have hPrefix :
        (MvPolynomial.aeval (Fin.lastCases 1 (fun i : Fin s=>MvPolynomial.X i)) (V s k)).coeff e=
          (U (Fin.castLE (Nat.add_le_add_right hs 1) k)).coeff lift := by
      rw [hPrefixCoefficients s hs k e]
      by_cases he : e.degree ≤ degree (x,k.val)
      · rw [if_pos he]
      · rw [if_neg he]
        symm
        apply (hHomogeneous _).coeff_eq_zero
        dsimp only [lift]
        rw [Finsupp.degree_mapDomain,map_add,Finsupp.degree_mapDomain,Finsupp.degree_single,
          Nat.sub_eq_zero_of_le (by omega : degree (x,k.val) ≤ e.degree),add_zero]
        change e.degree ≠ degree (x,k.val)
        omega
    exact hOriginalCoefficient.trans hPrefix.symm
  rw [hTop] at hOriginal
  exact hOriginal
end APSCounting893.Main
end Component_3

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F N d : Word → ℕ) (degree : Word × ℕ → ℕ)
    (mag sign den : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hMag : ComputableTidilyInPolyTime mag (encPair encBits (encPair encNat encNat)) encBits)
    (hSign : ComputableTidilyInPolyTime sign (encPair encBits (encPair encNat encNat)) encBits)
    (hDen : ComputableTidilyInPolyTime den (encPair encBits (encPair encNat encNat)) encBits)
    (hDenPositive : ∀ x k t,0 < F (den (x,(k,t)))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+442512) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 204 true++x)=F x) ∧
      ∀ (x : Word) (U : Fin (N x+1) → MvPolynomial (Fin (N x+1)) ℚ),
        N x+1 ≤ x.length →
        (∀ k,k ≤ N x → 0 < degree (x,k)) →
        (∀ k,k ≤ N x → degree (x,k) ≤ d x) →
        (∀ k,(U k).IsHomogeneous (degree (x,k.val))) →
        (∀ (k : Fin (N x+1)) (t : Fin ((d x+2)^(N x+1))),
          (if (F (sign (x,(k.val,t.val)))).testBit 0 then
            -(F (mag (x,(k.val,t.val))) : ℚ) else (F (mag (x,(k.val,t.val))) : ℚ))/
            (F (den (x,(k.val,t.val))) : ℚ)=
              (U k).coeff (Finsupp.equivFunOnFinite.symm
                (fun i=>t.val/(d x+2)^i.val%(d x+2)))) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          homogeneousResultant (fun k : Fin (N x+1)=>degree (x,k.val)) U := by
  exact original_homogeneous_resultant_evaluation_proof F N d degree mag sign den j c h hBits hHeight hN hd hDegree hMag hSign hDen hDenPositive
