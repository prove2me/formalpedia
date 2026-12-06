-- Prove2me | solution 1 for ssc_ham_hierarchy_network
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:45:10.014257+00:00
-- url     : https://prove2.me/submissions/c4362976-3657-4445-a8e9-acaa926dea59

import Definitions.hex_75.hex_22.Def_SscTourWitness
import Definitions.hex_32.hex_36.Def_SscTourNative
import Theorems.hex_32.hex_d9.Thm_ssc_polynomial_subset_decoder
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic

open Ssc.D1
open Ssc Ssc.TourHierarchy Ssc.TourPool Ssc.TourFields Ssc.TourSelection Ssc.TourGate Ssc.TourWitness

set_option maxHeartbeats 1600000

private theorem subsetEncoder : Encoder := by
  intro n k T card
  let A := T.image Fin.val
  have sub : A⊆Finset.range n := by
    rintro a ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr v.isLt
  have cnt : A.card=k := (Finset.card_image_of_injective _ Fin.val_injective).trans card
  obtain ⟨w,len,read⟩ := ssc_polynomial_subset_decoder.2 n k A sub cnt
  exact ⟨w,len,(congrArg (SetMask.read n) read).trans (CoverPiece.readBitmap n T)⟩

private theorem sizes {h : ℕ} (E : Arcs (vertices h)) (z : ℕ) (w : List Bool) {i : ℕ} (hi : i≤h) (p q : ℕ) :
    TourFields.sizeOf (key (vertices h) h z (TourReach.word E) w) i p q=TourPart.amount (domain E i) z p q := by
  let N := vertices h
  let k := key N h z (TourReach.word E) w
  calc
    _ = SetMask.tally (N*(N*N)) (TourPool.flag N z h i p q (TourReach.word E)) := by
      simp only [TourFields.sizeOf,TourFields.count,TourFields.flag,nKey,zKey,hKey,dKey,N]
    _ = (pool N z h i p q (TourReach.word E)).card := WordCode.WordSelection.cardinal ..
    _ = _ := TourPart.cap E hi z p q

private theorem validSuccess (k : List Bool) : TourNative.success k=true ↔
    TourQuota.valid k=true ∧ 0<PredicateNetwork.count gate (network k (TourNative.scale k)) := by
  by_cases e : TourQuota.valid k=true <;> simp [TourNative.success,TourNative.chosen,e]

private theorem witnesses (k : List Bool) : TourNative.success k=true ↔
    TourQuota.valid k=true ∧ ∃x : Fin (GridPorts.total (TourFields.z k) (wire k))→Bool,
      (∀p,leftGate k p.val (rowBits k x p)=true) ∧ ∀q,rightGate k q.val (colBits k x q)=true := by
  rw [validSuccess,PredicateNetwork.positive]
  apply and_congr_right
  intro _
  exact exists_congr (fun x=>checks k (TourNative.scale k) x)

attribute [local irreducible] TourFields.picked TourFields.sizeOf TourFields.width TourGate.network TourGate.gate TourNative.scale TourNative.chosen TourSelection.projection TourQuota.valid TourNative.success


theorem solution {h z : ℕ} (E : Arcs (vertices h)) (hz : 0<z) :
    Hamiltonian E ↔ ∃j<2^TourQuota.guessWidth (vertices h) h z,
      TourNative.success (key (vertices h) h z (TourReach.word E)
        (AssignmentTask.cursor (TourQuota.guessWidth (vertices h) h z) j))=true := by
  classical
  let N := vertices h
  let W := TourQuota.guessWidth N h z
  let alu : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p (fun _=>[])
  constructor
  · intro tour
    obtain ⟨p,root,path,close⟩ := (RootTour.path E (r:=0)).2 tour
    let Z := layer (TourWalk.atPos p) h
    let C := complete E p root path close
    let r (i : ℕ) := TourPart.amount (Z i) z
    have valid := TourPart.trueQuotas E hz p C
    have small (i : ℕ) (hi : i≤h) (a : ℕ) (ha : a<z) (b : ℕ) (hb : b<z) : r i a b≤N := by
      exact (TourQuota.bounded valid hi ha hb).trans ((Nat.pow_le_pow_right (by decide : 0<2) (by omega : h-i≤h+1)).trans (Nat.le_succ _))
    obtain ⟨j,hj,reads⟩ := TourQuota.tuple r hz small
    let w := AssignmentTask.cursor W j
    let k := key N h z (TourReach.word E) w
    have n_ : n k=N := nKey ..
    have h_ : height k=h := hKey ..
    have z_ : TourFields.z k=z := zKey ..
    have rs (i : ℕ) (hi : i≤h) (p : ℕ) (hp : p<z) (q : ℕ) (hq : q<z) : quota k i p q=r i p q := by
      simpa only [quota,k,nKey,zKey,gKey] using reads i hi p hp q hq
    have atI (i : ℕ) (hi : i≤h) : (∀p<z,∀q<z,quota k i p q=r i p q) := rs i hi
    have row (i : ℕ) (hi : i≤h) (a : ℕ) (ha : a<z) :
        GridPorts.rowSize z (quota k i) a=GridPorts.rowSize z (r i) a := Segments.offsetEq (rs i hi a ha)
    have vkey : TourPart.Valid N h z (TourFields.sizeOf k) (quota k) := by
      intro i hi
      obtain ⟨caps,sum,rowMax,colMax⟩ := valid i hi
      refine ⟨fun a ha b hb=>?_,?_,fun a ha=>(row i hi a ha).le.trans (rowMax a ha),?_⟩
      · rw [rs i hi a ha b hb,sizes E z w hi];exact caps a ha b hb
      · exact (Segments.offsetEq (row i hi)).trans sum
      · intro q hq;exact (Segments.offsetEq (fun a ha=>rs i hi a ha q hq)).le.trans (colMax q hq)
    have inDom (i : ℕ) (hi : i≤h) : Z i⊆domain E i := fun t ht=>(memDomain hi E t).2 (C.domain i hi t ht)
    have counts : ∀i≤height k,∀a<TourFields.z k,∀b<TourFields.z k,(wanted k i a b (codes (Z i))).card=quota k i a b := by
      rw [h_,z_]
      intro i hi a ha b hb
      rw [cardWanted,cut hi E z a b w (Z i) (inDom i hi),codeSize,rs i hi a ha b hb];rfl
    obtain ⟨xs,len,raw⟩ := pack subsetEncoder k (fun i=>codes (Z i)) counts
    obtain ⟨x,loc,cell⟩ := bitsOf k xs len
    have proj := projectionEq E z hz w Z inDom (actual k x) (by
      intro i hi a ha b hb t
      have aa : a<TourFields.z k := z_.symm ▸ ha
      have bb : b<TourFields.z k := z_.symm ▸ hb
      rw [cell a aa b bb];exact raw i (h_.symm ▸ hi) a aa b bb t)
    refine ⟨j,hj,(witnesses k).2 ⟨(TourQuota.validIff E z w).2 vkey,x,loc,?_⟩⟩
    intro g
    apply (rightIff k n_ h_ (z_.symm ▸ hz) x loc g).2
    unfold TourLocal.Local
    intro v hv
    have local_ := TourLocal.fromHierarchy (z:=TourFields.z k) C g.val v hv
    refine ⟨?_,?_⟩
    · rw [proj 0 (Nat.zero_le _)];exact local_.1
    · intro i hi;rw [proj (i+1) hi,proj i hi.le];exact local_.2 i hi
  · rintro ⟨j,_,accepted⟩
    let w := AssignmentTask.cursor W j
    let k := key N h z (TourReach.word E) w
    have n_ : n k=N := nKey ..
    have h_ : height k=h := hKey ..
    have z_ : TourFields.z k=z := zKey ..
    obtain ⟨vk,x,loc,read⟩ := (witnesses k).1 accepted
    let Z := projection N k (actual k x)
    have dom (i : ℕ) (hi : i≤h) (t) (ht : t∈Z i) := (memDomain hi E t).1 (chosenFlag E hi z w _ _ ht)
    have all_ (g : ℕ) (hg : g<z) : TourLocal.Local Z h z g := by
      let l : Fin (TourFields.z k) := ⟨g,z_.symm ▸ hg⟩
      have local_ := (rightIff k n_ h_ (z_.symm ▸ hz) x loc l).1 (read l)
      exact z_ ▸ local_
    exact sound (TourLocal.toHierarchy E Z hz (rootFound alu E z w ((TourQuota.validIff E z w).1 vk) x) dom all_)
