-- Prove2me | solution 1 for DynApproxIdx.Main.native_transport_signature_reachable_records
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T02:23:33.962099+00:00
-- url     : https://prove2.me/submissions/49b8a36d-fa55-4eff-a4e7-62b996b304e8

import Definitions.hex_d2.hex_c0.Def_DynApproxIdx_Main_NativeSignatureReachabilityTransport

open DynApproxIdx.Main DynApproxIdx.Main.NativeSignatureReachabilityTransport
open DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.SignatureProvenance
open DynApproxIdx.Main.OrderedNameTable (Table)

private theorem transport (B R top lower bigger newTop root : ℕ) (m n : ℕ→ℕ) (x : Bin)
    (placedBefore : placed B R top m root x) (wide : B ≤ bigger) (next : top ≤ newTop)
    (old : ∀j∈roots m root x,lower ≤ j) (same : Frames m n (roots m root x)) :
    placed bigger R newTop n root x ∧ roots n root x=roots m root x := by
  induction x generalizing root with
  | tip k id =>
    obtain ⟨floor,cap,words,value,fit⟩:=placedBefore
    have rootIn : root∈roots m root (.tip k id) := by simp [roots]
    have word (i : ℕ) (hi : i<13) := same root rootIn i hi
    refine ⟨⟨floor,by omega,?_,?_,fit⟩,rfl⟩
    · intro j
      rw [word j j.isLt,word 5 (by decide),word 6 (by decide)]
      exact words j
    · unfold NativeOrderedLookup.below at value ⊢
      omega
  | fork deg a b ia ib =>
    obtain ⟨floor,cap,words,left,right⟩:=placedBefore
    have rootIn : root∈roots m root (.fork deg a b) := by simp [roots]
    have word (i : ℕ) (hi : i<13) := same root rootIn i hi
    have l := ia (m (root+5)) left (fun j hj=>old j (by simp [roots,hj]))
      (fun j hj=>same j (by simp [roots,hj]))
    have r := ib (m (root+6)) right (fun j hj=>old j (by simp [roots,hj]))
      (fun j hj=>same j (by simp [roots,hj]))
    refine ⟨⟨floor,by omega,?_,?_,?_⟩,?_⟩
    · intro j
      rw [word j j.isLt,word 5 (by decide),word 6 (by decide)]
      exact words j
    · rw [word 5 (by decide)]
      exact l.1
    · rw [word 6 (by decide)]
      exact r.1
    · simp [roots,word 5 (by decide),word 6 (by decide),l.2,r.2]

private theorem bounds (B R top root : ℕ) (m : ℕ→ℕ) (x : Bin) (heap : placed B R top m root x) :
    ∀p∈roots m root x,128 ≤ p ∧ p+13 ≤ top := by
  induction x generalizing root with
  | tip k id =>
    intro p hp
    have e : p=root := by simpa [roots] using hp
    subst p
    exact ⟨heap.1,heap.2.1⟩
  | fork deg a b ia ib =>
    intro p hp
    simp only [roots,Finset.mem_insert,Finset.mem_union] at hp
    rcases hp with rfl|left|right
    · exact ⟨heap.1,heap.2.1⟩
    · exact ia _ heap.2.2.2.1 _ left
    · exact ib _ heap.2.2.2.2 _ right

theorem solution : NativeSignatureReachabilityTransport.Spec := by
  refine ⟨transport,bounds,?_⟩
  intro B R top bigger newTop r q s d t prior wide grow root same
  cases t with
  | none => exact ⟨root.trans prior,rfl⟩
  | some node =>
    have changed := transport B R top 0 bigger newTop (s.mem r) s.mem d.mem (encode node) prior wide grow (by simp) same
    change placed bigger R newTop d.mem (d.mem q) (encode node) ∧
      roots d.mem (d.mem q) (encode node)=roots s.mem (s.mem r) (encode node)
    rwa [root]
