-- Prove2me | solution 1 for DynApproxIdx.Main.native_preserve_partitioned_query_dictionary_scope
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T02:35:12.483582+00:00
-- url     : https://prove2.me/submissions/794b33b0-5bba-46e5-af71-7dd555b3509a

import Definitions.hex_a3.hex_2c.Def_DynApproxIdx_Main_NativeQueryDictionaryScope
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records

open DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.SignatureArena DynApproxIdx.Main.SignatureProvenance
open DynApproxIdx.Main.NativeQueryDictionaryScope

private theorem nodesBound (B R top r : ℕ) (s : NatState) (t : OrderedNameTable.Table)
    (heap : optionPlaced B R top s r t) : ∀p∈optional s r t,128 ≤ p ∧ p+13 ≤ top := by
  cases t with
  | none=>intro p hp;exact (Finset.notMem_empty _ hp).elim
  | some x=>exact native_transport_signature_reachable_records.2.1 B R top (s.mem r) s.mem (encode x) heap

theorem solution : NativeQueryDictionaryScope.Spec := by
  refine ⟨?_,?_,?_⟩
  · intro permanent transient B R top dst src t s d placed within ptr same
    have regions : NativeSignatureReachabilityTransport.Frames s.mem d.mem (optional s src t) := by
      intro p hp j hj
      have ⟨lo,cap⟩:=nodesBound B R top src s t placed p hp
      exact same _ (by omega) ((within p hp).elim (fun h=>.inl (by omega)) (fun h=>.inr ⟨by omega,by omega⟩))
    obtain ⟨resident,sameNodes⟩:=native_transport_signature_reachable_records.2.2 B R top B top src dst s d t placed
      le_rfl le_rfl ptr regions
    exact ⟨resident,fun p hp=>within p (sameNodes ▸ hp)⟩
  · intro permanent transient top src dst old new s d low known grows j hj
    by_cases earlier : j < top
    · exact known j (grows j hj earlier)
    · exact .inr (by omega)
  · intro permanent transient B R src t s before p hp
    exact .inl (nodesBound B R permanent src s t before p hp).2
