-- Prove2me | solution 1 for DynApproxIdx.Main.native_preserve_signature_heap_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:51:23.705727+00:00
-- url     : https://prove2.me/submissions/e5349e86-fcc6-49fc-9310-5c38c37e19f4

import Definitions.hex_c8.hex_2c.Def_DynApproxIdx_Main_NativeSignatureHeapFrame

open DynApproxIdx.Main DynApproxIdx.Main.NativeSignatureHeapFrame DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.SignatureArena (Bin placed)
open DynApproxIdx.Main.SignatureProvenance (roots)
open DynApproxIdx.Main.NativeOrderedLookup (below)

theorem solution : NativeSignatureHeapFrame.Spec := by
  intro B R top lower bigger newTop root u v x old radix growth addresses unchanged
  induction x generalizing root with
  | tip a n =>
    obtain ⟨floor,fit,words,range,nFit⟩:=old
    have low : lower ≤ root := by apply addresses; simp [roots]
    have same (i : ℕ) (bound : i<13) : v.mem (root+i)=u.mem (root+i) := unchanged _ (by omega) (by omega)
    refine ⟨⟨floor,fit.trans growth,?_,⟨range.1.trans_le radix,range.2.1.trans_le radix,range.2.2.trans_le radix⟩,nFit⟩,rfl⟩
    · intro i
      rw [same _ i.isLt,same 5 (by decide),same 6 (by decide)]
      exact words i
  | fork ar a b ihA ihB =>
    obtain ⟨floor,fit,words,oldA,oldB⟩:=old
    have low : lower ≤ root := by apply addresses; simp [roots]
    have same (i : ℕ) (bound : i < 13) : v.mem (root+i)=u.mem (root+i) := unchanged _ (by omega) (by omega)
    have rootA : ∀j∈roots u.mem (u.mem (root+5)) a,lower≤j := by
      intro j member
      exact addresses _ (by simp only [roots,Finset.mem_insert,Finset.mem_union];exact Or.inr (Or.inl member))
    have rootB : ∀j∈roots u.mem (u.mem (root+6)) b,lower≤j := by
      intro j member
      exact addresses _ (by simp only [roots,Finset.mem_insert,Finset.mem_union];exact Or.inr (Or.inr member))
    obtain ⟨shapeA,rootsA⟩:=ihA _ oldA rootA
    obtain ⟨shapeB,rootsB⟩:=ihB _ oldB rootB
    refine ⟨⟨floor,fit.trans growth,?_,?_,?_⟩,?_⟩
    · intro i
      rw [same _ i.isLt,same 5 (by decide),same 6 (by decide)]
      exact words i
    · rwa [same 5 (by decide)]
    · rwa [same 6 (by decide)]
    · simp only [roots,same 5 (by decide),same 6 (by decide),rootsA,rootsB]
