-- Prove2me | solution 1 for DynApproxIdx.Main.native_transport_raw_base_edit_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:00:37.483389+00:00
-- url     : https://prove2.me/submissions/4c000119-b1f9-4e33-8eca-386b1ec671ff

import Definitions.hex_8e.hex_b1.Def_DynApproxIdx_Main_NativeRawBaseEditFrame
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeRawBaseEditFrame DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.FixedScaleController (header directory)
open DynApproxIdx.Main.SignatureArena (Bin placed)
open DynApproxIdx.Main.SignatureProvenance (roots)
open DynApproxIdx.Main.NativeLetterIngress (rootAt highAt)

private theorem moveTrees {R B top p : ℕ} {s d : NatState} {x : Option Bin}
    (shape : rootAt B R top s p x) (hi : highAt s p x)
    (hep : ∀j,160 < j → d.mem j=s.mem j) :
    rootAt B R top d p x ∧ highAt d p x := by
  cases x with
  | none => exact ⟨shape,trivial⟩
  | some x =>
    obtain ⟨placed,carry⟩:=native_preserve_signature_heap_frame B R top 161 B top p s d x shape
      le_rfl le_rfl hi (fun j low _=>hep j low)
    exact ⟨placed,fun j atNode=>hi j (carry ▸ atNode)⟩

private theorem rootBound {R B top p : ℕ} {s : NatState} {x : Option Bin}
    (above : 0 < R) (topBound : top < R) (image : rootAt B R top s p x) : p<R := by
  cases x with
  | none =>
    change p=0 at image
    simpa [image] using above
  | some x =>
    change placed B R top s.mem p x at image
    unfold placed at image
    have := image.2.1
    omega

theorem solution : NativeRawBaseEditFrame.Spec := by
  intro R B top wb rb i id t L e old T s d aboveW aboveI fit image keep
  obtain ⟨atTop,atLength,radix,raw,highRaw,sound,spell,names,inverse,widths,dict,highDict⟩:=image
  have above : ∀j,160<j → d.mem j=s.mem j := fun j h=>keep j (.inl h)
  have equalRoot : d.mem directory=s.mem directory := keep _ (.inr (by simp))
  have equalDict : d.mem (header+9)=s.mem (header+9) := keep _ (.inr (by simp))
  obtain ⟨outTree,hTree⟩:=moveTrees raw highRaw above
  obtain ⟨outDict,hDict⟩:=moveTrees dict highDict above
  refine ⟨⟨(keep _ (.inr (by simp))).trans atTop,(keep _ (.inr (by simp))).trans atLength,
    (keep _ (.inr (by simp))).trans radix,equalRoot.symm ▸ outTree,equalRoot.symm ▸ hTree,sound,spell,names,
    (fun j k h=>(above _ (by omega)).trans (inverse j k h)),
    (fun j k h=>(above _ (by omega)).trans (widths j k h)),equalDict.symm ▸ outDict,equalDict.symm ▸ hDict⟩,?_⟩
  rw [equalRoot]
  exact rootBound (by omega) (by omega) raw
