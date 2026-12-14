-- Prove2me | solution 1 for DynApproxIdx.Main.native_ready_rejected_query_snapshot_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T23:20:31.345471+00:00
-- url     : https://prove2.me/submissions/5907d807-af1a-4710-ae25-fc5a44823ba1

import Definitions.hex_24.hex_11.Def_DynApproxIdx_Main_NativeReadyRejectedQuerySnapshotFrame
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame

namespace DynApproxIdx.Main
open RangeTree.RAM SignatureArena
open NativeReadyRejectedQuerySnapshotFrame
open NativeLetterIngress (rootAt highAt inverseAt)
open NativeRawSearch (Args)
open NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeEnterRejectedMode (pattern snapshot scratch)


end DynApproxIdx.Main

open DynApproxIdx.Main
open DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.NativeReadyRejectedQuerySnapshotFrame
open DynApproxIdx.Main.NativeLetterIngress (rootAt highAt inverseAt)
open DynApproxIdx.Main.NativeRawSearch (Args)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeEnterRejectedMode (pattern snapshot scratch)

theorem solution : DynApproxIdx.Main.NativeReadyRejectedQuerySnapshotFrame.Spec := by
  intro R U B top inv root k x names P T tail κ s ready u args pbase snapbase tmpbase rootreg invreg mode words highFrame
  obtain ⟨large,highInv,treeLo,invLen,pLen,tLen,space⟩ := ready.layout
  obtain ⟨rootFit,kFit,pathsFit⟩ := ready.fits
  have aLow : 128 ≤ pattern U inv := by unfold pattern;omega
  have aEnd : pattern U inv+P.length ≤ snapshot U inv := by unfold pattern snapshot;omega
  have bEnd : snapshot U inv+T.length ≤ scratch U inv := by unfold snapshot scratch;omega
  have bInv : inv+names.length ≤ snapshot U inv := by unfold snapshot;omega
  have same (j : ℕ) (lo : 128 ≤ j) (hi : j < pattern U inv) : u.mem j=s.mem j :=
    highFrame j lo (.inl hi)
  have tree : rootAt B R top u root x := by
    cases x with
    | none => exact ready.tree
    | some z =>
      exact (native_preserve_signature_heap_frame B R top 161 B top root s u z ready.tree le_rfl le_rfl
        ready.treeHigh (fun j lo hi=>same j (by omega) (by unfold pattern at *;omega))).1
  have invImage : NativeLetterIngress.inverseAt inv u.mem names := by
    intro id letter lookup
    have idx := (List.getElem?_eq_some_iff.mp lookup).choose
    exact (same _ (by omega) (by unfold pattern at *;omega)).trans (ready.inverse id letter lookup)
  have src : NativeRawSnapshot.Source R B top root inv (snapshot U inv) x names T u := by
    refine ⟨by unfold snapshot;omega,highInv,bInv,by unfold snapshot;omega,?_,tree,ready.spellsText,
      invImage,ready.rawWords.2,rootreg,invreg,snapbase,args.text⟩
    have hScratch := space
    unfold scratch snapshot at *
    omega
  exact ⟨src,args,tmpbase,pbase,mode,aLow,aEnd,bEnd,space,kFit,pathsFit,ready.rawWords.1,words⟩
