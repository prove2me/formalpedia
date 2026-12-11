-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_exact_rejected_query_from_live_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:04:08.860621+00:00
-- url     : https://prove2.me/submissions/ec7f92cd-0c90-4e3a-8350-4ae8f9e76210

import Definitions.hex_ce.hex_97.Def_DynApproxIdx_Main_NativeReadyRejectedQuery
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeReadyRejectedQuery DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeFallbackEditFrame (base)
open DynApproxIdx.Main.NativeEnterRejectedMode (pattern snapshot scratch config)
open DynApproxIdx.Main.NativeLetterIngress (rootAt highAt)
open DynApproxIdx.Main.SignatureArena (Bin)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

theorem solution : NativeReadyRejectedQuery.Spec := by
  intro R U B top inv root k x names P T tail κ s ready
  obtain ⟨large,highInv,treeLo,invLen,pLen,tLen,space⟩:=ready.layout
  obtain ⟨rootFit,kFit,pathsFit⟩:=ready.fits
  have aLow : 128 ≤ pattern U inv := by unfold pattern;omega
  have aEnd : pattern U inv+P.length ≤ snapshot U inv := by unfold pattern snapshot;omega
  have bEnd : snapshot U inv+T.length ≤ scratch U inv := by unfold snapshot scratch;omega
  have bInv : inv+names.length ≤ snapshot U inv := by unfold snapshot;omega
  have cfg : wordsAt s.mem base [pattern U inv,snapshot U inv,scratch U inv,root,inv] := by
    intro i hi
    have lt : i < 5 := hi
    have got := ready.configWords i (by change i < 8;omega)
    interval_cases i <;> exact got
  constructor
  · refine ⟨⟨by decide,by change 146 < R;unfold scratch at space;omega⟩,⟨aLow,by omega⟩,cfg,ready.registers,?_,
      ready.supplied,ready.rawWords.1⟩
    intro j h
    simp at h
    unfold pattern snapshot scratch at *
    omega
  · intro u args patAddr textAddr tempAddr treeAddr inverseAddr mode words changes
    have same (j : ℕ) (lo : 128 ≤ j) (hi : j < pattern U inv) : u.mem j=s.mem j :=
      changes j (by simp [NativeFallbackQueryInput.scratch];omega) (.inl hi)
    have tree : rootAt B R top u root x := by
      cases x with
      | none => exact ready.tree
      | some x =>
        exact (native_preserve_signature_heap_frame B R top 161 B top root s u x ready.tree le_rfl le_rfl ready.treeHigh
          (fun j lo hi=>same j (by omega) (by unfold pattern;omega))).1
    have invImage : NativeLetterIngress.inverseAt inv u.mem names := by
      intro id letter lookup
      have idx := (List.getElem?_eq_some_iff.mp lookup).choose
      exact (same _ (by omega) (by unfold pattern;omega)).trans (ready.inverse id letter lookup)
    refine ⟨⟨by unfold snapshot;omega,highInv,bInv,by unfold snapshot;omega,by omega,tree,ready.spellsText,
      invImage,ready.rawWords.2,treeAddr,inverseAddr,textAddr,args.text⟩,args,tempAddr,patAddr,mode,aLow,aEnd,bEnd,
      space,kFit,pathsFit,ready.rawWords.1,words⟩
