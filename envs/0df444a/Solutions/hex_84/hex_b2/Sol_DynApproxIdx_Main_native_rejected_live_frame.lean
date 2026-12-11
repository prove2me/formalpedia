-- Prove2me | solution 1 for DynApproxIdx.Main.native_rejected_live_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T08:15:52.78854+00:00
-- url     : https://prove2.me/submissions/a7b505d0-3fb1-4678-836e-d0a48380a8d9

import Definitions.hex_be.hex_83.Def_DynApproxIdx_Main_NativeRejectedLiveFrame
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame

open DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeRejectedLiveFrame
open DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.NativeLetterIngress (rootAt highAt)
open DynApproxIdx.Main.NativeEnterRejectedMode (width middle descriptor scratch)

private theorem rootMove {B R top p : ℕ} {s u : NatState} {x : Option Bin}
    (same : ∀j,161 ≤ j → j < top → u.mem j=s.mem j) (r : rootAt B R top s p x) (h : highAt s p x) :
    rootAt B R top u p x ∧ highAt u p x := by
  cases x with
  | none => exact ⟨r,trivial⟩
  | some b =>
    have moved := native_preserve_signature_heap_frame B R top 161 B top p s u b r le_rfl le_rfl
      (fun j hj => by have := h j hj;omega) same
    refine ⟨moved.1,?_⟩
    intro j hj
    change j∈SignatureProvenance.roots u.mem p b at hj
    exact h j (by rw [←moved.2];exact hj)

theorem solution : NativeRejectedLiveFrame.Spec := by
  intro R U inv B top t L old T s d live topInv same
  have descInv := live.scale.2.1
  have namesU := live.arena.2.2
  unfold descriptor at descInv
  have keep (j : ℕ) (lo : 128 ≤ j) (hi : j < inv+U) (nc : j≠FixedScaleController.header+2) : d.mem j=s.mem j :=
    same j lo hi nc
  have hdr (j : ℕ) (lo : 128 ≤ j) (hi : j ≤ 160) (nc : j≠130) : d.mem j=s.mem j :=
    keep j lo (by omega) (by simp [FixedScaleController.header];omega)
  have below (j : ℕ) (lo : 161 ≤ j) (hi : j < top) : d.mem j=s.mem j :=
    keep j (by omega) (by omega) (by simp [FixedScaleController.header];omega)
  have d137 := hdr 137 (by omega) (by omega) (by omega)
  have d160 := hdr 160 (by omega) (by omega) (by omega)
  have dict := rootMove below live.dict.1 live.dict.2
  have tree := rootMove below live.tree.1 live.tree.2
  rw [←d137] at dict
  rw [show FixedScaleController.directory=160 from rfl,←d160] at tree
  exact {
    scale := live.scale
    arena := live.arena
    config := by
      rw [show FixedScaleController.directory=160 from rfl,d160]
      intro j hj
      have j8 : j < 8 := by simpa [NativeEnterRejectedMode.config] using hj
      rw [hdr _ (by simp [NativeFallbackEditFrame.base];omega) (by simp [NativeFallbackEditFrame.base];omega)
        (by simp [NativeFallbackEditFrame.base];omega)]
      exact live.config j hj
    flag := (hdr _ (by simp [NativeRejectedHardQuery.flagCell,FixedScaleController.header])
      (by simp [NativeRejectedHardQuery.flagCell,FixedScaleController.header])
      (by simp [NativeRejectedHardQuery.flagCell,FixedScaleController.header])).trans live.flag
    cursor := ⟨(hdr 136 (by omega) (by omega) (by omega)).trans live.cursor.1,
      (hdr 138 (by omega) (by omega) (by omega)).trans live.cursor.2.1,
      (hdr _ (by simp [FixedScaleController.header]) (by simp [FixedScaleController.header])
        (by simp [FixedScaleController.header])).trans live.cursor.2.2.1,
      (hdr _ (by simp [FixedScaleController.header]) (by simp [FixedScaleController.header])
        (by simp [FixedScaleController.header])).trans live.cursor.2.2.2⟩
    dict := dict
    model := live.model
    tree := tree
    sound := live.sound
    text := live.text
    inverse := fun id a h => by
      have := live.model.2.2.1
      have bound : id < L.length := (List.getElem?_eq_some_iff.mp h).1
      rw [keep _ (by omega) (by omega) (by simp [FixedScaleController.header];omega)];exact live.inverse id a h
    widths := fun j x h => by
      have bound : j < L.length := (List.getElem?_eq_some_iff.mp h).1
      rw [keep _ (by unfold width;omega) (by unfold width;omega) (by simp [FixedScaleController.header];unfold width;omega)]
      exact live.widths j x h
    raw := live.raw }
