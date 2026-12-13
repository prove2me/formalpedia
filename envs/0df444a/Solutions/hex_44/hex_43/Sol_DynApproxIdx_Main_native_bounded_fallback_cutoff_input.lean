-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_cutoff_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T20:49:28.184164+00:00
-- url     : https://prove2.me/submissions/b05f05b1-a516-40d3-8211-24780428ba42

import Definitions.hex_d1.hex_4e.Def_DynApproxIdx_Main_NativeBoundedFallbackCutoffInput

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackCutoffInput
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (Input)
open DynApproxIdx.Main.NativeQueryPatternCutoff (Input)

theorem solution : NativeBoundedFallbackCutoffInput.Spec := by
  intro R frame a b tmp root inv k n κ P tail s h
  have hFrame : 128≤frame ∧ frame+5<R := h.frameBounds
  have hn : n<R := by
    have hv := h.values n (by simp)
    exact hv
  have hk : k<R := by
    have hv := h.values k (by simp)
    exact hv
  exact ⟨⟨by omega,hn,hk⟩,⟨h.encoded.2.1,h.encoded.2.2.1,h.encoded.2.2.2⟩⟩
