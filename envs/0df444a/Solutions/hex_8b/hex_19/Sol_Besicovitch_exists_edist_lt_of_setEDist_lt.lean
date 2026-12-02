-- Prove2me | solution 1 for Besicovitch.exists_edist_lt_of_setEDist_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:24.729389+00:00
-- url     : https://prove2.me/submissions/cd78c3c9-7c92-424c-9087-f79d8a32807c

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Besicovitch
variable {X : Type*} [PseudoEMetricSpace X] {s t : Set X}
namespace Besicovitch
theorem _root_.solution {r : ℝ≥0∞} (h : setEDist s t < r) :
    ∃ x ∈ s, ∃ y ∈ t, edist x y < r := by
  rw [setEDist, iInf_lt_iff] at h
  obtain ⟨x, hx⟩ := h
  rw [iInf_lt_iff] at hx
  obtain ⟨hxs, hx⟩ := hx
  rw [iInf_lt_iff] at hx
  obtain ⟨y, hy⟩ := hx
  rw [iInf_lt_iff] at hy
  obtain ⟨hyt, hy⟩ := hy
  exact ⟨x, hxs, y, hyt, hy⟩
end Besicovitch
