-- Prove2me | solution 1 for Erdos910.Rudin.inter_separator_nonempty_of_isPreconnected
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:28:22.151497+00:00
-- url     : https://prove2.me/submissions/412bc10e-bf28-41f7-8342-dd1f1e2d1cdc

import Mathlib
import Definitions.hex_8a.hex_a2.Def_Rudin_Separators

open Set Topology
open Erdos910
open Erdos910.Rudin
variable {E : Type*} [TopologicalSpace E]
theorem solution {K N F : Set E} (hN : IsPreconnected N)
    (hNK : N ⊆ K) (hdense : K ⊆ closure N) (hF : IsSeparator K F) : (N ∩ F).Nonempty := by
  obtain ⟨-, -, U, V, hU, hV, hUV, hcov, ⟨y, ⟨hyK, -⟩, hyU⟩, ⟨z, ⟨hzK, -⟩, hzV⟩⟩ := hF
  by_contra hNF
  rw [not_nonempty_iff_eq_empty] at hNF
  have hsub : N ⊆ U ∪ V := fun x hx =>
    hcov ⟨hNK hx, fun hxF => (eq_empty_iff_forall_notMem.1 hNF) x ⟨hx, hxF⟩⟩
  have hNU : (N ∩ U).Nonempty := (mem_closure_iff.1 (hdense hyK) U hU hyU).mono fun _ h => ⟨h.2, h.1⟩
  have hNV : (N ∩ V).Nonempty := (mem_closure_iff.1 (hdense hzK) V hV hzV).mono fun _ h => ⟨h.2, h.1⟩
  obtain ⟨x, -, hxU, hxV⟩ := hN U V hU hV hsub hNU hNV
  exact hUV.le_bot ⟨hxU, hxV⟩
