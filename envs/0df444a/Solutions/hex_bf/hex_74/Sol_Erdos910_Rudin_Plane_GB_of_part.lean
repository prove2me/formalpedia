-- Prove2me | solution 1 for Erdos910.Rudin.Plane.GB_of_part
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:31:29.414456+00:00
-- url     : https://prove2.me/submissions/5717bf2f-7f25-419a-aa99-21030babfbf9

import Mathlib
import Definitions.hex_b2.hex_27.Def_Rudin_Continuum_L3Tools

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

section helpers

variable (U : Section Q)

theorem mem_closure_inter_open {X O : Set E} {z : E} (hz : z ∈ closure X) (hO : IsOpen O)
    (hzO : z ∈ O) : z ∈ closure (X ∩ O) := by
  rw [_root_.mem_closure_iff] at hz ⊢
  intro o ho hzo
  obtain ⟨w, ⟨hwo, hwO⟩, hwX⟩ := hz (o ∩ O) (ho.inter hO) ⟨hzo, hzO⟩
  exact ⟨w, hwo, hwX, hwO⟩

end helpers

namespace Box

variable (U : Section Q) (β : Box)

variable {U β}

end Box

section sides

variable {U : Section Q} {S : Set E} {β : Box} {A' B' : Set E}

end sides

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable {U : Section Q}
theorem solution {S : Set E} {X : Section Q} (hXG : X ∈ Q.G S) {Z : Box} {O : Set E}
    (hO : IsOpen O) (hreg : Z.reg U = X.carrier ∩ O) (he : Z.e0 U ∪ Z.e1 U ⊆ O)
    (hor : (Z.e0 U ⊆ X.end0 ∧ Z.e1 U ⊆ X.end1) ∨ (Z.e0 U ⊆ X.end1 ∧ Z.e1 U ⊆ X.end0)) :
    GB U S Z := by
  obtain ⟨hSX, AX, BX, hXAB, hd, ⟨OA, hOA, hA⟩, ⟨OB, hOB, hB⟩, h0, h1⟩ := hXG
  have hends : Z.e0 U ∪ Z.e1 U ⊆ X.ends := by
    rcases hor with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
    · exact union_subset_union h0' h1'
    · rw [Section.ends, union_comm]; exact union_subset_union h1' h0'
  refine ⟨hSX.mono_right hends, ?_⟩
  have hsplit : Z.reg U \ S = AX ∩ O ∪ BX ∩ O := by
    rw [hreg, ← union_inter_distrib_right, ← hXAB]
    ext w; simp only [mem_sdiff, mem_inter_iff]; tauto
  have hAo : ∃ O', IsOpen O' ∧ AX ∩ O = Q.I ∩ O' :=
    ⟨OA ∩ O, hOA.inter hO, by rw [hA]; ext; simp only [mem_inter_iff]; tauto⟩
  have hBo : ∃ O', IsOpen O' ∧ BX ∩ O = Q.I ∩ O' :=
    ⟨OB ∩ O, hOB.inter hO, by rw [hB]; ext; simp only [mem_inter_iff]; tauto⟩
  have hcl : ∀ {Y Y' : Set E}, Y ⊆ O → Y ⊆ Y' → Y' ⊆ closure AX → Y ⊆ closure (AX ∩ O) :=
    fun hYO hYY hY' z hz => mem_closure_inter_open (hY' (hYY hz)) hO (hYO hz)
  have hcl' : ∀ {Y Y' : Set E}, Y ⊆ O → Y ⊆ Y' → Y' ⊆ closure BX → Y ⊆ closure (BX ∩ O) :=
    fun hYO hYY hY' z hz => mem_closure_inter_open (hY' (hYY hz)) hO (hYO hz)
  have he0 : Z.e0 U ⊆ O := subset_union_left.trans he
  have he1 : Z.e1 U ⊆ O := subset_union_right.trans he
  rcases hor with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
  · exact ⟨AX ∩ O, BX ∩ O, hsplit, hd.mono inter_subset_left inter_subset_left, hAo, hBo,
      hcl he0 h0' h0, hcl' he1 h1' h1⟩
  · exact ⟨BX ∩ O, AX ∩ O, by rw [hsplit, union_comm],
      hd.symm.mono inter_subset_left inter_subset_left, hBo, hAo, hcl' he0 h0' h1,
      hcl he1 h1' h0⟩
