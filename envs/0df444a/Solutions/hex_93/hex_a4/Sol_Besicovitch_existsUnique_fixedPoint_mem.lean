-- Prove2me | solution 1 for Besicovitch.existsUnique_fixedPoint_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:53:18.927584+00:00
-- url     : https://prove2.me/submissions/0a214a1f-6c26-473d-baf1-e7c565154d23

module
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk

set_option autoImplicit false
@[expose] public section
public section
open Function NNReal Set
open Besicovitch
variable {E : Type*} [MetricSpace E] {K : ℝ≥0} {T : E → E} {box : Set E}
namespace Besicovitch
theorem _root_.solution (hbox : box.Nonempty) (hcomplete : IsComplete box)
    (hmaps : MapsTo T box box)
    (hcontract : ContractingWith K (hmaps.restrict T box box)) :
    ∃! x, x ∈ box ∧ IsFixedPt T x := by
  obtain ⟨x, hx⟩ := hbox
  obtain ⟨y, hy, hy_fixed, -, -⟩ :=
    hcontract.exists_fixedPoint' hcomplete hmaps hx (edist_ne_top x (T x))
  refine ⟨y, ⟨hy, hy_fixed⟩, ?_⟩
  intro z hz
  let y' : box := ⟨y, hy⟩
  let z' : box := ⟨z, hz.1⟩
  have hy' : IsFixedPt (hmaps.restrict T box box) y' := by
    apply Subtype.ext
    exact hy_fixed
  have hz' : IsFixedPt (hmaps.restrict T box box) z' := by
    apply Subtype.ext
    exact hz.2
  exact congrArg Subtype.val (hcontract.fixedPoint_unique' hz' hy')
end Besicovitch
