-- Prove2me | solution 1 for PaperI.le_fracPackingNumber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:51:28.49064+00:00
-- url     : https://prove2.me/submissions/33f128b4-147f-4be2-b2b0-8017e700ceb3

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Theorems.hex_c5.hex_07.Thm_PaperI_packing_le_cover
public import Theorems.hex_5e.hex_87.Thm_PaperI_isFracTriangleCover_one

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
namespace PaperI
theorem _root_.solution {w : Finset V → ℝ} (hw : IsFracTrianglePacking G w) :
    ∑ t ∈ G.cliqueFinset 3, w t ≤ fracPackingNumber G :=
  le_csSup ⟨∑ e : Sym2 V, (fun _ => (1 : ℝ)) e, by
    rintro _ ⟨w', hw', rfl⟩
    exact packing_le_cover G hw' (isFracTriangleCover_one G)⟩ ⟨w, hw, rfl⟩
end PaperI
