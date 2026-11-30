-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.uSplit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:50:45.839679+00:00
-- url     : https://prove2.me/submissions/54241974-7be9-4dd8-b738-c8d08e9470eb

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Theorems.hex_69.hex_9e.Thm_PositivityTheory_RgUd_Form_U_Atom_split_c
import Theorems.hex_6e.hex_24.Thm_PositivityTheory_RgUd_Form_U_Atom_split_eq
import Theorems.hex_99.hex_d9.Thm_Formalism_HN_PlaceDecomposition_split_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir Filter Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Atom
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.U.Atom
theorem _root_.solution : USplit k := by
  intro ψ hψ hψ1 m N h V _ _ π hπ s B B₀ B' A₀ hL hA₀ hat hd
  obtain ⟨hpsd, -, hmir⟩ := hL
  exact ⟨fun h0 => split_eq hψ hπ hpsd hmir hψ1 hA₀ hat hd h0,
    fun c hc ⟨v, hv⟩ => split_c hψ hπ hpsd hmir hψ1 hat hd c hc v hv⟩
end PositivityTheory.RgUd.Form.U.Atom
