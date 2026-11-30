-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.uAtom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:50:43.131019+00:00
-- url     : https://prove2.me/submissions/3f19ff8f-d4d3-4bb0-b2dd-0269088e0a5f

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Theorems.hex_2c.hex_b8.Thm_PositivityTheory_RgUd_Form_U_Atom_isAtom_atomForm
import Theorems.hex_09.hex_3d.Thm_PositivityTheory_RgUd_Form_U_Atom_atom_le
import Theorems.hex_de.hex_aa.Thm_PositivityTheory_RgUd_Form_U_Atom_atom_isPsd
import Theorems.hex_3e.hex_e4.Thm_PositivityTheory_RgUd_Form_U_Atom_atom_kills_derKer
import Theorems.hex_75.hex_28.Thm_PositivityTheory_RgUd_Form_U_Atom_atom_gl
import Theorems.hex_28.hex_48.Thm_PositivityTheory_RgUd_Form_U_Atom_atom_mir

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
theorem _root_.solution : UAtom k := by
  intro ψ hψ hψ1 m N h V _ _ π hπ s B hL
  obtain ⟨hpsd, hkill, hmir⟩ := hL
  exact ⟨atomForm hπ hpsd hmir, isAtom_atomForm hπ hpsd hmir, atom_isPsd hπ hpsd hmir, atom_le hπ hpsd hmir,
    atom_kills_derKer hπ hpsd hmir ψ hkill, atom_gl hπ hpsd hmir, atom_mir hπ hpsd hmir⟩
end PositivityTheory.RgUd.Form.U.Atom
