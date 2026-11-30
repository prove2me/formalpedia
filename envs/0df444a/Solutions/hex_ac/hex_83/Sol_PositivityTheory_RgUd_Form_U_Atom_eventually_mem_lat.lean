-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.eventually_mem_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:09:16.201755+00:00
-- url     : https://prove2.me/submissions/6879cbaa-4897-4318-bfd5-2535ca297f10

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Theorems.hex_cf.hex_c1.Thm_PositivityTheory_RgUd_Form_U_Atom_exists_lat_mem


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
theorem _root_.solution (m : ℕ) (x : Fin (m + 1) → k) :
    ∀ᶠ A : {A : AddSubgroup (Fin (m + 1) → k) // IsLat A} in atTop, x ∈ A.1 := by
  obtain ⟨A, h1, h2, hx⟩ := exists_lat_mem (k := k) (m + 1) x
  exact eventually_atTop.2 ⟨⟨A, h1, h2⟩, fun B hB => hB hx⟩
end PositivityTheory.RgUd.Form.U.Atom
