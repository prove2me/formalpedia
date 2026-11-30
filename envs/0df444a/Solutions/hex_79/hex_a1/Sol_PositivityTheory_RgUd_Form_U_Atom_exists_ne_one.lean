-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.exists_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:09:18.975963+00:00
-- url     : https://prove2.me/submissions/e28e4d33-b22f-4877-b9bc-af4b967f06a8

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat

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
theorem _root_.solution {ψ : AddChar k Circle} (hψ1 : ψ ≠ 1) : ∃ x, ψ x ≠ 1 := by
  by_contra hc
  push Not at hc
  exact hψ1 (AddChar.ext _ _ fun x => by rw [hc x, AddChar.one_apply])
end PositivityTheory.RgUd.Form.U.Atom
