-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.eventually_ge_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:16:17.449864+00:00
-- url     : https://prove2.me/submissions/57338eab-6c85-4c73-94e3-3b32addbedfc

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
theorem _root_.solution (m : ℕ) (A₁ : AddSubgroup (Fin (m + 1) → k)) (h1 : IsLat A₁) :
    ∀ᶠ A : {A : AddSubgroup (Fin (m + 1) → k) // IsLat A} in atTop, A₁ ≤ A.1 :=
  eventually_atTop.2 ⟨⟨A₁, h1⟩, fun _ hB => hB⟩
end PositivityTheory.RgUd.Form.U.Atom
