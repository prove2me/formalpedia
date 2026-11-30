-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.isOpen_charSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:53:17.25103+00:00
-- url     : https://prove2.me/submissions/de59b9b4-7d33-4917-8ce8-50cd13d540d3

import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
import Definitions.hex_6a.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_ChartRestriction
import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Theorems.hex_6b.hex_54.Thm_PositivityTheory_RgUd_Form_U_Atom_isOpen_ker_char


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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Atom
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
  (ψ : AddChar k Circle)
namespace PositivityTheory.RgUd.Form.U.Atom
theorem _root_.solution (hψ : Continuous ψ) {n : ℕ} (ξ : Fin n → k) : IsOpen (charSub k ψ ξ : Set (Fin n → k)) := by
  have hc : Continuous fun x : Fin n → k => ξ ⬝ᵥ x := continuous_const.dotProduct continuous_id
  exact (isOpen_ker_char ψ hψ).preimage hc
end PositivityTheory.RgUd.Form.U.Atom
