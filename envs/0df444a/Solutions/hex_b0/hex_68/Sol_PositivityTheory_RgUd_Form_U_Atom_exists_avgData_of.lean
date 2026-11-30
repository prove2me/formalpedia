-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.exists_avgData_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:07:48.633686+00:00
-- url     : https://prove2.me/submissions/5fedd1d8-277c-45e2-9545-fdbe5b2d66e0

import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
import Definitions.hex_6a.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_ChartRestriction
import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Theorems.hex_6e.hex_2a.Thm_PositivityTheory_RgUd_Form_U_Atom_exists_transversal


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
theorem _root_.solution (ξ : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (v : V)
    (U : AddSubgroup (Fin (m + 1) → k)) (hU : IsOpen (U : Set (Fin (m + 1) → k))) (hUA : U ≤ A)
    (hUv : U ≤ stabSub h π v) (hUξ : U ≤ charSub k ψ ξ) : ∃ T, AvgData ψ h π ξ A v (U, T) := by
  obtain ⟨T, hT, hTr⟩ := exists_transversal A U hA.1 hU hUA
  exact ⟨T, hUA, hU, fun a ha => hUv ha, fun a ha => hUξ ha, hT, hTr⟩
end PositivityTheory.RgUd.Form.U.Atom
