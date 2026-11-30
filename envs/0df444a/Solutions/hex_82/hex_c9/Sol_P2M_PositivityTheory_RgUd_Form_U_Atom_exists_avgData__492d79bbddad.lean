-- Prove2me | solution 1 for P2M_PositivityTheory_RgUd_Form_U_Atom_exists_avgData__492d79bbddad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:31:14.512897+00:00
-- url     : https://prove2.me/submissions/d197a47a-a7df-4d3e-8c4c-0412acd45c8a

import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
import Definitions.hex_6a.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_ChartRestriction
import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Theorems.hex_c5.hex_95.Thm_PositivityTheory_RgUd_Form_U_Atom_isOpen_stabSub
import Theorems.hex_e9.hex_92.Thm_PositivityTheory_RgUd_Form_U_Atom_exists_avgData
import Theorems.hex_48.hex_5f.Thm_PositivityTheory_RgUd_Form_U_Atom_avgData_of_fix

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
theorem _root_.solution (hψ : Continuous ψ) (hπ : IsSmooth π) (ξ : Fin (m + 1) → k)
    {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (v w : V) :
    ∃ p, AvgData ψ h π ξ A v p ∧ AvgData ψ h π ξ A w p := by
  obtain ⟨p, hp, hpU⟩ := exists_avgData h π ψ hψ hπ ξ hA v (stabSub h π w) (isOpen_stabSub h π hπ w)
  exact ⟨p, hp, avgData_of_fix h π ψ hp (fun a ha => hpU ha)⟩
end PositivityTheory.RgUd.Form.U.Atom
