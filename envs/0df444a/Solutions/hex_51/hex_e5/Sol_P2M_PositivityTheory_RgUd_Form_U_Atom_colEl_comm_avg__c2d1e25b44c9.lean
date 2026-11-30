-- Prove2me | solution 1 for P2M_PositivityTheory_RgUd_Form_U_Atom_colEl_comm_avg__c2d1e25b44c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:42:05.219467+00:00
-- url     : https://prove2.me/submissions/8c1c458e-f8df-4f3d-8d00-5e7cc949018f

import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
import Definitions.hex_6a.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_ChartRestriction
import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Theorems.hex_01.hex_02.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_eq
import Theorems.hex_82.hex_c9.Thm_P2M_PositivityTheory_RgUd_Form_U_Atom_exists_avgData__492d79bbddad
import Theorems.hex_e8.hex_65.Thm_PositivityTheory_RgUd_Form_U_Atom_colEl_add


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
    {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (a : Fin (m + 1) → k) (v : V) :
    π (colEl k m N h a) (avg ψ h π ξ A v) = avg ψ h π ξ A (π (colEl k m N h a) v) := by
  obtain ⟨p, hp, hpw⟩ := exists_avgData₂ h π ψ hψ hπ ξ hA v (π (colEl k m N h a) v)
  rw [avg_eq h π ψ hp, avg_eq h π ψ hpw, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : π (colEl k m N h a) (π (colEl k m N h t) v) = π (colEl k m N h t) (π (colEl k m N h a) v) := by
    rw [← Module.End.mul_apply, ← map_mul, ← colEl_add, add_comm, colEl_add, map_mul, Module.End.mul_apply]
  rw [map_smul, e]
end PositivityTheory.RgUd.Form.U.Atom
