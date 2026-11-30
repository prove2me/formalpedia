-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.P_colEl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:16:13.620165+00:00
-- url     : https://prove2.me/submissions/a75c7ade-08cb-4f3f-bd42-850c02e20c9f

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Theorems.hex_a8.hex_b5.Thm_PositivityTheory_RgUd_Form_U_Atom_one_zero_dot
import Theorems.hex_8c.hex_24.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_colEl
import Theorems.hex_38.hex_27.Thm_PositivityTheory_RgUd_Form_U_Atom_continuous_one_char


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
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
local notation "P" => avg (1 : AddChar k Circle) h π 0
variable (hπ : IsSmooth π)
include hπ
namespace PositivityTheory.RgUd.Form.U.Atom
theorem _root_.solution {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) {a : Fin (m + 1) → k} (ha : a ∈ A) (v : V) :
    P A (π (colEl k m N h a) v) = P A v := by
  rw [avg_colEl h π 1 continuous_one_char hπ 0 hA ha v, one_zero_dot, Circle.coe_one, one_smul]
end PositivityTheory.RgUd.Form.U.Atom
