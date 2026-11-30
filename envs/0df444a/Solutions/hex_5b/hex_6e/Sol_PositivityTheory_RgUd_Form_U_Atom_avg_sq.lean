-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.avg_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:03:28.965986+00:00
-- url     : https://prove2.me/submissions/33dd4ec3-3b71-43a4-ae5f-361d9bebb859

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Theorems.hex_7b.hex_08.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_avg
import Theorems.hex_d3.hex_60.Thm_PositivityTheory_RgUd_Form_U_Atom_form_avg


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
local notation "LT" => {A : AddSubgroup (Fin (m + 1) → k) // IsLat A}
variable (hψ : Continuous ψ) (hπ : IsSmooth π) (hpsd : IsPsd B) (hB : MirEq π (m + 1) h s B)
include hψ hπ hpsd hB
namespace PositivityTheory.RgUd.Form.U.Atom
theorem _root_.solution {ξ : Fin (m + 1) → k} {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (v : V) :
    B (avg ψ h π ξ A v) (avg ψ h π ξ A v) = B (avg ψ h π ξ A v) v := by
  rw [← form_avg h π ψ hψ hπ B (colInv hB) ξ hA, avg_avg h π ψ hψ hπ ξ ξ hA hA le_rfl v, if_pos (fun _ _ => rfl)]
end PositivityTheory.RgUd.Form.U.Atom
