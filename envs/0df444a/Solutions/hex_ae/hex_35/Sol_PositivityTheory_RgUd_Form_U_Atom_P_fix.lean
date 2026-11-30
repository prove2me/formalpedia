-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.P_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:52:32.320364+00:00
-- url     : https://prove2.me/submissions/67d7fe48-2b5a-4f2d-a698-84d415510719

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Theorems.hex_65.hex_1d.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_eigen
import Theorems.hex_1d.hex_3b.Thm_PositivityTheory_RgUd_Form_U_Atom_colEl_avg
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
theorem _root_.solution {A A' : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (hA' : IsLat A') (hAA' : A ≤ A') (v : V) :
    P A (P A' v) = P A' v := by
  have := avg_eigen h π 1 continuous_one_char hπ 0 0 hA (P A' v) (fun a ha => by
    rw [colEl_avg h π 1 continuous_one_char hπ 0 hA' (hAA' ha)])
  rw [this, if_pos (fun _ _ => rfl)]
end PositivityTheory.RgUd.Form.U.Atom
