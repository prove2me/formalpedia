-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.atom_kills_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:20:52.344509+00:00
-- url     : https://prove2.me/submissions/1b38c0c6-7a38-46a4-af9c-582bd5be8f44

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Theorems.hex_f5.hex_5d.Thm_PositivityTheory_RgUd_Form_U_Atom_atom_tendsto
import Theorems.hex_d1.hex_f5.Thm_PositivityTheory_RgUd_Form_U_Atom_atom_herm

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
variable {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
local notation "P" => avg (1 : AddChar k Circle) h π 0
local notation "LT" => {A : AddSubgroup (Fin (m + 1) → k) // IsLat A}
variable (hπ : IsSmooth π) (hpsd : IsPsd B) (hB : MirEq π (m + 1) h s B)
include hπ hpsd hB
namespace PositivityTheory.RgUd.Form.U.Atom
theorem _root_.solution (v : V) (hv : ∀ w, B v w = 0) (w : V) : atomForm hπ hpsd hB v w = 0 := by
  have h0 : atomForm hπ hpsd hB w v = 0 := by
    refine tendsto_nhds_unique (atom_tendsto hπ hpsd hB w v) (tendsto_const_nhds.congr fun A => ?_)
    rw [hpsd.1 v (P A.1 w), hv, map_zero]
  rw [← starRingEnd_self_apply (atomForm hπ hpsd hB v w), ← atom_herm, h0, map_zero]
end PositivityTheory.RgUd.Form.U.Atom
