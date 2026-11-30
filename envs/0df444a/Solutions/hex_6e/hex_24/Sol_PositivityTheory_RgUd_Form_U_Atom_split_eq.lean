-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.split_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:16:38.072435+00:00
-- url     : https://prove2.me/submissions/7daa467e-086c-4212-86bf-c242b1b45415

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
import Theorems.hex_9f.hex_c3.Thm_PositivityTheory_RgUd_Form_U_Atom_diag_eq
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9a.hex_e4.Thm_PositivityTheory_RgUd_Form_U_Atom_eq_zero_of_diag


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
theorem _root_.solution {B₀ B' : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {A₀ : AddSubgroup (Fin (m + 1) → k)} (hψ1 : ψ ≠ 1) (hA₀ : IsLat A₀)
    (hat : IsAtom h π B B₀) (hd : IsDens ψ h π A₀ B B') (hB'0 : ∀ v, B' v v = 0) : B₀ = B := by
  have hdiag : ∀ v, B₀ v v = B v v := fun v =>
    tendsto_nhds_unique (hat v v)
      (tendsto_const_nhds.congr fun A => (diag_eq hψ hπ hpsd hB hψ1 hA₀ hd hB'0 v A.2).symm)
  have := eq_zero_of_diag (B₀ - B) (fun v => by rw [LinearMap.sub_apply, LinearMap.sub_apply, hdiag, sub_self])
  exact sub_eq_zero.1 this
end PositivityTheory.RgUd.Form.U.Atom
