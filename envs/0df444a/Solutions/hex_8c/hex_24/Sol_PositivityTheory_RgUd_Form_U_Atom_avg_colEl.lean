-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.avg_colEl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:43:21.941666+00:00
-- url     : https://prove2.me/submissions/b081a169-c670-4620-ad9e-24655adae352

import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
import Definitions.hex_6a.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_ChartRestriction
import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Theorems.hex_14.hex_c0.Thm_PositivityTheory_RgUd_Form_U_Atom_conj_psi
import Theorems.hex_de.hex_c1.Thm_PositivityTheory_RgUd_Form_U_Atom_avgF_add
import Theorems.hex_01.hex_02.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_eq
import Theorems.hex_82.hex_c9.Thm_P2M_PositivityTheory_RgUd_Form_U_Atom_exists_avgData__492d79bbddad
import Theorems.hex_e8.hex_65.Thm_PositivityTheory_RgUd_Form_U_Atom_colEl_add
import Theorems.hex_4c.hex_40.Thm_PositivityTheory_RgUd_Form_U_Atom_sum_transversal_add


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
theorem _root_.solution (hψ : Continuous ψ) (hπ : IsSmooth π) (ξ : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)}
    (hA : IsLat A) {a : Fin (m + 1) → k} (ha : a ∈ A) (v : V) :
    avg ψ h π ξ A (π (colEl k m N h a) v) = ((ψ (ξ ⬝ᵥ a) : Circle) : ℂ) • avg ψ h π ξ A v := by
  obtain ⟨p, hp, hpw⟩ := exists_avgData₂ h π ψ hψ hπ ξ hA v (π (colEl k m N h a) v)
  have hs := sum_transversal_add hp.1 hp.2.2.2.2.1 hp.2.2.2.2.2
    (fun t => (starRingEnd ℂ ((ψ (ξ ⬝ᵥ t) : Circle) : ℂ)) • π (colEl k m N h t) v)
    (fun x y hy => avgF_add h π ψ x y (hp.2.2.1 y hy) (hp.2.2.2.1 y hy)) ha
  have e : ∀ t, (starRingEnd ℂ ((ψ (ξ ⬝ᵥ t) : Circle) : ℂ)) • π (colEl k m N h t) (π (colEl k m N h a) v) =
      ((ψ (ξ ⬝ᵥ a) : Circle) : ℂ) •
        ((starRingEnd ℂ ((ψ (ξ ⬝ᵥ (t + a)) : Circle) : ℂ)) • π (colEl k m N h (t + a)) v) := by
    intro t
    rw [colEl_add, map_mul, Module.End.mul_apply, smul_smul]
    congr 1
    rw [conj_psi, conj_psi, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, dotProduct_add]
    congr 2
    ring
  rw [avg_eq h π ψ hpw, avg_eq h π ψ hp, Finset.sum_congr rfl (fun t _ => e t), ← Finset.smul_sum, hs, smul_comm]
end PositivityTheory.RgUd.Form.U.Atom
