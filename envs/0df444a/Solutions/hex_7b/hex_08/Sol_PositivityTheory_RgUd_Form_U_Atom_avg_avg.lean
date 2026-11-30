-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.avg_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:30:58.076009+00:00
-- url     : https://prove2.me/submissions/9dc580be-358c-4806-9274-75a33160839f

import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
import Definitions.hex_6a.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_ChartRestriction
import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Theorems.hex_74.hex_14.Thm_PositivityTheory_RgUd_Form_U_Atom_isOpen_charSub
import Theorems.hex_01.hex_02.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_eq
import Theorems.hex_e9.hex_92.Thm_PositivityTheory_RgUd_Form_U_Atom_exists_avgData
import Theorems.hex_d1.hex_27.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_smul
import Theorems.hex_8c.hex_24.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_colEl
import Theorems.hex_52.hex_f6.Thm_PositivityTheory_RgUd_Form_U_Atom_char_sum
import Theorems.hex_9d.hex_99.Thm_P2M_PositivityTheory_RgUd_Form_U_Atom_avg_sum__9bd56d7590c5
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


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
open Classical
namespace PositivityTheory.RgUd.Form.U.Atom
theorem _root_.solution (hψ : Continuous ψ) (hπ : IsSmooth π) (ξ η : Fin (m + 1) → k) {A A' : AddSubgroup (Fin (m + 1) → k)}
    (hA : IsLat A) (hA' : IsLat A') (hAA' : A ≤ A') (v : V) :
    avg ψ h π η A' (avg ψ h π ξ A v) = if ∀ a ∈ A, ψ (η ⬝ᵥ a) = ψ (ξ ⬝ᵥ a) then avg ψ h π η A' v else 0 := by
  obtain ⟨p, hp, hpU⟩ := exists_avgData h π ψ hψ hπ ξ hA v (charSub k ψ η) (isOpen_charSub ψ hψ η)
  have hs := char_sum h π ψ hp (fun a ha => hpU ha)
  rw [avg_eq h π ψ hp, avg_smul h π ψ hψ hπ η hA', avg_sum' h π ψ hψ hπ η hA']
  have e : ∀ t ∈ p.2, avg ψ h π η A' ((starRingEnd ℂ ((ψ (ξ ⬝ᵥ t) : Circle) : ℂ)) • π (colEl k m N h t) v) =
      ((starRingEnd ℂ ((ψ (ξ ⬝ᵥ t) : Circle) : ℂ)) * ((ψ (η ⬝ᵥ t) : Circle) : ℂ)) • avg ψ h π η A' v := by
    intro t ht
    rw [avg_smul h π ψ hψ hπ η hA', avg_colEl h π ψ hψ hπ η hA' (hAA' (hp.2.2.2.2.1 t ht)), smul_smul]
  rw [Finset.sum_congr rfl e, ← Finset.sum_smul, smul_smul, hs]
  by_cases hc : ∀ a ∈ A, ψ (ξ ⬝ᵥ a) = ψ (η ⬝ᵥ a)
  · rw [if_pos hc, if_pos (fun a ha => (hc a ha).symm), one_smul]
  · rw [if_neg hc, if_neg (fun H => hc (fun a ha => (H a ha).symm)), zero_smul]
end PositivityTheory.RgUd.Form.U.Atom
