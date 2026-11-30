-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.mir_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:48:57.946176+00:00
-- url     : https://prove2.me/submissions/5a2ff8c2-c271-45bf-a19d-4e1931483f16

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
import Theorems.hex_52.hex_ef.Thm_P2M_PositivityTheory_RgUd_Form_U_Atom_eq_unip_glEmb__741e06a7df5a
import Theorems.hex_e7.hex_ef.Thm_PositivityTheory_RgUd_Form_U_Atom_blkAt_glEmb
import Theorems.hex_f3.hex_88.Thm_PositivityTheory_RgUd_Form_U_Atom_det_glEmb
import Theorems.hex_34.hex_8e.Thm_PositivityTheory_RgUd_Form_U_Atom_det_unip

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
namespace PositivityTheory.RgUd.Form.U.Atom
theorem _root_.solution (m N : ℕ) (h : m + 2 ≤ N) (p : GL (Fin (m + 2)) k) (hp : p ∈ Mir k (m + 1)) :
    ∃ (x : Fin (m + 1) → k) (g : GL (Fin (m + 1)) k),
      blkAt k (m + 2) N h p = colEl k m N h x * blkAt k (m + 1) N (by omega) g ∧
      Matrix.GeneralLinearGroup.det p = Matrix.GeneralLinearGroup.det g := by
  have e : p = _ := eq_unip_glEmb' (⟨p, hp⟩ : Mir k (m + 1))
  refine ⟨fun r => (p : Matrix (Fin (m + 2)) (Fin (m + 2)) k) (Fin.castSucc r) (Fin.last (m + 1)),
    mirabolicProjection k (m + 1) ⟨p, hp⟩, ?_, ?_⟩
  · conv_lhs => rw [e]
    rw [map_mul, ← blkAt_glEmb m N h]
    rfl
  · calc Matrix.GeneralLinearGroup.det p = Matrix.GeneralLinearGroup.det (unip k (m + 1) _ * glEmb k (m + 1) _) :=
          congrArg _ e
      _ = _ := by rw [map_mul, det_unip, one_mul, det_glEmb]
end PositivityTheory.RgUd.Form.U.Atom
