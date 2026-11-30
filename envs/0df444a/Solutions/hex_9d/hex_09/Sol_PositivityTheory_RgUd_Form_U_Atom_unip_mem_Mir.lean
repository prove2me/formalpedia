-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Atom.unip_mem_Mir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:54:28.983014+00:00
-- url     : https://prove2.me/submissions/8ad48dfc-0aa4-4c3b-aeea-b3e308c00536

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_64.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_FinSumFinEquivSymmDite
import Theorems.hex_66.hex_61.Thm_GlobalTheory_BZMir_MirU_le_Mir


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
theorem _root_.solution (m : ℕ) (x : Fin (m + 1) → k) : unip k (m + 1) (Multiplicative.ofAdd x) ∈ Mir k (m + 1) := by
  exact MirU_le_Mir k (m + 1) ⟨_, rfl⟩
end PositivityTheory.RgUd.Form.U.Atom
