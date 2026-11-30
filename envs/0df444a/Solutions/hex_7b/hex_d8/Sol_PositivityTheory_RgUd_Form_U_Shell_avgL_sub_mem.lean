-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Shell.avgL_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:50:26.044438+00:00
-- url     : https://prove2.me/submissions/4beead6d-2330-48bf-a97f-80a4c2efebe8

import Definitions.hex_c6.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ContinuousColElVal
import Definitions.hex_d0.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ExistsMemBall
import Theorems.hex_e5.hex_bd.Thm_PositivityTheory_RgUd_Form_U_Shell_avgL_apply
import Theorems.hex_e5.hex_82.Thm_PositivityTheory_RgUd_Form_U_Shell_IsTr_card_ne
import Theorems.hex_f3.hex_a5.Thm_PositivityTheory_RgUd_Form_U_Shell_sub_colEl_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir ValuativeRel
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Shell
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V)
variable {h π}
namespace PositivityTheory.RgUd.Form.U.Shell
theorem _root_.solution (ψ : AddChar k Circle) {A H : AddSubgroup (Fin (m + 1) → k)} {T : Finset (Fin (m + 1) → k)}
    (hT : IsTr A H T) (v : V) : v - avgL h π T v ∈ DerKer k ψ π m := by
  have hc := hT.card_ne
  have e : v - avgL h π T v = ((T.card : ℂ)⁻¹) • ∑ t ∈ T, (v - π (colEl k m N h t) v) := by
    rw [avgL_apply, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t _ => sub_colEl_mem ψ h π t v)
end PositivityTheory.RgUd.Form.U.Shell
