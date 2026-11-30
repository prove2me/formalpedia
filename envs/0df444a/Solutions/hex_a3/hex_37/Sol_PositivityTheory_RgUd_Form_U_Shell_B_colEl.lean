-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Shell.B_colEl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:23:21.623187+00:00
-- url     : https://prove2.me/submissions/6f3d2b3f-b0ae-4612-8916-1bdc0a72f268

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_c6.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_PositiveShells_ContinuousColElVal
import Theorems.hex_46.hex_75.Thm_PositivityTheory_RgUd_Form_U_Shell_unip_mem_Mir
import Theorems.hex_c0.hex_28.Thm_PositivityTheory_RgUd_Form_U_Shell_det_unip
import Theorems.hex_29.hex_51.Thm_P2M_PositivityTheory_RgUd_Form_U_Shell_nabs_one__272c228c9d0f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Shell
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.U.Shell
theorem _root_.solution {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hB : MirEq π (m + 1) h s B)
    (x : Fin (m + 1) → k) (v w : V) : B (π (colEl k m N h x) v) (π (colEl k m N h x) w) = B v w := by
  have := hB _ (unip_mem_Mir (m + 1) x) v w
  rw [det_unip, nabs_one', Real.one_rpow, Complex.ofReal_one, one_mul] at this
  exact this
end PositivityTheory.RgUd.Form.U.Shell
