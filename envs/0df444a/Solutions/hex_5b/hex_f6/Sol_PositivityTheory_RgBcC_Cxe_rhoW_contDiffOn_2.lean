-- Prove2me | solution 2 for PositivityTheory.RgBcC.Cxe.rhoW_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:44.840023+00:00
-- url     : https://prove2.me/submissions/3b1a0d91-1060-4ec9-8698-00199c4133ab

import Definitions.hex_72.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffOnMatrixIff
import Definitions.hex_1c.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffConjTranspose
import Theorems.hex_c8.hex_bb.Thm_PositivityTheory_RgBcC_Cxe_contDiffOn_kron
import Theorems.hex_e0.hex_2b.Thm_PositivityTheory_RgBcC_Cxe_contDiffOn_transpose
import Theorems.hex_08.hex_18.Thm_PositivityTheory_RgBcC_Cxe_contDiff_conjTranspose
import Theorems.hex_7b.hex_6a.Thm_PositivityTheory_RgBcC_Cxe_mem_GLs
import Theorems.hex_82.hex_24.Thm_PositivityTheory_RgBcC_Cxe_rm_det
import Theorems.hex_8d.hex_f2.Thm_PositivityTheory_RgBcC_Cxe_isUnit_det_cT
import Theorems.hex_68.hex_f1.Thm_PositivityTheory_RgBcC_Cxe_contDiffOn_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff Kronecker
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxe
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {n : ℕ}
namespace PositivityTheory.RgBcC.Cxe
theorem _root_.solution (hR : RmLaws) (lam : Fin n → ℤ) : ContDiffOn ℝ ∞ (rhoW lam) (GLs n) := by
  have hRm := (hR n lam).2.2
  have h1 : ContDiffOn ℝ ∞ (fun x : Mat n => (Rm lam x)⁻¹) (GLs n) :=
    contDiffOn_inv.comp hRm fun x hx => rm_det hR lam (mem_GLs.mp hx)
  have h2 : ContDiffOn ℝ ∞ (fun x : Mat n => Rm lam xᴴ) (GLs n) :=
    hRm.comp contDiff_conjTranspose.contDiffOn fun x hx => mem_GLs.mpr (isUnit_det_cT (mem_GLs.mp hx))
  exact contDiffOn_kron (contDiffOn_transpose h1) (contDiffOn_transpose h2)
end PositivityTheory.RgBcC.Cxe
