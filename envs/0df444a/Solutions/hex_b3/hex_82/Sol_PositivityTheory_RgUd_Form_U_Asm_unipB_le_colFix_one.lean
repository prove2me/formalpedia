-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Asm.unipB_le_colFix_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:52:28.018129+00:00
-- url     : https://prove2.me/submissions/1a206d87-8732-4cb0-8bd7-c2f196d06695

import Definitions.hex_e3.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerKer
import Definitions.hex_38.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_BlkAtApply
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_48.hex_1a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_UnitaryHypotheses_UnipBLeColFixOne
import Theorems.hex_23.hex_d8.Thm_GlobalTheory_CompanionTheory_BZMirStep_mem_colFix_iff
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.LocGL
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Asm
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Form.U.Asm
theorem _root_.solution (N : ℕ) : unipB k (Fin N) ≤ colFix k N 1 := by
  intro g hg
  rw [GlobalTheory.CompanionTheory.BZMirStep.mem_colFix_iff]
  rw [mem_unipB] at hg
  intro i j hj
  rcases eq_or_ne i j with rfl | hij
  · rw [hg.2, Matrix.one_apply_eq]
  · rw [hg.1 i j (lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (by omega)) (Ne.symm hij)), Matrix.one_apply_ne hij]
end PositivityTheory.RgUd.Form.U.Asm
