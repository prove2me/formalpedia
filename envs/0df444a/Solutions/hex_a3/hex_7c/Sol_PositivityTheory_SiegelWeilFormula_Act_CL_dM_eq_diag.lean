-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.CL.dM_eq_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:08:01.808544+00:00
-- url     : https://prove2.me/submissions/b4d21c20-5962-4f77-9ff1-f2a1f557a9cf

import Definitions.hex_a6.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_FrameDil
import Definitions.hex_a5.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_DMEqDiag
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_93.hex_85.Thm_PositivityTheory_SiegelWeilFormula_Act_CL_dM_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.CL
variable {R : Type} [CommRing R] {n : ℕ} (i₀ : Fin n)
namespace PositivityTheory.SiegelWeilFormula.Act.CL
theorem _root_.solution (x y : R) : dM i₀ x y = Matrix.diagonal (dg i₀ x y) := by
  ext u v
  rw [dM_apply, Matrix.diagonal_apply, dg]
end PositivityTheory.SiegelWeilFormula.Act.CL
