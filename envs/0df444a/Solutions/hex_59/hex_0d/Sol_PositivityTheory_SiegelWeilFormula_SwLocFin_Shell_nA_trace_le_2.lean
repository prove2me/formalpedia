-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.nA_trace_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:22:43.363696+00:00
-- url     : https://prove2.me/submissions/6557880e-97e8-4c46-a46f-ca278cb3f740

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_37.hex_bf.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_nA_sum_le
import Theorems.hex_2d.hex_82.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nA_le_nM
import Theorems.hex_23.hex_1c.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nA_sum_le
import Theorems.hex_78.hex_76.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
open PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
theorem _root_.solution {p : ℕ} (x : Matrix (Fin p) (Fin p) (Fv F v ⊗[F] E)) : nA v (Matrix.trace x) ≤ nM v x :=
  nA_sum_le _ _ (nM_nonneg x) fun i _ => nA_le_nM x i i
end PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
