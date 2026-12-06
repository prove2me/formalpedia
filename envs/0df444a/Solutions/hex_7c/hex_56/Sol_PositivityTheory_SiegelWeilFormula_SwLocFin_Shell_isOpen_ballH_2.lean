-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.isOpen_ballH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:48:10.934566+00:00
-- url     : https://prove2.me/submissions/d29557c6-57d0-4174-b4a2-f481358b1a72

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_19.hex_09.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_isOpen_ballM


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
theorem _root_.solution (n : ℕ) {r : ℝ} (hr : 0 < r) : IsOpen {b : HermR (Fv F v) σ n | nM v b.1 ≤ r} :=
  IsOpen.preimage continuous_subtype_val
    (isOpen_ballM hr : IsOpen {x : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E) | nM v x ≤ r})
end PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
