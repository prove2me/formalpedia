-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.trPair_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:22:48.248929+00:00
-- url     : https://prove2.me/submissions/3da9881e-f59c-4281-8ea5-a573bd3d7b5e

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)}
theorem solution {n : ℕ} (t : Fv F v) (S T : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) :
    trPair (Fv F v) (t • S) T = t * trPair (Fv F v) S T := by
  unfold trPair
  simp only [Matrix.smul_apply, smul_mul_assoc, ← Finset.smul_sum, map_smul, smul_eq_mul]
  ring
