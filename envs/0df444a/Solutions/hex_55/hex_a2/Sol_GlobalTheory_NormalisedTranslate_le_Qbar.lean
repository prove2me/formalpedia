-- Prove2me | solution 1 for GlobalTheory.NormalisedTranslate.le_Qbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:07:08.200277+00:00
-- url     : https://prove2.me/submissions/f1f4e8a4-627c-445f-abe2-8a9ac5a515d4

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_1d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefInTranslate
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOddPrimePhaseConjInvariant
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlgEntireTranslate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.NormalisedTranslate
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace GlobalTheory.NormalisedTranslate
theorem _root_.solution (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M] : M ≤ Qbar := by
  intro x hx
  rw [mem_algebraicClosure_iff]
  exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : M))
end GlobalTheory.NormalisedTranslate
