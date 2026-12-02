-- Prove2me | solution 1 for Formalism.L2.SG.Pf.QuotMeasExists.quotMeasExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:22:26.889005+00:00
-- url     : https://prove2.me/submissions/2bbdaaf4-a1b0-4bff-b555-18280e39d743

import Mathlib
import Definitions.hex_01.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_WeilIndicatorMeasures_MeasurableUnitMulIndicator
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
import Theorems.hex_8a.hex_c6.Thm_Formalism_L2_SG_Pf_QuotMeasExists_quotM_existsSF
import Theorems.hex_9e.hex_ff.Thm_quotient_measure_unitary_group


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped ENNReal
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.QuotMeasExists
variable {m : ℕ}
namespace Formalism.L2.SG.Pf.QuotMeasExists
theorem _root_.solution : ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ), Formalism.QuantumDeterminants.inWb k r z → 0 < Formalism.QuantumDeterminants.Tz k r z →
    ∀ μG μS : Measure (Formalism.QuantumDeterminants.Mt k r), Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) μG →
      Formalism.MainNotions.S.IsHaarOn (Formalism.QuantumDeterminants.Sset k r z) μS → ∃ ν, Formalism.MainNotions.S.IsQuotMeas μG μS ν := by
  intro k r z hz hT μG μS hG hS
  obtain ⟨h1, h2, h3, -, -⟩ := quotient_measure_unitary_group k r z hz hT
  obtain ⟨ν, -, hν⟩ := quotM_existsSF h1 h2 h3 hG hS
  exact ⟨ν, hν⟩
end Formalism.L2.SG.Pf.QuotMeasExists
