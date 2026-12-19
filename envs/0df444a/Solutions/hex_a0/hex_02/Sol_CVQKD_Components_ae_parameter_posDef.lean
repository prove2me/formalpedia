-- Prove2me | solution 1 for CVQKD.Components.ae_parameter_posDef
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:57.848998+00:00
-- url     : https://prove2.me/submissions/ea588c16-139a-491a-a588-e251e76a5499

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_31.hex_8e.Def_CVQKD_TraceClass_PositiveFields
import Theorems.hex_e1.hex_9e.Thm_CVQKD_Operator_ae_mem_matrixBall_truncatedMeasure

noncomputable section

/-! Actual unrestricted Bob/Eve marginals, in the genuine trace norm.
Single-component facts hold at every valid parameter and every record.
Joint facts use the original normalized parameter measure for n at least 4. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder CVQKD.Resolution
open MeasureTheory MeasureTheory.Measure Filter
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Operator CVQKD.Resolution CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (n : ℕ) {η : ℝ} (hη1 : η < 1) :
    ∀ᵐ Λ ∂normalizedMeasure n η, (1 - Λ * Λ.conjTranspose).PosDef :=
  Measure.ae_smul_measure (ae_mem_matrixBall_truncatedMeasure n hη1) _
