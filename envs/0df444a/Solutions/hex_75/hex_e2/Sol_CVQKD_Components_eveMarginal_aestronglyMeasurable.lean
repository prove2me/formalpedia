-- Prove2me | solution 1 for CVQKD.Components.eveMarginal_aestronglyMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:37:31.231305+00:00
-- url     : https://prove2.me/submissions/2044c6df-fa0f-4b40-91c8-da6d9af31b64

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_31.hex_8e.Def_CVQKD_TraceClass_PositiveFields
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a0.hex_02.Thm_CVQKD_Components_ae_parameter_posDef
import Theorems.hex_62.hex_f7.Thm_CVQKD_Components_bobDensity_aestronglyMeasurable_joint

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

theorem solution (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    AEStronglyMeasurable (eveMarginal n) (normalizedMeasure n η) := by
  apply aestronglyMeasurable_densityIntegral_right
    (bobDensity_aestronglyMeasurable_joint n hn hη0 hη1)
  · exact (ae_parameter_posDef n hη1).mono fun Λ hΛ => bobDensity_integrable n (by omega) Λ hΛ
  · exact (ae_parameter_posDef n hη1).mono fun Λ hΛ =>
      Eventually.of_forall (bobDensity_positive n (by omega) Λ hΛ)
