-- Prove2me | solution 1 for CVQKD.Components.bobDensity_aestronglyMeasurable_joint
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:46.744426+00:00
-- url     : https://prove2.me/submissions/b0f0aa72-7239-4c7a-b9ed-0d439222c44d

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
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a0.hex_02.Thm_CVQKD_Components_ae_parameter_posDef
import Theorems.hex_e3.hex_c0.Thm_CVQKD_VirtualSymmetry_componentDensity_aestronglyMeasurable_joint
import Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability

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
    AEStronglyMeasurable (fun p : ParameterMatrix × Outcome n => bobDensity n p.1 p.2)
      ((normalizedMeasure n η).prod volume) := by
  let ν := normalizedMeasure n η
  let := normalizedMeasure_probability n hn hη0 hη1
  have he := ((MeasurePreserving.id ν).prod
    (measurePreserving_swap (μ := (volume : Measure (Outcome n)))
      (ν := (volume : Measure (Outcome n))))).comp
      (measurePreserving_prodAssoc ν (volume : Measure (Outcome n)) volume)
  have hm := (componentDensity_aestronglyMeasurable_joint n hn hη0 hη1
    MeasurableSet.univ).comp_quasiMeasurePreserving he.quasiMeasurePreserving
  have hΛ : ∀ᵐ p : ParameterMatrix × Outcome n ∂ν.prod volume,
      (1 - p.1 * p.1.conjTranspose).PosDef :=
    quasiMeasurePreserving_fst.ae (ae_parameter_posDef n hη1)
  apply aestronglyMeasurable_densityIntegral_right
    (f := fun p : (ParameterMatrix × Outcome n) × Outcome n =>
      componentDensity n Set.univ p.1.1 (p.2,p.1.2))
  · exact hm
  · exact hΛ.mono fun p hp => componentDensity_bobFiber_integrable n (by omega) p.1 hp p.2
  · exact Eventually.of_forall fun p => Eventually.of_forall fun x =>
      componentDensity_positive n Set.univ p.1 (x,p.2)
