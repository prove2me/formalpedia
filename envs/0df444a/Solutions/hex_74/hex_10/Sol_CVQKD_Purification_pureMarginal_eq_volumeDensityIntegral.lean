-- Prove2me | solution 1 for CVQKD.Purification.pureMarginal_eq_volumeDensityIntegral
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:24.128478+00:00
-- url     : https://prove2.me/submissions/5a424414-0cbf-4993-bdfd-9ab8d65e5e4f

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Theorems.hex_39.hex_09.Thm_CVQKD_Purification_pureEveMarginal_inner

noncomputable section

section
open scoped CVQKD.Purification.LocalInst_CVQKD_Purification_PureMarginals
/-! Full countable pure-state marginals and their exact optical resolution.
All occupation indices are retained. The marginal is constructed by the
existing positive density integral in ambient bounded operators. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap InnerProductSpace
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- Full-space optical resolution identifies the marginal of the actual
pure vector with its countable coefficient-column construction. -/
private theorem pureMarginal_eq_opticalDensityIntegral (ψ : EveSpace (Occupation M) E) :
    pureEveMarginal ψ =
      densityIntegral (fun α => rankOneHermitian (eveBra (opticalCoherent α) ψ))
        (opticalMeasure M) := by
  apply operator_injective
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [pureEveMarginal_inner, densityIntegral_operator (opticalPureColumns_integrable ψ)
    (Eventually.of_forall fun _ => rankOneHermitian_positive _),
    ambientIntegral_inner (opticalPureColumns_integrable ψ)]
  calc
    _ = ∫ α, conj (opticalAmplitude (eveCoordinate v ψ) α) *
        opticalAmplitude (eveCoordinate u ψ) α ∂opticalMeasure M :=
      (integral_opticalAmplitude_inner _ _).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with α
      rw [rankOneHermitian_operator, inner_right_rankOne_apply,
        ← inner_conj_symm (eveBra (opticalCoherent α) ψ) v,
        inner_eveBra, inner_eveBra]
      exact mul_comm _ _
end CVQKD.Purification
end

/-! Full countable pure-state marginals and their exact optical resolution.
All occupation indices are retained. The marginal is constructed by the
existing positive density integral in ambient bounded operators. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap InnerProductSpace
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
open scoped CVQKD.Purification.LocalInst_CVQKD_Purification_PureMarginals

theorem solution (ψ : EveSpace (Occupation M) E) :
    pureEveMarginal ψ = (Real.pi ^ Fintype.card M)⁻¹ •
      densityIntegral (fun α : Amplitudes M => rankOneHermitian (eveBra (opticalCoherent α) ψ))
        volume := by
  apply operator_injective
  rw [pureMarginal_eq_opticalDensityIntegral,
    densityIntegral_operator (opticalPureColumns_integrable ψ)
      (Eventually.of_forall fun _ => rankOneHermitian_positive _),
    map_smul, densityIntegral_operator (opticalPureColumns_integrable_volume ψ)
      (Eventually.of_forall fun _ => rankOneHermitian_positive _)]
  simp only [ambientIntegral, opticalMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (Real.pi ^ Fintype.card M)⁻¹)]
