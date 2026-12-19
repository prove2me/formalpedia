-- Prove2me | solution 1 for CVQKD.Purification.pureEveMarginal_eveUnitary
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:39.719771+00:00
-- url     : https://prove2.me/submissions/3e3c7d76-9873-4570-b0ef-127860a74cdf

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_c2.hex_55.Def_CVQKD_Purification_EveAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Theorems.hex_0f.hex_e1.Thm_CVQKD_Purification_eveBra_eveUnitary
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

omit [Fintype M] [DecidableEq M] [SeparableSpace E] in
private theorem eveCoordinate_eveUnitary (V : Space M ≃ₗᵢ[ℂ] Space M)
    (e : E) (ψ : EveSpace (Occupation M) E) :
    eveCoordinate e (eveUnitary V ψ) = V (eveCoordinate e ψ) := by
  apply ext_inner_left ℂ
  intro x
  rw [← inner_eveBra, eveBra_eveUnitary, inner_eveBra]
  simpa only [V.apply_symm_apply] using (V.inner_map_map (V.symm x) (eveCoordinate e ψ)).symm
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
omit [DecidableEq M]

theorem solution (V : Space M ≃ₗᵢ[ℂ] Space M)
    (ψ : EveSpace (Occupation M) E) : pureEveMarginal (eveUnitary V ψ) = pureEveMarginal ψ := by
  apply operator_injective
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [pureEveMarginal_inner, pureEveMarginal_inner,
    eveCoordinate_eveUnitary, eveCoordinate_eveUnitary, V.inner_map_map]
