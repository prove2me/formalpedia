-- Prove2me | solution 1 for CVQKD.Purification.pureEveMarginal_smul
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:07.750919+00:00
-- url     : https://prove2.me/submissions/a4242f82-f599-4106-b4be-ed2a6a52d95e

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7b.hex_30.Def_CVQKD_Heterodyne_RetainedResolution
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Theorems.hex_55.hex_b3.Thm_CVQKD_TraceClass_HermitianTC_rankOneHermitian_smul_complex

noncomputable section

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

theorem solution (c : ℂ) (ψ : EveSpace (Occupation M) E) :
    pureEveMarginal (c • ψ) = ‖c‖ ^ 2 • pureEveMarginal ψ := by
  unfold pureEveMarginal
  simp only [lp.coeFn_smul, Pi.smul_apply, rankOneHermitian_smul_complex]
  exact densityIntegral_smul (pureColumns_integrable ψ)
    (Eventually.of_forall fun _ => rankOneHermitian_positive _) (sq_nonneg _)
