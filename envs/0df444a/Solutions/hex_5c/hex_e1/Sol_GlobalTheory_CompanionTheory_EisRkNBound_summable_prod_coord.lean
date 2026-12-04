-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisRkNBound.summable_prod_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:24:18.045482+00:00
-- url     : https://prove2.me/submissions/f351887f-8138-4ff8-8b52-3bffab1cd05f

import Mathlib
import Theorems.hex_cd.hex_25.Thm_P2M_UpperTheory_Reformulated_B_Qo1_summable_prod_coord__032b71025c32
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_8f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatUniformSummableMajorant
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_3a.hex_39.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SummableProdCoord
import Definitions.hex_98.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSummableMajorantLatticeSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisRkNBound
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix GlobalTheory.CompanionTheory.EisRk1Bound
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.EisRkNBound
theorem _root_.solution {α : Type*} {g : α → ℝ} (h0 : ∀ x, 0 ≤ g x) (hg : Summable g) :
    Summable fun ξ : ι → α ↦ ∏ i, g (ξ i) :=
  _root_.P2M_UpperTheory_Reformulated_B_Qo1_summable_prod_coord__032b71025c32 h0 hg
end GlobalTheory.CompanionTheory.EisRkNBound
