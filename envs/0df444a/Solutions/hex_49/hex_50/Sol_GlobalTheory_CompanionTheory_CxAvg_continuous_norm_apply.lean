-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CxAvg.continuous_norm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:06:10.990212+00:00
-- url     : https://prove2.me/submissions/9f4925c7-0677-4370-a055-0e7784ee6f6d

import Mathlib
import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_49.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundFacts
import Definitions.hex_dc.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoeffRowAct
import Definitions.hex_81.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandPairConvolution_Unimod
import Definitions.hex_80.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableUnitary
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_75.hex_cc.Thm_GlobalTheory_LFun_IsHeckeF_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate Kronecker InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CxAvg
variable {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
  (μ : Measure K) [μ.IsHaarMeasure] (F : K →* (E →L[ℂ] E))
local notation "adj" => ContinuousLinearMap.adjoint
variable {F}
namespace GlobalTheory.CompanionTheory.CxAvg
theorem _root_.solution (hF : Continuous F) (v : E) : Continuous fun k => ‖F k v‖ ^ 2 :=
  ((hF.clm_apply continuous_const).norm).pow 2
end GlobalTheory.CompanionTheory.CxAvg
