-- Prove2me | solution 1 for GlobalTheory.ZUnf.isMir_of_mem_mirU_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:16:46.364629+00:00
-- url     : https://prove2.me/submissions/d5f68dae-7848-4eb9-9838-dcb63859d635

import Mathlib
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTermZero
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_4a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WtOfLastRowOfDetPow
import Definitions.hex_50.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldMirabolic
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_a9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergThetaIntegralUnfoldMirabolicStatement
import Definitions.hex_96.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidSpanContinuousAutomorphicCuspidalStatement
import Definitions.hex_ec.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArchTranslatedSqrtWeightedFunGoodMirabolicTopStatement
import Definitions.hex_ae.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlobalWhittakerCoeffEqIteratedColumnTransformStatement
import Definitions.hex_55.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LastRowCongruenceDetWeightMeasurableInvariantStatement
import Definitions.hex_b7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarisedThetaIntegralUnfoldWhittaker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.RSJ
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.ZUnf
open GlobalTheory.MirTower GlobalTheory.CuspGeneric Formalism.L2.Host
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m : ℕ}
omit [IsTotallyComplex E]
namespace GlobalTheory.ZUnf
theorem _root_.solution {γ : GL (Fin (m + 1)) E} (hγ : γ ∈ mirU E (m + 1) 0) : IsMir m γ := by
  intro i k h
  refine hγ i k (Nat.zero_le _) ?_
  rcases h with h | h
  · have := k.2; change (k : ℕ) ≤ i; omega
  · have := k.2; omega
end GlobalTheory.ZUnf
