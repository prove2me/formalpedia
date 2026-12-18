-- Prove2me | solution 1 for GlobalTheory.BcUnique.integral_fib_add_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T11:29:03.980575+00:00
-- url     : https://prove2.me/submissions/814e8da2-8775-4660-873c-ccc5d0dd8c8f

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_ed.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcIntegrationByParts
import Definitions.hex_79.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqEuclideanIntegralOfSupportInChart
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_e3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSmoothPartitionUnityHolAtlasStatement
import Definitions.hex_8a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIntegralFinSumCompactStatement
import Definitions.hex_8e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSubOfIsForm
import Definitions.hex_a1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylLemmaMollifiedHarmonicStatement
import Definitions.hex_f8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePullbackFormLocalCoordinatesStatement
import Definitions.hex_b8.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityStandardVolumeFormProductStatement
import Definitions.hex_a4.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLaplacianLocalFormulaSphereStatement
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcVanishesOffSupportStatement
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothPullbackFunctionFamilyAtlasStatement
import Definitions.hex_d9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralProductFubiniComplexLineStatement
import Definitions.hex_e9.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFibreIntegralCutoffStatement
import Definitions.hex_1b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIntegralConstantFamily
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_BcUnique_integral_fib_eq_of_ddc_eq_zero
import Theorems.hex_fd.hex_b9.Thm_GlobalTheory_BcUnique_isHolo_fib
import Theorems.hex_ee.hex_39.Thm_GlobalTheory_CxForm_HolAtlas_integral_sub_of_isForm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_8c.hex_f2.Thm_GlobalTheory_T_smoothForms_calculus_holomorphicAtlas
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral
import Theorems.hex_e1.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_fib
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Set MeasureTheory Filter
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm
open scoped ContDiff Real Topology
open GlobalTheory GlobalTheory.BcUnique
namespace GlobalTheory.BcUnique
theorem _root_.solution : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (A : HolAtlas M 1) (α β : (famAtlas A).Fld), (famAtlas A).IsRealForm 1 α → (famAtlas A).IsRealForm 1 β → (∀ x, (famAtlas A).ddc α x + (famAtlas A).ddc β x = 0) → ∀ t t' : OnePoint ℂ, A.integral ((famAtlas A).pullback A (fib t) α) + A.integral ((famAtlas A).pullback A (fib t) β) = A.integral ((famAtlas A).pullback A (fib t') α) + A.integral ((famAtlas A).pullback A (fib t') β) := by
  intro M _ _ _ _ _ _ A α β hα hβ hd t t'
  obtain ⟨-, C, -, -, P⟩ := GlobalTheory.T.smoothForms_calculus_holomorphicAtlas _ _ (famAtlas A)
  obtain ⟨-, C', -, -⟩ := GlobalTheory.T.smoothForms_calculus_holomorphicAtlas _ _ A
  have h1 := C 0 _ _ hα.1 hβ.1
  have h2 := C 0 _ _ h1.2.2.2.2.1 (C 0 _ _ hβ.1 hβ.1).2.2.2.2.1
  have hd' : (famAtlas A).ddc (α + β) = 0 := by
    rw [HolAtlas.ddc, h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.1, smul_add]
    exact funext hd
  have e (s : OnePoint ℂ) : A.integral ((famAtlas A).pullback A (fib s) α) + A.integral ((famAtlas A).pullback A (fib s) β) =
      A.integral ((famAtlas A).pullback A (fib s) (α + β)) := by
    have Q := (P M 1 A _ (isHolo_fib A s)).2
    have ha := ((Q 0 α α).2.2.2 hα.1).1
    have hb := ((Q 0 β β).2.2.2 hβ.1).1
    have := HolAtlas.integral_sub_of_isForm A _ _ (C' 0 _ _ ha hb).1 hb
    rw [add_sub_cancel_right] at this
    rw [(Q 0 α β).1, this, sub_add_cancel]
  rw [e, e]
  exact integral_fib_eq_of_ddc_eq_zero A h1.1 hd' t t'
end GlobalTheory.BcUnique
