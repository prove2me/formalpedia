-- Prove2me | solution 1 for GlobalTheory.TwistCong.inX_mem_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:56:36.258964+00:00
-- url     : https://prove2.me/submissions/e98366eb-5572-4ee1-bfa8-7005adcca0c8

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
import Definitions.hex_d4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfAdelicIntegralAt
import Definitions.hex_b2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiAtCongInvariant
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralGLPrincipalCongruenceOfColsCong
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_d7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowCharacterIdAddQSmulLatticePreservingEqOne
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_a9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrincipalCongruenceSubgroupMemLevelTwistPrime
import Theorems.hex_9e.hex_45.Thm_Formalism_L2_Col_ChainCounts_intAt_zero
import Theorems.hex_34.hex_50.Thm_GlobalTheory_QNormal_inX_apply
import Theorems.hex_29.hex_4d.Thm_PI_OneCosetSharp_W_inX_apply
import Theorems.hex_9f.hex_63.Thm_PI_TwNormLat_W_intAt_zero
import Theorems.hex_43.hex_dd.Thm_PI_TwNormLat_W_mem_stdAt
import Theorems.hex_fe.hex_85.Thm_PI_UnfoldEquiv_UnitaryGroupMassFormula_inX_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
open GlobalTheory.TopStep
noncomputable section
open GlobalTheory GlobalTheory.TwistCong
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.TwistCong
theorem _root_.solution {n : ℕ} (c : ℕ) {x : Sp E n} (hx : x ∈ stdAt E n P) : Loc.inX E n c x ∈ stdAt E (n + c) P := by
  refine mem_stdAt.2 fun l => ?_
  rw [CongLevel.inX_apply]
  split_ifs
  · exact mem_stdAt.1 hx _
  · exact intAt_zero
end GlobalTheory.TwistCong
