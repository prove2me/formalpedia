-- Prove2me | solution 1 for Formalism.L2.Th1.G.shape_orthogonal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:32:13.623666+00:00
-- url     : https://prove2.me/submissions/6d65f443-bc63-4e54-8ff9-7eb971cf80e0

import Definitions.hex_8a.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementS
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_f9.hex_23.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_HurwitzB
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_c5.hex_31.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Several
import Theorems.hex_71.hex_5a.Thm_Formalism_L2_Th1_G_cc_sqSum
import Theorems.hex_93.hex_09.Thm_Formalism_L2_Th1_G_toZHom_apply
import Theorems.hex_19.hex_2c.Thm_Formalism_L2_Th1_G_toZ_phSum
import Theorems.hex_93.hex_45.Thm_Formalism_L2_Th1_G_cc_phSum
import Theorems.hex_2e.hex_8d.Thm_Formalism_L2_Th1_G_phSum_add
import Theorems.hex_f1.hex_9a.Thm_Formalism_L2_Th1_G_phSum_sq
import Theorems.hex_40.hex_60.Thm_Formalism_L2_Th1_G_toZ_mvExp
import Theorems.hex_f6.hex_50.Thm_Formalism_L2_Th1_G_jetsIn_phSum
import Theorems.hex_97.hex_52.Thm_Formalism_L2_Th1_G_jetsIn_toZ
import Theorems.hex_84.hex_56.Thm_Formalism_L2_Th1_G_jetsIn1_rest
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_e0.hex_4e.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_cc_subst1
import Theorems.hex_2b.hex_e9.Thm_Formalism_L2_Th1_C_mvExp_add
import Theorems.hex_56.hex_d0.Thm_Formalism_L2_Th1_G_jetsIn_mul
import Theorems.hex_96.hex_75.Thm_Formalism_L2_Th1_G_jetsIn_mvExp
import Theorems.hex_2f.hex_44.Thm_Formalism_L2_Th1_G_jetsIn_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
namespace Formalism.L2.Th1.G
theorem _root_.solution : ShapeOrth := by
  intro K _ _ _ l linv ph d h hl hph hshape n _ c hc G hG
  have hv : PowerSeries.constantCoeff linv = 0 := h.2.2.1
  set S : K := jet l ph 2 / 2 with hS
  set ph0 : PowerSeries K := PowerSeries.subst linv ph - PowerSeries.C S * PowerSeries.X ^ 2
    with hph0
  have j0 : JetsIn1 (unitBall K) ph0 := jetsIn1_rest h hph hshape.2.1
  have cph0 : PowerSeries.constantCoeff ph0 = 0 := by
    rw [hph0, map_sub, JetSubstitutionLemmas.cc_subst1 hv, hph]
    simp
  have c1 : MvPowerSeries.constantCoeff (-(phSum c ph)) = 0 := by
    rw [map_neg, cc_phSum c hph, neg_zero]
  have c2 : MvPowerSeries.constantCoeff (-(MvPowerSeries.C S * sqSum c)) = 0 := by
    rw [map_neg, map_mul, cc_sqSum, mul_zero, neg_zero]
  have c3 : MvPowerSeries.constantCoeff (-(phSum c ph0)) = 0 := by
    rw [map_neg, cc_phSum c cph0, neg_zero]
  have e : toZ linv (-(phSum c ph)) = -(MvPowerSeries.C S * sqSum c) + -(phSum c ph0) := by
    rw [← toZHom_apply hv, map_neg, toZHom_apply, toZ_phSum hv, ← phSum_sq, ← neg_add, ← phSum_add,
      hph0, add_sub_cancel]
  refine ⟨mvExp (-(phSum c ph0)) * toZ linv G, ?_, ?_⟩
  · exact jetsIn_mul (R := unitBall K) (jetsIn_mvExp c3 (jetsIn_neg (jetsIn_phSum hc j0)))
      (jetsIn_toZ h hl hG)
  · rw [← toZHom_apply hv, map_mul, toZHom_apply, toZHom_apply, toZ_mvExp hv c1, e,
      mvExp_add c2 c3, mul_assoc]
end Formalism.L2.Th1.G
