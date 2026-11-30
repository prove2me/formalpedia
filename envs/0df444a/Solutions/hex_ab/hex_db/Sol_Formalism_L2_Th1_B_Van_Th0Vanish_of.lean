-- Prove2me | solution 1 for Formalism.L2.Th1.B.Van.Th0Vanish_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:26:36.574257+00:00
-- url     : https://prove2.me/submissions/cdefc4a0-61ad-4db6-8267-49c578dc0ca8

import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_ad.hex_88.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BiextensionFormalMulMul
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_e0.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementE
import Definitions.hex_9e.hex_04.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementI
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_TwoAdicScalarConditions
import Theorems.hex_2b.hex_dd.Thm_Formalism_L2_Th1_B_Split_split_vanishing_at_two
import Theorems.hex_63.hex_63.Thm_Formalism_L2_Th1_B_constantCoeff_fExp
import Theorems.hex_af.hex_43.Thm_Formalism_L2_Th1_B_phEDef
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_68.hex_e2.Thm_Formalism_L2_Th1_C_first_level_from_universal_law
import Theorems.hex_d0.hex_f9.Thm_Formalism_L2_Th1_C_lGSubgroup
import Theorems.hex_1d.hex_ac.Thm_Formalism_L2_Th1_C_simeqIffCong
import Theorems.hex_8a.hex_20.Thm_Formalism_L2_Th1_C_unitBallClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Van
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob d1 swap2 DivAB)
open Formalism.G (unitBall)
open Formalism.L2.Th1.C (IsLogPair mulBy EndInt PhNormAt IsBinomScalar FGInt LG)
namespace Formalism.L2.Th1.B.Van
theorem _root_.solution (hC : CubeE) (hN : PhENorm) : ThetaZeroVanishing := by
  intro K _ _ _ g2 g3 s2 c0 a1 a3 xT yT al albar S P l linv i ep F ι _ xQ wp wm hP hL hI hlp hCu
    hCu3 hT hQ hFib hN1 hS hEnd hcl h0 hne h1 hb1 hb2
  have hl0 : PowerSeries.constantCoeff l = 0 := hL.2.2.1
  obtain ⟨hc0, hth⟩ :=
    phEDef K s2 (xT + c0) (3 * (xT + c0) ^ 2 - g2 / 4) (wOf (xT + c0) P) l hl0
  obtain ⟨-, -, hd1, -⟩ := hC K g2 g3 s2 c0 a1 a3 xT yT P l i ep F hP hL hI hCu hCu3 hT
  obtain ⟨-, hFG, hF1⟩ := Formalism.L2.Th1.C.first_level_from_universal_law K F l linv _ hlp hL hc0 hd1
  have hPN := hN K g2 g3 s2 c0 xT al albar S P l linv i ep F ι xQ wp wm hP hT.2.1 hlp hCu
    hT.2.2.1 hQ hFib hN1 hS
  have hLG : LG (unitBall K) (phTw g2 s2 c0 xT P l) :=
    Split.split_vanishing_at_two K (unitBall K) (Formalism.L2.Th1.C.unitBallClosed K) l linv _ al albar
      ⟨hlp, hFG, hc0⟩ hF1 hEnd hcl hPN h0 hne h1 hb1 hb2
  have hth' : PowerSeries.subst l (thTw g2 s2 c0 xT P) = fExp (-phTw g2 s2 c0 xT P l) := hth
  have hneg : LG (unitBall K) (-phTw g2 s2 c0 xT P l) :=
    (Formalism.L2.Th1.C.lGSubgroup K (unitBall K) Unit).2.2 _ hLG
  refine ⟨?_, ?_, ?_⟩
  · refine (Formalism.L2.Th1.C.simeqIffCong K Unit _ _).2 ?_
    rw [Formalism.L2.Th1.C.Cong, sub_zero]
    exact hLG
  · rw [hth']
    exact constantCoeff_fExp hneg.1
  · rw [hth']
    exact hneg.2
end Formalism.L2.Th1.B.Van
