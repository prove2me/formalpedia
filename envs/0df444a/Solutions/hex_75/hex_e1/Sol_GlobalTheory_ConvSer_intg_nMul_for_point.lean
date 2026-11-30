-- Prove2me | solution 1 for GlobalTheory.ConvSer.intg_nMul_for_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:03:17.261118+00:00
-- url     : https://prove2.me/submissions/1b6f8605-3002-4304-9e42-c365ecec9732

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_8b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesIntegralBoundedClosure
import Definitions.hex_6f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesEvalTsumUnitDiscPropertiesStatement
import Definitions.hex_d3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesProperties
import Definitions.hex_bc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FormalGroupNatMulSeriesEvalOpenDiscProperties
import Theorems.hex_a9.hex_6b.Thm_GlobalTheory_BddAlg_intg_zero
import Theorems.hex_88.hex_1d.Thm_GlobalTheory_BddAlg_small_X
import Theorems.hex_d2.hex_e1.Thm_GlobalTheory_ConvSer_nMul_constantCoeff
import Theorems.hex_ac.hex_da.Thm_GlobalTheory_ConvSer_nMul_succ
import Theorems.hex_b6.hex_5d.Thm_GlobalTheory_ConvSer_nMul_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer
namespace GlobalTheory.ConvSer
theorem _root_.solution {K : Type} [NormedField K] [IsUltrametricDist K] (F : FormalGroup K)
    (hF : Intg F.toPowerSeries) (n : ℕ) : Intg (nMul F n) := by
  induction n with
  | zero =>
    rw [nMul_zero]
    exact GlobalTheory.BddAlg.intg_zero
  | succ n ih =>
    rw [nMul_succ]
    have hX : Intg (PowerSeries.X : PowerSeries K) := (GlobalTheory.BddAlg.small_X ()).1
    refine GlobalTheory.BddAlg.Le.subst (c := 1) (fun j => ?_) (fun j => ?_) hF
    · fin_cases j
      · exact ih
      · exact hX
    · fin_cases j
      · exact nMul_constantCoeff F n
      · exact PowerSeries.constantCoeff_X
end GlobalTheory.ConvSer
