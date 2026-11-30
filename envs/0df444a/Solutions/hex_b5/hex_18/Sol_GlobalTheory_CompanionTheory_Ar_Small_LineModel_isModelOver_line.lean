-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.LineModel.isModelOver_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:53:50.735967+00:00
-- url     : https://prove2.me/submissions/6c678225-e9d0-48b3-b928-8f4cffc9788a

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplierLine
import Theorems.hex_c7.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Small_LineModel_liesOver_rat
import Theorems.hex_27.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_birational_y_fdd488b9eb35
import Theorems.hex_92.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isArithVar_y__5050707623b3
import Theorems.hex_ff.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_liesOver_rat_bf303d651eea


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.LineModel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel
open ProjLine
namespace GlobalTheory.CompanionTheory.Ar.Small.LineModel
theorem _root_.solution : IsModelOver (ι := GlobalTheory (Fin 2)) y ℚ 1 where
  one_le := le_rfl
  arith := isArithVar_y'
  bir := birational_y
  uniq z hz := ⟨Rat.castHom ℂ, liesOver_rat y _ hz, fun _ _ => Subsingleton.elim _ _⟩
end GlobalTheory.CompanionTheory.Ar.Small.LineModel
