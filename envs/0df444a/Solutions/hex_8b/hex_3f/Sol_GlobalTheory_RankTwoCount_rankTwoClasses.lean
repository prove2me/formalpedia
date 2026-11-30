-- Prove2me | solution 1 for GlobalTheory.RankTwoCount.rankTwoClasses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:06:03.056065+00:00
-- url     : https://prove2.me/submissions/94a6757f-15f4-49ff-b22a-5ae3a444fc53

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_3c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassNumberLeMinkowskiCount
import Definitions.hex_60.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplexStatement
import Definitions.hex_c3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnimodularPlaneSplitAlongVectorStatement
import Definitions.hex_25.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardUnimodularGluingsTwoLinesLeStatement
import Definitions.hex_ff.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardRealGeneratedIdealsLeStatement
import Definitions.hex_e9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsShortVectorUnimodularHermitianLatticeRankTStatement
import Definitions.hex_44.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardRankOneHermitianLatticeClassesLeStatement
import Definitions.hex_00.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RankTwoDefiniteUnimodularHermitianClassBound
import Theorems.hex_10.hex_23.Thm_GlobalTheory_RankTwoCount_card_glueData_le
import Theorems.hex_f4.hex_e7.Thm_GlobalTheory_RankTwoCount_defClassNum_le_card
import Theorems.hex_f2.hex_1a.Thm_GlobalTheory_T_ncard_realGenerated_ideals_le
import Theorems.hex_53.hex_7c.Thm_GlobalTheory_T_rootDiscr_ge_three_halves_of_isTotallyComplex
import Theorems.hex_c2.hex_e7.Thm_GlobalTheory_classNumber_le_minkowski_count
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.RankTwoCount
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.RankTwoCount
theorem _root_.solution : RankTwoClasses := by
  intro E _ _ _ hE
  obtain ⟨hdeg, -, hrd, hsq⟩ := GlobalTheory.T.rootDiscr_ge_three_halves_of_isTotallyComplex E hE.1
  set f := Formalism.HermitianLatticesTheory.fDeg E with hf
  set ρ := 2 * Formalism.HermitianLatticesTheory.vInv E with hρ
  have hρ1 : 1 ≤ ρ := by linarith
  have hY : 1 ≤ ρ ^ f := one_le_pow₀ hρ1
  have h1 := (defClassNum_le_card hE).trans (card_glueData_le hE _ hY)
  have h2 : ((realIdeals E (ρ ^ f)).ncard : ℝ) ≤ ρ ^ f * (1 + Real.log (ρ ^ f)) ^ f :=
    (GlobalTheory.T.ncard_realGenerated_ideals_le E hE _ hY).2
  have h3 := GlobalTheory.classNumber_le_minkowski_count E
  rw [← hf, ← hρ] at h1
  rw [hsq, hdeg] at h3
  rw [Real.log_pow] at h2 h3
  have h4 : ((⌊(ρ ^ f) ^ 2⌋₊ : ℕ) : ℝ) ≤ (ρ ^ f) ^ 2 := Nat.floor_le (by positivity)
  have hL : 0 ≤ 1 + f * Real.log ρ := by
    have := Real.log_nonneg hρ1
    positivity
  refine (ENat.toENNReal_le.2 h1).trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  set L := 1 + f * Real.log ρ
  calc _ ≤ (ρ ^ f * L ^ f) * ((ρ ^ f * L ^ (2 * f) * 2 ^ f) * ((ρ ^ f * L ^ (2 * f) * 2 ^ f) * (ρ ^ f) ^ 2)) := by
        gcongr
    _ = _ := by
        have h44 : (4 : ℝ) ^ f = 2 ^ f * 2 ^ f := by rw [← mul_pow]; norm_num
        rw [h44]
        clear_value L ρ f
        ring
end GlobalTheory.RankTwoCount
