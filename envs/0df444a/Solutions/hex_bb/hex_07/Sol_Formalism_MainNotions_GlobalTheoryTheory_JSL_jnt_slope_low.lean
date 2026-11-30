-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JSL.jnt_slope_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:57:20.32191+00:00
-- url     : https://prove2.me/submissions/422c8dea-dd27-4a50-8541-2087eb82557d

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_19.hex_f6.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSL_jnt_le_help
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JSL
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JSL
theorem _root_.solution (nT a La k f m lT lk B Sc Lx C5 Cp cL Cc S1 : ℝ)
    (hnT : 0 ≤ nT) (ha : 0 ≤ a) (hLa0 : 0 ≤ La) (hk0 : 0 < k) (hf0 : 0 ≤ f) (hm0 : 0 ≤ m) (hmk : m ≤ k)
    (hlT0 : 0 ≤ lT) (hlTLa : lT ≤ Cc * m * La) (hlk0 : 0 ≤ lk) (hlk : lk ≤ 5 * La)
    (hB0 : 0 ≤ B) (hSc0 : 0 ≤ Sc) (hScB : Sc ≤ B) (hLx0 : 0 ≤ Lx) (hLxLa : Lx ≤ La)
    (hC5 : C5 ≤ Cp) (hCp : 0 ≤ Cp) (hcL : 0 ≤ cL) (hCc : 0 ≤ Cc)
    (hfkB : f * k * B ≤ nT * a) (hfk2 : f * k ^ 2 ≤ nT * a) (hS1 : S1 ≤ nT * (2 * a / k * lT)) :
    -((2 * Cc + Cp * (12 + Cc + cL)) * nT * a * La * (1 + m / k)) ≤
      -S1 - C5 * nT * a * lk - C5 * f * k * B * lk - C5 * f * Sc * lT - C5 * f * k ^ 2 * (cL * Lx) := by
  have hP0 : 0 ≤ nT * a := mul_nonneg hnT ha
  have hW0 : 0 ≤ nT * a * La := mul_nonneg hP0 hLa0
  have hr0 : 0 ≤ m / k := div_nonneg hm0 hk0.le
  have hfmB : f * m * B ≤ nT * a :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmk hf0) hB0).trans hfkB
  have s1 : S1 ≤ nT * a * La * (2 * Cc) * (m / k) := by
    refine hS1.trans ?_
    calc nT * (2 * a / k * lT) ≤ nT * (2 * a / k * (Cc * m * La)) := by
          apply mul_le_mul_of_nonneg_left _ hnT
          exact mul_le_mul_of_nonneg_left hlTLa (by positivity)
      _ = nT * a * La * (2 * Cc) * (m / k) := by field_simp
  have t2 : C5 * nT * a * lk ≤ Cp * (nT * a * La * 5) := by
    calc C5 * nT * a * lk = C5 * (nT * a * lk) := by ring
      _ ≤ Cp * (nT * a * (5 * La)) :=
          jnt_le_help hC5 hCp (mul_nonneg hP0 hlk0) (mul_le_mul_of_nonneg_left hlk hP0)
      _ = _ := by ring
  have t3 : C5 * f * k * B * lk ≤ Cp * (nT * a * La * 5) := by
    calc C5 * f * k * B * lk = C5 * (f * k * B * lk) := by ring
      _ ≤ Cp * ((nT * a) * (5 * La)) :=
          jnt_le_help hC5 hCp (mul_nonneg (mul_nonneg (mul_nonneg hf0 hk0.le) hB0) hlk0)
            (mul_le_mul hfkB hlk hlk0 hP0)
      _ = _ := by ring
  have q4 : f * Sc * lT ≤ (nT * a) * (Cc * La) := by
    calc f * Sc * lT ≤ f * B * lT :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScB hf0) hlT0
      _ ≤ f * B * (Cc * m * La) := mul_le_mul_of_nonneg_left hlTLa (mul_nonneg hf0 hB0)
      _ = (f * m * B) * (Cc * La) := by ring
      _ ≤ (nT * a) * (Cc * La) := mul_le_mul_of_nonneg_right hfmB (mul_nonneg hCc hLa0)
  have t4 : C5 * f * Sc * lT ≤ Cp * (nT * a * La * Cc) := by
    calc C5 * f * Sc * lT = C5 * (f * Sc * lT) := by ring
      _ ≤ Cp * ((nT * a) * (Cc * La)) :=
          jnt_le_help hC5 hCp (mul_nonneg (mul_nonneg hf0 hSc0) hlT0) q4
      _ = _ := by ring
  have t5 : C5 * f * k ^ 2 * (cL * Lx) ≤ Cp * (nT * a * La * cL) := by
    calc C5 * f * k ^ 2 * (cL * Lx) = C5 * (f * k ^ 2 * (cL * Lx)) := by ring
      _ ≤ Cp * ((nT * a) * (cL * La)) :=
          jnt_le_help hC5 hCp (mul_nonneg (mul_nonneg hf0 (by positivity)) (mul_nonneg hcL hLx0))
            (mul_le_mul hfk2 (mul_le_mul_of_nonneg_left hLxLa hcL) (mul_nonneg hcL hLx0) hP0)
      _ = _ := by ring
  have n1 := mul_nonneg hCc hW0
  have n2 := mul_nonneg hCp hW0
  have n3 : 0 ≤ Cp * (nT * a * La) * (m / k) * (12 + Cc + cL) :=
    mul_nonneg (mul_nonneg n2 hr0) (by linarith)
  have e : (2 * Cc + Cp * (12 + Cc + cL)) * nT * a * La * (1 + m / k) =
      nT * a * La * (2 * Cc) * (m / k) + Cp * (nT * a * La * 5) + Cp * (nT * a * La * 5) +
        Cp * (nT * a * La * Cc) + Cp * (nT * a * La * cL) +
        (2 * (Cc * (nT * a * La)) + 2 * (Cp * (nT * a * La)) +
          Cp * (nT * a * La) * (m / k) * (12 + Cc + cL)) := by ring
  rw [e]
  linarith
end Formalism.MainNotions.GlobalTheoryTheory.JSL
