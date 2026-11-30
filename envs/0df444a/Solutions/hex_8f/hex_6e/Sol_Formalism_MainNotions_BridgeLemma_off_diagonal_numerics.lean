-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.off_diagonal_numerics
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:36:55.861076+00:00
-- url     : https://prove2.me/submissions/c9f83921-f545-411e-aa9e-d56b0ac782d5

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (F E e A δ CA η : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hF0 : 0 ≤ F) (hF : F ≤ 1 + δ) (hE0 : 0 ≤ E)
    (hE : E ≤ δ) (he : e ≤ δ) (hA : A ≤ δ ^ 3) (hCA : 0 ≤ CA) (hη : (13 + 8 * CA) * δ ≤ η) :
    (1 + δ) * (F * E + (1 + CA * δ) * (1 + e) * F) + (1 + 1 / δ) * A ≤ 1 + η := by
  have hd1 : 0 ≤ 1 + δ := by linarith
  have a1 : (1 + e) * F ≤ (1 + δ) * (1 + δ) := by
    nlinarith [mul_nonneg (sub_nonneg.2 he) hF0, mul_nonneg hd1 (sub_nonneg.2 hF)]
  have a3 : (1 + CA * δ) * (1 + e) * F ≤ (1 + CA * δ) * ((1 + δ) * (1 + δ)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left a1 (by nlinarith [mul_nonneg hCA hδ0.le])
  have a4 : F * E ≤ (1 + δ) * δ := mul_le_mul hF hE hE0 hd1
  have a5 : (1 + 1 / δ) * A ≤ δ ^ 3 + δ ^ 2 := by
    have e : (1 + 1 / δ) * δ ^ 3 = δ ^ 3 + δ ^ 2 := by
      field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  have a6 : (1 + δ) * (F * E + (1 + CA * δ) * (1 + e) * F) ≤
      (1 + δ) * ((1 + δ) * δ + (1 + CA * δ) * ((1 + δ) * (1 + δ))) :=
    mul_le_mul_of_nonneg_left (by linarith) hd1
  have hd2 : δ ^ 2 ≤ δ := by nlinarith [mul_nonneg hδ0.le (sub_nonneg.2 hδ1)]
  have hd3 : δ ^ 3 ≤ δ := by nlinarith [mul_nonneg (pow_nonneg hδ0.le 2) (sub_nonneg.2 hδ1)]
  have hd4 : δ ^ 4 ≤ δ := by nlinarith [mul_nonneg (pow_nonneg hδ0.le 3) (sub_nonneg.2 hδ1)]
  have c2 := mul_le_mul_of_nonneg_left hd2 hCA
  have c3 := mul_le_mul_of_nonneg_left hd3 hCA
  have c4 := mul_le_mul_of_nonneg_left hd4 hCA
  have key : (1 + δ) * ((1 + δ) * δ + (1 + CA * δ) * ((1 + δ) * (1 + δ))) + (δ ^ 3 + δ ^ 2) =
      1 + 4 * δ + 6 * δ ^ 2 + 3 * δ ^ 3 + CA * δ + 3 * (CA * δ ^ 2) + 3 * (CA * δ ^ 3) + CA * δ ^ 4 := by
    ring
  have e2 : (13 + 8 * CA) * δ = 13 * δ + 8 * (CA * δ) := by ring
  linarith
end Formalism.MainNotions.BridgeLemma
