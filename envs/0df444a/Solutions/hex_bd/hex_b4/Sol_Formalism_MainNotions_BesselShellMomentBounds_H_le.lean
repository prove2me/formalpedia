-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.H_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:43:37.13594+00:00
-- url     : https://prove2.me/submissions/ed00d6e7-759f-4a6a-95bb-3b5dc007b135

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (b CardSubmodulesOfIndexLePow C2 E ka X : ℝ) (m r : ℕ) (hrm : r ≤ m) (hb : 1 ≤ b) (hka : 0 < ka) (hE : 0 ≤ E)
    (hC2 : CardSubmodulesOfIndexLePow + E ≤ C2) (hX : X ≤ b ^ E) :
    b ^ (CardSubmodulesOfIndexLePow * (m : ℝ)) * (1 + 1 / ka) ^ m * (max 1 X) ^ r ≤ b ^ (C2 * (m : ℝ)) * (1 + 1 / ka) ^ m := by
  have hb0 : (0:ℝ) < b := by linarith
  have hbE : 1 ≤ b ^ E := Real.one_le_rpow hb hE
  have hmax : max 1 X ≤ b ^ E := max_le hbE hX
  have hm0 : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
  have h1 : (max 1 X) ^ r ≤ b ^ (E * (m:ℝ)) := by
    calc (max 1 X) ^ r ≤ (b ^ E) ^ r := pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmax r
      _ = b ^ (E * (r:ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
      _ ≤ b ^ (E * (m:ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hb (mul_le_mul_of_nonneg_left (by exact_mod_cast hrm) hE)
  have h2 : b ^ (CardSubmodulesOfIndexLePow * (m:ℝ)) * b ^ (E * (m:ℝ)) ≤ b ^ (C2 * (m:ℝ)) := by
    rw [← Real.rpow_add hb0]
    apply Real.rpow_le_rpow_of_exponent_le hb
    nlinarith
  have hk : 0 ≤ (1 + 1 / ka) ^ m := pow_nonneg (by have := one_div_pos.mpr hka; linarith) _
  have hA : 0 ≤ b ^ (CardSubmodulesOfIndexLePow * (m:ℝ)) := Real.rpow_nonneg hb0.le _
  calc b ^ (CardSubmodulesOfIndexLePow * (m:ℝ)) * (1 + 1 / ka) ^ m * (max 1 X) ^ r
      ≤ b ^ (CardSubmodulesOfIndexLePow * (m:ℝ)) * (1 + 1 / ka) ^ m * b ^ (E * (m:ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hA hk)
    _ = (b ^ (CardSubmodulesOfIndexLePow * (m:ℝ)) * b ^ (E * (m:ℝ))) * (1 + 1 / ka) ^ m := by ring
    _ ≤ b ^ (C2 * (m:ℝ)) * (1 + 1 / ka) ^ m := mul_le_mul_of_nonneg_right h2 hk
end Formalism.MainNotions.BesselShellMomentBounds
