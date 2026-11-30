-- Prove2me | solution 1 for Formalism.MainNotions.PrimeDegreeVariant.levelBound_of_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:41:37.046777+00:00
-- url     : https://prove2.me/submissions/59dbed80-20e8-4796-bd47-0c0933706d16

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open Formalism.MainNotions
variable {ε : ℝ}
namespace Formalism.MainNotions.PrimeDegreeVariant
theorem _root_.solution (D : D7) (h : 12 * frg D ≤ 1 / 3) : LevelRatioBound D := by
  unfold LevelRatioBound
  unfold frg at h
  set m : ℕ := min (D.host.g 0) (D.host.g 1) with hmdef
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_min (D.host.g_prime 0).pos (D.host.g_prime 1).pos)
  have hfr : (0 : ℝ) ≤ (D.R.f : ℝ) * D.R.r := by positivity
  have e : (D.R.f : ℝ) * D.R.r = (D.R.f : ℝ) * D.R.r / m * m := (div_mul_cancel₀ _ hm.ne').symm
  have h3 : 36 * ((D.R.f : ℝ) * D.R.r / m) ≤ 1 := by linarith
  have h2 : ((4 * D.R.f * D.R.r : ℕ) : ℝ) ≤ (m : ℝ) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h3 hm.le]
  exact Nat.cast_le.mp h2
end Formalism.MainNotions.PrimeDegreeVariant
