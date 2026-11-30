-- Prove2me | solution 1 for Formalism.MainNotions.S.hyp3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:46:59.354258+00:00
-- url     : https://prove2.me/submissions/eae00cbf-9714-4ac8-8d7d-b3daab461ced

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Theorems.hex_1d.hex_90.Thm_Formalism_MainNotions_S_sqrt_xd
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
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.S
theorem _root_.solution (SzN : SizeN L) (SzM : SizeM L) : D.R.m ^ 4 ≤ D.R.f := by
  have hx : 0 < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
  have a := SzM.2
  rw [sqrt_xd L, ← Real.rpow_add hx] at a
  have b : (D.R.m : ℝ) ^ 4 ≤ (L.sc.x ^ (szTh L + (1 - L.sc.eps / 8) / 2)) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) a 4
  have b' : (L.sc.x ^ (szTh L + (1 - L.sc.eps / 8) / 2)) ^ 4 =
      L.sc.x ^ ((szTh L + (1 - L.sc.eps / 8) / 2) * ((4 : ℕ) : ℝ)) := by
    rw [Real.rpow_mul hx.le, Real.rpow_natCast]
  rw [b'] at b
  have c : L.sc.x ^ ((szTh L + (1 - L.sc.eps / 8) / 2) * ((4 : ℕ) : ℝ)) ≤ L.sc.x ^ (2 + 8 * L.sc.eps - szTh L) := by
    apply Real.rpow_le_rpow_of_exponent_le L.sc.one_lt_alt.le
    unfold szTh; have := L.sc.eps_pos; push_cast; linarith
  have d : (D.R.m : ℝ) ^ 4 ≤ (D.R.n : ℝ) := le_trans b (le_trans c SzN.1)
  have e : D.R.m ^ 4 ≤ D.R.n := by exact_mod_cast d
  unfold Ranks.f; omega
end Formalism.MainNotions.S
