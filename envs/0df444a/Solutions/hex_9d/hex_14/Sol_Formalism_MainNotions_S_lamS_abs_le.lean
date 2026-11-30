-- Prove2me | solution 1 for Formalism.MainNotions.S.lamS_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:46:14.144871+00:00
-- url     : https://prove2.me/submissions/22cfb009-d2a0-4d97-a354-27bf47d6ede8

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
import Theorems.hex_98.hex_07.Thm_Formalism_MainNotions_S_lamS_lo
import Theorems.hex_9e.hex_09.Thm_Formalism_MainNotions_S_lamS_hi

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
variable {D : D7}
namespace Formalism.MainNotions.S
theorem _root_.solution (τ : D.what₂.Tau) (B : ℝ)
    (hv : ∀ l, 1 ≤ l → l ≤ D.R.k - 1 → 0 ≤ vOne D τ l ∧ vOne D τ l ≤ B)
    (hb : ∀ j, 1 ≤ j → j ≤ D.R.m → 0 ≤ bOne D τ j ∧ bOne D τ j ≤ B) (i : Fin D.R.r) :
    |lamS D.R (D.hc τ) i| ≤ B := by
  by_cases hi : i.val < D.R.k - 1
  · rw [lamS_lo τ i hi]
    obtain ⟨v0, v1⟩ := hv (i.val + 1) (by omega) (by omega)
    rwa [abs_of_nonneg v0]
  · rw [lamS_hi τ i hi, abs_neg]
    have hi' := i.isLt
    have hr : D.R.r = D.R.k + D.R.m - 1 := rfl
    have hk := D.R.m_add_three_le_k
    obtain ⟨b0, b1⟩ := hb (i.val - (D.R.k - 1) + 1) (by omega) (by omega)
    rwa [abs_of_nonneg b0]
end Formalism.MainNotions.S
