-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Std.twoP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:43:33.873108+00:00
-- url     : https://prove2.me/submissions/cea4b1b6-ca57-498c-8915-52d0932a4291

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Theorems.hex_a0.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_eps_ge
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_98.hex_a7.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_p1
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ} {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace Std
theorem _root_.solution (St : Std C0 Cde CE1 CE2 1 X) : 2 * (X.b' / X.p) ≤ eps X C0 * X.b' := by
  have hk5 := St.k5
  have hk0 : 0 < X.k := by linarith
  have hp0 : (0 : ℝ) < X.p := by linarith [St.p1]
  have hpk : X.k ^ 2 ≤ (X.p : ℝ) := by
    have h1 := St.pk
    have h2 := St.Y1
    have h3 : (1 : ℝ) ≤ X.Y ^ 2 := one_le_pow₀ h2
    have : X.k ^ 2 * 1 ≤ X.k ^ 2 * X.Y ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have h1 : 2 / (X.p : ℝ) ≤ 1 / X.k := by
    rw [div_le_div_iff₀ hp0 hk0]
    have : 5 * X.k ≤ X.k ^ 2 := by nlinarith
    linarith
  have h2 : 2 * (X.b' / X.p) = 2 / (X.p : ℝ) * X.b' := by ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right (h1.trans St.eps_ge) St.bpos.le
end Std
end Formalism.MainNotions.ColumnSystems.Pf
