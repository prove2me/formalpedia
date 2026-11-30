-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Std.Laeps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:41.238643+00:00
-- url     : https://prove2.me/submissions/9b5027ec-9396-4460-b31e-703d4b30a56b

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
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
theorem _root_.solution (St : Std C0 Cde CE1 CE2 1 X) : X.La C0 / X.k ≤ eps X C0 := by
  have hk0 : 0 < X.k := by linarith [St.k5]
  have hLa0 : 0 ≤ X.La C0 := by linarith [St.La1]
  unfold eps
  refine div_le_div_of_nonneg_right ?_ hk0.le
  have h1 : (1 : ℝ) ≤ X.N1 := by exact_mod_cast St.N1pos
  have := mul_le_mul_of_nonneg_right h1 hLa0
  linarith
end Std
end Formalism.MainNotions.ColumnSystems.Pf
