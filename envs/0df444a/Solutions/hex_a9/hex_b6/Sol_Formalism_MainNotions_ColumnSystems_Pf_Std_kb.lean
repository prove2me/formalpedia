-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Std.kb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:00:31.688134+00:00
-- url     : https://prove2.me/submissions/588d9237-d219-475e-9dd3-72648fbf3e5b

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_6b.hex_83.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_kYLab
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
open Formalism.MainNotions.ColumnSystems.Pf.Std
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf.Std
theorem _root_.solution (S : Std C0 Cde CE1 CE2 H X) : X.k * X.b' ≤ X.a := by
  have h := kYLab S
  have hk0 : 0 ≤ X.k := by have := k5 S; linarith
  have hY := S.Y1
  have hLa := S.La1
  have hYL : 1 ≤ X.Y * X.La C0 := by nlinarith
  have hkb : 0 ≤ X.k * X.b' := mul_nonneg hk0 S.bpos.le
  have h' : X.k * X.b' * 1 ≤ X.k * X.b' * (X.Y * X.La C0) := mul_le_mul_of_nonneg_left hYL hkb
  nlinarith
end Formalism.MainNotions.ColumnSystems.Pf.Std
