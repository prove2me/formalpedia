-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.kapP_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:43:42.674137+00:00
-- url     : https://prove2.me/submissions/aa6b90c5-fe48-4e89-b68d-532f0784dfe2

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_31.hex_02.Def_Formalism_PolynomialDimension_MultinomialKLog
import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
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
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 Cde CE1 CE2 Cm Ckap H : ℝ} {X : Loc} (h : Std C0 Cde CE1 CE2 H X) (hCm : 0 ≤ Cm)
    (hCk : 0 ≤ Ckap) : 0 ≤ X.kapP C0 CE1 CE2 Cm Ckap := by
  have hk : 0 ≤ X.k := by unfold Loc.k; positivity
  have hQ : 0 ≤ X.Q := by unfold Loc.Q; positivity
  have hN : 0 ≤ X.N := by unfold Loc.N; positivity
  have hY : 0 ≤ X.Y := le_trans zero_le_one h.Y1
  have hm0 : 0 ≤ X.m0 Cm := by unfold Loc.m0 m0G4 m1G4; positivity
  have hE := h.E0nn
  have hb := h.bpos.le
  unfold Loc.kapP kappaMarginBound
  positivity
end Formalism.MainNotions.ColumnSystems.Pf
