-- Prove2me | solution 1 for Formalism.MainNotions.J.family_levelPrime_summary_simple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:38.963595+00:00
-- url     : https://prove2.me/submissions/b193a5de-78ae-4ac3-b7fe-d4ccb143a0d3

import Definitions.hex_95.hex_84.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLb
import Definitions.hex_f7.hex_68.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLd
import Definitions.hex_2e.hex_42.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_LenAtT
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Theorems.hex_fa.hex_82.Thm_Formalism_BasicNotions_D7_locSpan
import Theorems.hex_a8.hex_4c.Thm_Formalism_MainNotions_J_family_levelPrime_summary
import Theorems.hex_32.hex_28.Thm_Formalism_MainNotions_J_lenAtT
import Theorems.hex_a4.hex_45.Thm_Formalism_MainNotions_J_locSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C C1 : ℝ) (hC1 : 0 ≤ C1)
    (hE : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      (∀ u, product_first_zeroth_parts.Conclusion2 (Fm.D x i) u) ∧ (∀ u, product_first_zeroth_parts.Conclusion5 (Fm.D x i) u C) ∧
      LevelPrimeSizeBounds (Fm.D x i) (Fm.L x i) C1 ∧ ∀ u, product_first_zeroth_parts.HidaSetting (Fm.D x i) u) :
    LocalQuadraticParts.LevelTFamily Fm := by
  obtain ⟨x0, hE⟩ := hE
  refine family_levelPrime_summary Fm C C1 hC1 ⟨max x0 (Fm.x1 + 1), fun x hx i => ?_⟩
  have e0 : x ≥ x0 := le_trans (le_max_left _ _) hx
  have e1 : Fm.x1 < x := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hx)
  obtain ⟨a, b, c, d⟩ := hE x e0 i
  exact ⟨a, b, locSpan _, lenAtT _ _ (Fm.ex x e1 i).lat.atT, c, d⟩
end Formalism.MainNotions.J
