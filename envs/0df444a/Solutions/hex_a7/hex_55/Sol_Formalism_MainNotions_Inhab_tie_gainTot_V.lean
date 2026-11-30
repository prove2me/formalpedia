-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.tie_gainTot_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:11.384945+00:00
-- url     : https://prove2.me/submissions/6c8214b2-3d15-41ec-a339-85c60b2d9982

import Definitions.hex_21.hex_12.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesCore
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Theorems.hex_8f.hex_f9.Thm_Formalism_MainNotions_Inhab_tie_gainTot_above
import Theorems.hex_8e.hex_4f.Thm_Formalism_MainNotions_Inhab_tie_gainTot_below


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {D : D7} (L0 : SizeData₂ D) (X0 : G.Inst D L0) (K : G.Consts) (dr : Set ℕ)
  (len : D.what₂.Word → D.what₂.places.Pl → ℚ) (hw : 1 ≤ L0.sc.w'' D.R.n)
  (hg : ∀ i, ¬ (G.IsResidueClassZero D (D.host.g i) ∨ G.IsSg D (D.host.g i)))
  (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → Fval L0 j w = 0)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (p : ℕ) (hp : p.Prime) :
    gainTot (tieWeightData L0 X0 K dr len hw hg hu) p = (allOf X0).gainTotV K p := by
  by_cases h : (p : ℝ) ≤ L0.sc.X'' D.R.n
  · rw [tie_gainTot_below L0 X0 K dr len hw hg hu p hp h]
    exact (if_pos h).symm
  · rw [tie_gainTot_above L0 X0 K dr len hw hg hu p (not_le.1 h)]
    exact (if_neg h).symm
end Formalism.MainNotions.Inhab
