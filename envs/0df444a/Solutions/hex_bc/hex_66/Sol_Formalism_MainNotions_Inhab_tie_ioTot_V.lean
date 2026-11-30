-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.tie_ioTot_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:09:36.743227+00:00
-- url     : https://prove2.me/submissions/f8a36c45-9ad3-4916-8883-d630be10c045

import Definitions.hex_21.hex_12.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesCore
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Theorems.hex_ac.hex_2b.Thm_Formalism_MainNotions_Inhab_tie_ioTot_above
import Theorems.hex_1f.hex_f3.Thm_Formalism_MainNotions_Inhab_tie_ioTot_below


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
    ioTot (tieWeightData L0 X0 K dr len hw hg hu) p = (allOf X0).ioTotV K p := by
  by_cases h : (p : ℝ) ≤ L0.sc.X'' D.R.n
  · rw [tie_ioTot_below L0 X0 K dr len hw hg hu p hp h]
    exact (if_pos h).symm
  · rw [tie_ioTot_above L0 X0 K dr len hw hg hu p (not_le.1 h)]
    exact (if_neg h).symm
end Formalism.MainNotions.Inhab
