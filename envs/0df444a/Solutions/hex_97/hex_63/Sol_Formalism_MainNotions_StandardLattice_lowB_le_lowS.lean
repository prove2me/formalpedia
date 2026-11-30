-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.lowB_le_lowS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:08:09.270253+00:00
-- url     : https://prove2.me/submissions/52cceca1-a3e1-4417-b24d-4b4b8955744f

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Theorems.hex_2d.hex_1b.Thm_Formalism_MainNotions_StandardLattice_scale_one_le_L

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open scoped ENNReal
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (sc : Scale) (C : ℝ) (w : ℕ → D.what₂.Tau → ℝ) (hC : 11 ≤ C) :
    lowB D sc C w ≤ lowS D sc w := by
  have hL := scale_one_le_L sc
  have h1 : 0 ≤ (D.R.m : ℝ) ^ 2 * sc.L / D.R.k := by positivity
  have h2 : 11 * sc.L ≤ C * (sc.L + (D.R.m : ℝ) ^ 2 * sc.L / D.R.k) := by nlinarith
  unfold lowB lowS
  linarith
end Formalism.MainNotions.StandardLattice
