-- Prove2me | solution 1 for Formalism.MainNotions.S.Bridge.gfOfRelPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:40:24.665154+00:00
-- url     : https://prove2.me/submissions/13a2fd77-1158-4c60-8c92-58b7d9d51ece

import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Theorems.hex_38.hex_64.Thm_Formalism_MainNotions_S_Bridge_leadMinor_cell
import Theorems.hex_0c.hex_f9.Thm_Formalism_MainNotions_S_Bridge_normSq_leadMinor_ZhatO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Bridge
theorem _root_.solution (D : D7) : GfOfRelPt D := by
  unfold GfOfRelPt
  intro z z' γ p hp
  obtain ⟨-, ⟨L, U, hL, hU, hZ⟩, -⟩ := hp
  have hm : ∀ (l : ℕ) (hl : l ≤ D.R.rS + 1),
      Complex.normSq (leadMinor (Formalism.QuantumDeterminants.Zhat D.R.k D.R.rS z z' γ) l hl) =
        Complex.normSq (leadMinor (ptMat p) l hl) := by
    intro l hl
    rw [← normSq_leadMinor_ZhatO, hZ, leadMinor_cell L (ptMat p) U hL hU]
  unfold Gf Gpt
  rw [← hm, ← hm]
  rfl
end Formalism.MainNotions.S.Bridge
