-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szf_finrankFE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:26:20.370614+00:00
-- url     : https://prove2.me/submissions/d73dfe4d-7441-422d-9831-d1045ccd5457

import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) : Module.finrank D.host.F D.host.E = 2 := by
  have h1 := D.host.der.finrank_E
  have h2 := D.host.der.finrank_F
  have h3 : Module.finrank ℚ D.host.F * Module.finrank D.host.F D.host.E = Module.finrank ℚ D.host.E :=
    Module.finrank_mul_finrank ℚ D.host.F D.host.E
  have hpos : 0 < Module.finrank ℚ D.host.E := Module.finrank_pos
  rw [h1, h2] at h3
  rw [h1] at hpos
  have h4 : 2 * D.R.ord * Module.finrank D.host.F D.host.E = 2 * D.R.ord * 2 := by rw [h3]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) h4
end Formalism.MainNotions.BridgeLemma
