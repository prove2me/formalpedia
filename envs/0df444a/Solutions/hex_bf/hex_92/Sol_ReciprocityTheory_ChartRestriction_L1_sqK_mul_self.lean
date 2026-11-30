-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.sqK_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T13:41:05.245209+00:00
-- url     : https://prove2.me/submissions/38879ebe-6317-444b-be44-e028005a4868

import Mathlib
import Definitions.hex_dd.hex_44.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGDefs
import Definitions.hex_bb.hex_c1.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQuadInt
import Definitions.hex_1c.hex_66.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModPrincNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane
open NumberField IsDedekindDomain Formalism.L2.Th1.CM Neutral.HilbertClassField
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (d : ℕ) : sqK d * sqK d = -(d : KQ d) := by
  apply Subtype.ext
  have := sqD_sq d
  simp [sqK, ← this, sq]
end ReciprocityTheory.ChartRestriction.L1
