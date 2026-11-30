-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.HomI_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:59:33.560405+00:00
-- url     : https://prove2.me/submissions/c8057578-4d90-44e2-9d6b-d6633d6fe6c9

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (W : WeightAlgebra.PJ D B P j)
namespace Formalism.MainNotions.ThetaNormsAndLinks
theorem _root_.solution {f g : W.Forms} (hf : HomI W f) (hg : HomI W g) : HomI W (f * g) := by
  obtain ⟨⟨w, F, rfl⟩, h1⟩ := hf
  obtain ⟨⟨w', G, rfl⟩, h2⟩ := hg
  refine ⟨?_, fun la y => ?_⟩
  · obtain ⟨H, hH⟩ := W.inc_mul w w' F G
    exact ⟨_, H, hH⟩
  · rw [W.vAt_mul]; exact add_nonneg (h1 la y) (h2 la y)
end Formalism.MainNotions.ThetaNormsAndLinks
