-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.genusMassAt_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:46:58.992072+00:00
-- url     : https://prove2.me/submissions/6f88da71-1fbf-4234-ab55-9923536aff36

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_7a.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassZero
import Theorems.hex_c1.hex_a3.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_mass_of_subsingleton
import Theorems.hex_3d.hex_5b.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_subsingleton_of_rank_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (D : D7) : GenusMassAt D 0 := by
  intro W _ _ hrk
  have := subsingleton_of_rank_zero W hrk
  rw [mass_of_subsingleton]
  unfold massI
  rw [mass_of_subsingleton]
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
