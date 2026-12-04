-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.classItemsAt_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:18:06.778772+00:00
-- url     : https://prove2.me/submissions/5b527078-924a-494e-9b44-3f42369ab719

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_DiscreteSeriesOfFormalDegree
import Definitions.hex_7a.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassZero
import Theorems.hex_8c.hex_d0.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_genusMassAt_zero
import Theorems.hex_43.hex_79.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_classFinAt_zero
import Theorems.hex_6f.hex_92.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_classMassAt_zero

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
theorem _root_.solution (D : D7) : ClassItemsAt D 0 :=
  ⟨genusMassAt_zero D, classFinAt_zero D, classMassAt_zero D⟩
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
