-- Prove2me | solution 1 for Formalism.L2.paraPl_sub_badPl_of_joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:32:33.650808+00:00
-- url     : https://prove2.me/submissions/9cca42ae-47bc-43e7-9343-032da9399899

import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Theorems.hex_4b.hex_46.Thm_Formalism_L2_recQPl_sub_badPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism Formalism.L2
namespace Formalism.L2
theorem _root_.solution (D : D7) (tup : D.what₂.Tup → Fin D.R.m → Host.HChar D.host.E) (hJ : QJoint D tup)
    (i : D.nd.Loc) (j : Fin D.R.m) (hj : j.1 + 1 = D.nd.j i) : paraPl D tup i j ⊆ badPl D i := by
  rw [hJ i j hj]
  exact recQPl_sub_badPl D i
end Formalism.L2
