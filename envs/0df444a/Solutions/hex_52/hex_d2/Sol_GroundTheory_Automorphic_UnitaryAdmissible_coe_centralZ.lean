-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryAdmissible.coe_centralZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:34:00.907481+00:00
-- url     : https://prove2.me/submissions/3d5a768f-79dc-4551-a339-7474568690bd

import Mathlib
import Definitions.hex_70.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsAreCuspForms
import Definitions.hex_2e.hex_b6.Def_GroundTheory_AutomorphicForms_DixmierMalliavinBasic
import Definitions.hex_7b.hex_9a.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspCentral
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open NumberField NumberField.InfinitePlace AutomorphicForm CuspidalSpectrum Reduction
open scoped NumberField.AdeleRing
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.UnitaryAdmissible
theorem _root_.solution :
    ((centralZ K n : (isExpLieAlgebra K n).lieSubalgebra) : ArchMatrix K n) =
      algebraMap ℝ (ArchMatrix K n) (centralExp K n) := rfl
end GroundTheory.Automorphic.UnitaryAdmissible
