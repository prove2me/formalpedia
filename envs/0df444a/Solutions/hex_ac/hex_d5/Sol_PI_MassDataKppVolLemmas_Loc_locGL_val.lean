-- Prove2me | solution 1 for PI.MassDataKppVolLemmas.Loc_locGL_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:18:38.843131+00:00
-- url     : https://prove2.me/submissions/644b3ca2-5b10-45e8-a0c8-aaf883a3465f

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_c2.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocLocGLInvVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
namespace PI.MassDataKppVolLemmas
theorem _root_.solution (e : A) (he : e * e = e) (g : GL n A) :
    ((locGL e he g : GL n A) : Matrix n n A) = locM e (g : Matrix n n A) := rfl
end PI.MassDataKppVolLemmas
