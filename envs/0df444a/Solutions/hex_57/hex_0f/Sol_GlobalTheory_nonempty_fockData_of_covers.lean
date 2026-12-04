-- Prove2me | solution 1 for GlobalTheory.nonempty_fockData_of_covers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:58:48.443903+00:00
-- url     : https://prove2.me/submissions/974deaf3-c407-407d-820f-10688c6d2172

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_ae.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyFockModelUnitaryDualPairStatement
import Definitions.hex_6d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyFockModelOfUnitaryPairCovers
import Theorems.hex_f2.hex_40.Thm_GlobalTheory_T_nonempty_fockModel_unitary_dual_pair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (p q r s : ℕ) (T0 : GrpData (p * r + q * s) (p * s + q * r)) (T1 : GrpData p q)
      (T2 : GrpData r s), Nonempty (FockData T0 T1 T2) :=
  GlobalTheory.T.nonempty_fockModel_unitary_dual_pair
end GlobalTheory
