-- Prove2me | solution 1 for Formalism.MainNotions.Pk.stmtPairF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:40:51.471953+00:00
-- url     : https://prove2.me/submissions/b111d10c-9a4d-4981-9be7-929c19671909

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_52.hex_21.Def_Formalism_SharpRestriction_SmoothDesignExistence_LatticeIndexTer
import Definitions.hex_46.hex_f5.Def_Formalism_SharpRestriction_SmoothDesignExistence_WithSmOfWithCh
import Definitions.hex_ad.hex_68.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLw
import Definitions.hex_a7.hex_74.Def_Formalism_SharpRestriction_SmoothDesignExistence_FamilyLevelPrimeInputsOfSizes
import Theorems.hex_4e.hex_11.Thm_Formalism_MainNotions_J_pairing_integrality_both_sides


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pk
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable {eps : ℝ} (Fm : FamP eps)
variable {Fm}
namespace Formalism.MainNotions.Pk
theorem _root_.solution : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), WeightDegreeSizes.PairingFromIntegrality (Fm.D x i) (Fm.X x i) (Fm.ex x hx i).tw :=
  fun x hx i => J.pairing_integrality_both_sides _ _
end Formalism.MainNotions.Pk
