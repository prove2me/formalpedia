-- Prove2me | solution 1 for GlobalTheory.JointHarm.span_jointHarm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:18:59.966207+00:00
-- url     : https://prove2.me/submissions/3bd3ea74-38df-45a3-b89e-1cc3ed6287cc

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
import Definitions.hex_87.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ColumnDegrees
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
import Definitions.hex_fd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulMinorPoly
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowColWeightsAgree
import Definitions.hex_20.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FnShapeOfJointShape
import Definitions.hex_13.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthAddLeOfDisjoint
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsSubOfDisjoint
import Theorems.hex_f0.hex_1e.Thm_GlobalTheory_JointHarm_mem_harm1
import Theorems.hex_76.hex_45.Thm_GlobalTheory_JointHarm_mem_harm2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {p q r s : ℕ}
namespace GlobalTheory.JointHarm
theorem _root_.solution : Submodule.span ℂ (jointHarm p q r s) =
    (harmSub (zA Prod.swap) (zB Prod.swap) ⊓ harmSub (zC Prod.swap) (zD Prod.swap)) ⊓
      (harmSub (zA id) (zB id) ⊓ harmSub (zC id) (zD id)) := by
  rw [← Submodule.span_eq (_ ⊓ _)]
  congr 1
  ext P
  exact and_congr (mem_harm2 P) (mem_harm1 P)
end GlobalTheory.JointHarm
