-- Prove2me | solution 1 for GlobalTheory.SelfDualIsom.landherrSelfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:19:43.853536+00:00
-- url     : https://prove2.me/submissions/721022d4-2bd8-4eb9-a464-8d280fac58a7

import Mathlib
import Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
import Definitions.hex_3b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsScaledIsometry
import Definitions.hex_88.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasseNormTheoremQuadraticExtension
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LandherrSelfDual
import Theorems.hex_4d.hex_45.Thm_GlobalTheory_QNorm_hasseNormSt
import Theorems.hex_11.hex_87.Thm_GlobalTheory_SelfDualIsom_exists_scaled_isometry


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace GlobalTheory.SelfDualIsom
theorem _root_.solution : Formalism.L2.Pj.LandherrSelfDual := by
  unfold Formalism.L2.Pj.LandherrSelfDual
  exact GlobalTheory.SelfDualIsom.exists_scaled_isometry GlobalTheory.QNorm.hasseNormSt
end GlobalTheory.SelfDualIsom
