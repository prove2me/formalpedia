-- Prove2me | solution 2 for GlobalTheory.FourClauses.irreducibleAdmissibleGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:30:38.478629+00:00
-- url     : https://prove2.me/submissions/ea8b52ee-766a-4354-bd39-3ce99d7f04ea

import Mathlib
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_98.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsSideMore
import Definitions.hex_8d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleGL
import Theorems.hex_d7.hex_b4.Thm_GlobalTheory_CompanionTheory_Published_bernsteinZelevinskyFiniteness
import Theorems.hex_3a.hex_8b.Thm_GlobalTheory_FourClauses_adm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace GlobalTheory.FourClauses
theorem _root_.solution : GlobalTheory.Published.IrreducibleAdmissibleGL :=
  GlobalTheory.FourClauses.adm GlobalTheory.CompanionTheory.Published.bernsteinZelevinskyFiniteness
end GlobalTheory.FourClauses
