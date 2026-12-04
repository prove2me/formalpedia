-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEP2Core.relIndex_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:55:07.787542+00:00
-- url     : https://prove2.me/submissions/c183a9e6-8b51-4476-bbaf-50049d28a732

import Mathlib
import Definitions.hex_c5.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_IdxCocycle
import Definitions.hex_b5.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjSub
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Core
open Formalism.L2.SG.Pf.IndexCocycleOrbits
variable {G : Type} [Group G]
namespace Formalism.L2.SG.Pf.ProdEP2Core
theorem _root_.solution (s : G) (X Y : Subgroup G) : (cj s X).relIndex (cj s Y) = X.relIndex Y := Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj s⁻¹).injective
end Formalism.L2.SG.Pf.ProdEP2Core
