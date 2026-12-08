-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.gluing_mass_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:32:30.697513+00:00
-- url     : https://prove2.me/submissions/afc9c876-53ae-422a-a650-690b86d2d3a1

import Definitions.hex_37.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PushforwardOrthComplement
import Definitions.hex_df.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_AlphaDiscriminantHolds
import Definitions.hex_dc.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GluingProductHolds
import Definitions.hex_80.hex_4b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GluingMassHolds
import Theorems.hex_7e.hex_0e.Thm_Formalism_L2_SG_Pf_Cnt_alpha_discriminant_holds
import Theorems.hex_8b.hex_dc.Thm_Formalism_L2_SG_Pf_Cnt_gluing_product_holds
import Theorems.hex_9e.hex_ca.Thm_Formalism_L2_SG_Pf_Cnt_jordan_invariants_holds
import Theorems.hex_73.hex_b2.Thm_Formalism_L2_SG_Pf_Cnt_jordan_splitting_exists
import Theorems.hex_cc.hex_17.Thm_Formalism_L2_SG_Pf_Cnt_local_gluing_holds
import Theorems.hex_ca.hex_e1.Thm_P2M_Formalism_L2_SG_Pf_Cnt_glueMass_of__4307f531c933


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
namespace Formalism.L2.SG.Pf.Cnt
theorem _root_.solution : GlueMass :=
  glueMass_of' jordan_splitting_exists jordan_invariants_holds alpha_discriminant_holds local_gluing_holds gluing_product_holds
end Formalism.L2.SG.Pf.Cnt
