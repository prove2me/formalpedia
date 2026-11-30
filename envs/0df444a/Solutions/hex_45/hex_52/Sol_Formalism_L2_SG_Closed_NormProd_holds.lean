-- Prove2me | solution 1 for Formalism.L2.SG.Closed.NormProd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:32:16.028294+00:00
-- url     : https://prove2.me/submissions/54f310b4-43ce-4191-b3d3-3790b1be4e8a

import Definitions.hex_d9.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Volumes
import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Definitions.hex_3d.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_VolSemiDirect
import Definitions.hex_0c.hex_97.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LevelKSplit
import Definitions.hex_ae.hex_3d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_VolumeUnipotentOne
import Definitions.hex_2d.hex_62.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_VolStabSW
import Definitions.hex_a0.hex_5e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SupportDatum
import Definitions.hex_4f.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocProdFormula
import Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_LocProdFormula
import Definitions.hex_6d.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiffGenLoc
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_71.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_VolumeNormalizedOne
import Theorems.hex_b0.hex_15.Thm_Formalism_MainNotions_BridgeLemma_szf_finrankFE
import Theorems.hex_05.hex_35.Thm_local_product_formula


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed
namespace Formalism.L2.SG.Closed
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.L2.SG.SupportG.NormProd D := by
  intro δ M hA x hx
  exact local_product_formula D.host.F D.host.E (Formalism.MainNotions.BridgeLemma.szf_finrankFE D) D.conjF D.s.atP M
    (fun p => (hA p).1) x hx
end Formalism.L2.SG.Closed
