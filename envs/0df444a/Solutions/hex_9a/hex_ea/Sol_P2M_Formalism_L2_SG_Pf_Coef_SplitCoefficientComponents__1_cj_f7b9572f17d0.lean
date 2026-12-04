-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents__1_cj_f7b9572f17d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:31:26.703416+00:00
-- url     : https://prove2.me/submissions/633cf289-890a-4b23-97c7-4b98e54423c2

import Mathlib
import Definitions.hex_f0.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CornerRight
import Definitions.hex_08.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_CompOfMemR
import Definitions.hex_ad.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnipotentMatrixMapSecondComponent
import Theorems.hex_e9.hex_63.Thm_P2M_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents__1_apply_8bc000c67bb7
import Theorems.hex_e0.hex_43.Thm_P2M_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents__2_apply_c144e3b8a579

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  (M : Formalism.MainNotions.S.Loc.Model F E) (g : Formalism.MainNotions.S.Loc.SplitG M.L)
namespace Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
theorem _root_.solution (x : E) : π1 M g (M.L.cj x) = π2 M g x := by
  rw [π1_apply, g.e_cj, π2_apply, Prod.fst_swap]
end Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
