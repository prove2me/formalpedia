-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.rhoA_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:32:59.661477+00:00
-- url     : https://prove2.me/submissions/2779b481-9838-4cdb-a4e0-fc2bf442a3b3

import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CountCos
import Theorems.hex_11.hex_06.Thm_Formalism_MainNotions_LocalModelPeriodLattices_mat_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open Formalism.MainNotions.S Formalism.L2.SG.Pf.LocOrbSumPf Formalism.MainNotions.LocalOrbitGerms
open Classical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {m : ℕ} (a : Loc.Pt E (m + 1))
namespace Formalism.L2.SG.Pf.Coef
theorem _root_.solution : rhoA a (Formalism.DoubleCosetMeasures.pt (Formalism.MainNotions.LocalModelPeriodLattices.tr a).1 (Formalism.MainNotions.LocalModelPeriodLattices.tr a).2) = a.mat :=
  (Formalism.MainNotions.LocalModelPeriodLattices.mat_eq a).symm
end Formalism.L2.SG.Pf.Coef
