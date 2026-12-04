-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.cjT_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:21:58.6271+00:00
-- url     : https://prove2.me/submissions/511b326b-97c5-4cce-9752-cc53ae8e178e

import Mathlib
import Definitions.hex_aa.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LiftOrbOf
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Definitions.hex_cb.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CjTFromBlocks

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
variable {K : Type*} [CommRing K] (cj : K →+* K) {n : Type*} [Fintype n] [DecidableEq n]
namespace Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
theorem _root_.solution {l m n : Type*} [Fintype m] (A : Matrix l m K) (B : Matrix m n K) :
    cjT cj (A * B) = cjT cj B * cjT cj A := by
  unfold cjT
  rw [Matrix.map_mul, Matrix.transpose_mul]
end Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
