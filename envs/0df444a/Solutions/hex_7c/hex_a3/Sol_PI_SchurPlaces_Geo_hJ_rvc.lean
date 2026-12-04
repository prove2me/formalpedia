-- Prove2me | solution 1 for PI.SchurPlaces.Geo.hJ_rvc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:33:08.71541+00:00
-- url     : https://prove2.me/submissions/ba75d599-7df4-4360-a753-30ada130e31a

import Mathlib
import Definitions.hex_a9.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurCoreA
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_90.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SmatUnitary
import Definitions.hex_d7.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClmEqZeroOfSpan
import Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
import Theorems.hex_85.hex_2b.Thm_Formalism_L2_SG_PoincareInHH_Cut_hJ_crd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.Pf.UkEmb
open PI PI.SchurPlaces PI.SchurPlaces.Geo
open PI.SchurPlaces Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace PI.SchurPlaces.Geo
theorem _root_.solution (v : InfinitePlace X.B.I.F) (p p' : (VS D).V) :
    hJ (X.B.I.ε v) (rvc X v p) (rvc X v p') = X.B.I.φ v (X.ιE.symm ((VS D).hT p p')) := by
  rw [X.φ_eq, RingEquiv.apply_symm_apply]
  first
  | exact Formalism.L2.SG.PoincareInHH.Cut.hJ_crd X v p p'
  | exact Formalism.L2.SG.PoincareInHH.Cut.hJ_crd v p p'
  | exact Formalism.L2.SG.PoincareInHH.Cut.hJ_crd (X := X) v p p'
end PI.SchurPlaces.Geo
