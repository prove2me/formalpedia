-- Prove2me | solution 1 for PI.SchurPlaces.Geo.uMat_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:00:13.503757+00:00
-- url     : https://prove2.me/submissions/a22254da-72f4-47e9-a936-6700cd303354

import Mathlib
import Definitions.hex_a9.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurCoreA
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_90.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SmatUnitary
import Definitions.hex_d7.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClmEqZeroOfSpan
import Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix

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
namespace PI.SchurPlaces.Geo
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (a : Formalism.REAL.UJ ε) :
    (uMat a)ᴴ * Formalism.REAL.Jm ε * uMat a = Formalism.REAL.Jm ε := by
  exact a.2
end PI.SchurPlaces.Geo
