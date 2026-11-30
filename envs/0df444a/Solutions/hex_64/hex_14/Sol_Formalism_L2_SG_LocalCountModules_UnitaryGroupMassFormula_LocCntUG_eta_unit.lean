-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.eta_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:37:43.869553+00:00
-- url     : https://prove2.me/submissions/16433b61-7df8-4a0b-89b3-8beab9c17aaf

import Definitions.hex_50.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_OmPMemSpan
import Definitions.hex_11.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_DecompU
import Theorems.hex_72.hex_cd.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_nu_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
theorem _root_.solution (f f' : Fin (r + 1) → V) (T T' : F) (hF' : Formalism.MainNotions.ThinScalesBound.FrameK H f' T')
    (hD : IsUnit (H.Dl f f' (r + 1)))
    (hG : IsUnit (H.Dl f f' (r + 1) * M.L.cj (H.Dl f f' (r + 1)) -
      algebraMap F E (T * T') * (H.Dl f f' r * M.L.cj (H.Dl f f' r)))) :
    IsUnit (1 + algebraMap F E T * H.h (omP H f f') (omP H f f')) := by
  have key : (1 + algebraMap F E T * H.h (omP H f f') (omP H f f')) *
      (H.Dl f f' (r + 1) * M.L.cj (H.Dl f f' (r + 1))) =
      H.Dl f f' (r + 1) * M.L.cj (H.Dl f f' (r + 1)) -
        algebraMap F E (T * T') * (H.Dl f f' r * M.L.cj (H.Dl f f' r)) := by
    rw [map_mul]
    linear_combination (algebraMap F E T) * nu_mul H f f' T' hF' hD
  have : IsUnit ((1 + algebraMap F E T * H.h (omP H f f') (omP H f f')) *
      (H.Dl f f' (r + 1) * M.L.cj (H.Dl f f' (r + 1)))) := by rw [key]; exact hG
  exact isUnit_of_mul_isUnit_left this
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
