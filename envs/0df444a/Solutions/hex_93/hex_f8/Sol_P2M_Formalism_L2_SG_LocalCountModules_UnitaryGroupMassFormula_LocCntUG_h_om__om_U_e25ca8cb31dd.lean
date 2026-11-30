-- Prove2me | solution 1 for P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_h_om__om_U_e25ca8cb31dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:13:04.306541+00:00
-- url     : https://prove2.me/submissions/246e4e48-ed33-4a72-a51d-1506525f2271

import Definitions.hex_50.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_OmPMemSpan
import Definitions.hex_11.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_DecompU
import Theorems.hex_de.hex_aa.Thm_P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_h_om__f_U_8680b0f3bb2e
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_39.hex_c9.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_adj_last
import Theorems.hex_86.hex_fe.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_sum_right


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
theorem _root_.solution (f f' : Fin (r + 1) → V) (T' : F) (hF' : Formalism.MainNotions.ThinScalesBound.FrameK H f' T') :
    H.h (H.om' f f') (H.om' f f') = M.L.cj (H.Dl f f' r) * (-algebraMap F E T' * H.Dl f f' r) := by
  rw [show H.h (H.om' f f') (H.om' f f') =
      H.h (H.om' f f') (∑ b, (H.Zhat f f').adjugate b (Fin.last r) • f' b) from rfl, h_sum_right]
  rw [Finset.sum_eq_single (Fin.last r)]
  · rw [h_om'_f'U H f f' T' hF', if_pos rfl, adj_last]
  · intro b _ hb
    rw [h_om'_f'U H f f' T' hF', if_neg hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
