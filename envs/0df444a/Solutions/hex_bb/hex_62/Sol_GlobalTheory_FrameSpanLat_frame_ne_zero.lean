-- Prove2me | solution 1 for GlobalTheory.FrameSpanLat.frame_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:16:29.785636+00:00
-- url     : https://prove2.me/submissions/7eefb39c-57f9-42b6-b937-17f747de7e6d

import Mathlib
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_db.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrbitLatticesInfFrameSpanEq
import Theorems.hex_31.hex_b5.Thm_GlobalTheory_FrameSpanLat_h_zero_left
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
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameSpanLat
variable {D : D7}
namespace GlobalTheory.FrameSpanLat
theorem _root_.solution {Z : LocDat D} {p : PlF D} (Fr : LocNG.FrameD (locH Z p) D.R.rS) (hT : Fr.T ≠ 0)
    (a : Fin (D.R.rS + 1)) : Fr.f a ≠ 0 := by
  intro h0
  induction a using Fin.lastCases with
  | last =>
    have h1 := Fr.h_zz
    rw [h0, h_zero_left] at h1
    have h2 : algebraMap (D.s.atP p).Fp (D.s.atP p).Ep Fr.T = 0 := neg_eq_zero.mp h1.symm
    exact hT ((map_eq_zero_iff _ (RingHom.injective _)).mp h2)
  | cast i =>
    have h1 := Fr.h_es i i
    rw [h0, h_zero_left, if_pos rfl] at h1
    exact zero_ne_one h1
end GlobalTheory.FrameSpanLat
