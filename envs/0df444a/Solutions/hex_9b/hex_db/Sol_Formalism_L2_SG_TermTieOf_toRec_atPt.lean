-- Prove2me | solution 1 for Formalism.L2.SG.TermTieOf.toRec_atPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:25:18.716348+00:00
-- url     : https://prove2.me/submissions/5715c343-6d2f-4e63-8b97-f737a9599b90

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Theorems.hex_5a.hex_d2.Thm_Formalism_L2_SG_TermTieOf_toRec_mk
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_15.hex_4b.Thm_Formalism_L2_SG_Saturated_gval_mapL
import Theorems.hex_04.hex_aa.Thm_Formalism_L2_SG_Saturated_zhat_mapL
import Theorems.hex_f0.hex_43.Thm_Formalism_L2_SG_TermDef_atPt_mk
import Theorems.hex_f3.hex_ed.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_cellFun_all
import Theorems.hex_47.hex_29.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gFun_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Saturated
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (W : WittDat X) (Y : Formalism.L2.SG.Full.Full X)
variable {W Y}
variable (W Y)
variable {W Y}
namespace Formalism.L2.SG.TermTieOf
theorem _root_.solution (hL : LatIso D) {u u' : D.what₂.Word} (t : RT Y u u') (w : Formalism.MainNotions.S.Point D.host.E (D.R.rS + 1)) :
    (toRec W Y t).atPt w ↔ t.atPt w := by
  show TermDef.AtPt (Formalism.HermitianLatticesTheory.gmap (W.δ u) t.lam) (lf D (FlagOfWord W u))
      (TermDef.PD D (Formalism.HermitianLatticesTheory.gmap (W.δ u) t.lam) (lf D (FlagOfWord W u)) u') (toRec W Y t).cls w ↔
    TermDef.AtPt t.lam (lf D (X.Fu u)) (TermDef.PD D t.lam (lf D (X.Fu u)) u') t.cls w
  have hx : t.cls = TermDef.mk _ _ _ (Quot.out t.cls) := (Quot.out_eq t.cls).symm
  rw [← toRec_mk W Y t]
  conv_rhs => rw [hx]
  refine (TermDef.atPt_mk (PI.TermAttrConst.UnitaryGroupMassFormula.gFun_all _ _ _) (PI.TermAttrConst.UnitaryGroupMassFormula.cellFun_all _ _ _) _ _).trans
    (Iff.trans ?_ (TermDef.atPt_mk (PI.TermAttrConst.UnitaryGroupMassFormula.gFun_all _ _ _)
      (PI.TermAttrConst.UnitaryGroupMassFormula.cellFun_all _ _ _) _ _).symm)
  show Gval (mapL (W.δ u) (W.isom u) (lf D (X.Fu u))) (mapL (W.δ u) (W.isom u) (Quot.out t.cls).1) ≠ 0 ∧
      IsInCell (ZhatOM (ZhatL (mapL (W.δ u) (W.isom u) (lf D (X.Fu u)))
        (mapL (W.δ u) (W.isom u) (Quot.out t.cls).1))) w ↔ _
  rw [Formalism.L2.SG.Saturated.gval_mapL, Formalism.L2.SG.Saturated.zhat_mapL]
end Formalism.L2.SG.TermTieOf
