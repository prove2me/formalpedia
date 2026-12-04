-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.hs_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:31:48.341906+00:00
-- url     : https://prove2.me/submissions/381a190c-9d18-4411-8cff-a02c5be8bd17

import Mathlib
import Definitions.hex_5b.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_TermTieOf
import Definitions.hex_52.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NeatTies
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Theorems.hex_00.hex_9b.Thm_Formalism_L2_SG_Pf_FinXP_X_le_spanE_XLam
import Theorems.hex_b3.hex_9a.Thm_Formalism_L2_SG_Pf_FinXP_Xsp_frame
import Theorems.hex_15.hex_6f.Thm_Formalism_L2_SG_Pf_XLam_mapL
import Theorems.hex_05.hex_5f.Thm_Formalism_L2_SG_Pf_spanE_gmap
import Theorems.hex_22.hex_83.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_spanE_gmap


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
  Formalism.L2.SG.Full
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution (s : TT Y u u') : Xsp s.frame ≤ spanE (VS D) (XLam s.lam s.frame) := by
  have hrow : IsRowLat D (X.Fu u') s.lam' := (Y.rowsOK u').1 _ s.mem'
  have h0 := X_le_spanE_XLam (X.Fu u') s.lam' hrow
  have e1 : XLam s.lam s.frame = Formalism.HermitianLatticesTheory.gmap s.lin (XLam s.lam' (lf D (X.Fu u'))) := by
    have := XLam_mapL s.lin (lin_isom s) s.lam' (lf D (X.Fu u'))
    rw [lin_lam, ← frame_eq] at this
    exact this
  rw [e1, spanE_gmap, Xsp_frame]
  exact Submodule.map_mono h0
end Formalism.L2.SG.Pf.FinXP
