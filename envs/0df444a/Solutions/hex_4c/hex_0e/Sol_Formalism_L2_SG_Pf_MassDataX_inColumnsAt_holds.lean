-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.inColumnsAt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:57:19.556361+00:00
-- url     : https://prove2.me/submissions/f44993ad-def8-4586-a828-2d23bb6f31cc

import Definitions.hex_64.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_MassDataColumns
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_fd.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_WuDefiniteHolds
import Definitions.hex_a6.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinOrd
import Definitions.hex_10.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHGamUnipKu
import Definitions.hex_60.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLatOfLattice
import Definitions.hex_35.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MultiplicityGExists
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_bc.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasureIsomorphismAtInfinity
import Definitions.hex_b9.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_NilpotentMeasureRecursion
import Definitions.hex_95.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXColumns
import Theorems.hex_e2.hex_60.Thm_Formalism_L2_SG_Closed_AdBridgeGF_holds
import Theorems.hex_8d.hex_03.Thm_Formalism_L2_SG_Closed_AdBridgeIso_holds
import Theorems.hex_60.hex_95.Thm_Formalism_L2_SG_Closed_AdBridgeK_holds
import Theorems.hex_38.hex_64.Thm_Formalism_L2_SG_Closed_AutKCompact_holds
import Theorems.hex_83.hex_16.Thm_Formalism_L2_SG_Closed_ClassFin_holds
import Theorems.hex_ac.hex_18.Thm_Formalism_L2_SG_Pf_MeasInfW_hermitian_measure_recursion
import Theorems.hex_d7.hex_12.Thm_Formalism_L2_SG_Pf_MeasInfW_measure_isomorphism_at_infinity
import Theorems.hex_8f.hex_39.Thm_Formalism_L2_SG_Pf_hinf_compact
import Theorems.hex_90.hex_9d.Thm_Formalism_L2_SG_Pf_level_subgroup_compact_open
import Theorems.hex_ed.hex_ee.Thm_Formalism_L2_SG_PoincareInHH_Cut_gamUnipKu_holds
import Theorems.hex_4e.hex_99.Thm_Formalism_L2_SG_PoincareInHH_Cut_latOfLattice_holds
import Theorems.hex_13.hex_76.Thm_Formalism_L2_SG_PoincareInHH_Cut_neatKu_of_gamUnipKu
import Theorems.hex_d6.hex_be.Thm_P2M_massDataColumns_of__cbff14890d89


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX
open Formalism.L2.SG.TypedSets
namespace Formalism.L2.SG.Pf.MassDataX
theorem _root_.solution :
    ∀ {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I)
      (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf) (u u' : D.what₂.Word)
      (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E) (L : LocIn (TypX X)) (A : AnIn),
      InColumnsAt X hb hK FdN FdN' u u' X0 L A :=
  massDataColumns_of' Formalism.L2.SG.Closed.AdBridgeIso_holds Formalism.L2.SG.Closed.AdBridgeGF_holds
    Formalism.L2.SG.Closed.AdBridgeK_holds
    (fun X u hK => Formalism.L2.SG.PoincareInHH.Cut.neatKu_of_gamUnipKu X u hK
      (Formalism.L2.SG.PoincareInHH.Cut.latOfLattice_holds X u) (Formalism.L2.SG.PoincareInHH.Cut.gamUnipKu_holds X u hK))
    (fun X u hK => Formalism.L2.SG.Closed.ClassFin_holds X u hK)
    (fun I hb => ⟨Formalism.L2.SG.Pf.Meas.eFin I hb, fun _ => rfl⟩)
    (fun X => Formalism.L2.SG.Pf.level_subgroup_compact_open X)
    Formalism.L2.SG.Closed.AutKCompact_holds
    Formalism.L2.SG.Pf.MeasInfW.measure_isomorphism_at_infinity Formalism.L2.SG.Pf.MeasInfW.hermitian_measure_recursion
    (fun X u => Formalism.L2.SG.Pf.hinf_compact X u)
end Formalism.L2.SG.Pf.MassDataX
