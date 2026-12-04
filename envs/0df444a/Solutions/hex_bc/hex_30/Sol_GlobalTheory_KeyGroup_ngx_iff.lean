-- Prove2me | solution 1 for GlobalTheory.KeyGroup.ngx_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:17:48.150188+00:00
-- url     : https://prove2.me/submissions/46e3ea9d-be55-485b-8d8f-47478c05a801

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Definitions.hex_52.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SymmMemOfMem
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_e0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSubgroupUnitriangularPairsKeepingDoubleCos
import Theorems.hex_bd.hex_39.Thm_GlobalTheory_KeyGroup_mem_iff_of_gmap
import Theorems.hex_1c.hex_cc.Thm_GlobalTheory_KeyGroup_gmap_eq_of_iff
import Theorems.hex_4a.hex_06.Thm_GlobalTheory_KeyGroup_xlam_iff
import Theorems.hex_34.hex_ba.Thm_Formalism_HermitianLattices_Ext_L3_U0_gmap_eq_of_iff
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3f.hex_f4.Thm_GlobalTheory_Unfold_Model_gmap_sup
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_16.hex_45.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gmap_sup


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KeyGroup
variable {D : D7}
namespace GlobalTheory.KeyGroup
theorem _root_.solution {T T1 : D.host.E} {F : LFlag (VS D) D.R.rS T} {F1 : LFlag (VS D) D.R.rS T1}
    {G1 : LFlag (VS D) D.R.rS T1} {β : GV D} {Λ : LV D} (g : ℕ) (hΛ : ∀ x, β x ∈ Λ ↔ x ∈ Λ)
    (hF : ∀ x, β x ∈ Xsp F ↔ x ∈ Xsp F) (hX : ∀ x, β x ∈ Xsp G1 ↔ x ∈ Xsp F1) (x : (VS D).V) :
    β x ∈ NgX Λ g F G1 ↔ x ∈ NgX Λ g F F1 := by
  apply mem_iff_of_gmap
  have hL : Formalism.HermitianLatticesTheory.gmap β Λ = Λ := gmap_eq_of_iff hΛ
  unfold NgX
  rw [GlobalTheory.Unfold.Model.gmap_sup, GlobalTheory.Unfold.Model.gmap_sup, gmap_eq_of_iff (xlam_iff hΛ hF),
    gmap_eq_of_iff (xlam_iff hΛ hX)]
  congr 2
  rw [Formalism.HermitianLatticesTheory.gmap, Submodule.map_smul'']
  congr 1
end GlobalTheory.KeyGroup
