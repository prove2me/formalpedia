-- Prove2me | solution 1 for GlobalTheory.IotaLocA.ngx_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:19:50.873811+00:00
-- url     : https://prove2.me/submissions/e3468139-7cb8-43a1-8487-04d427f0fd0b

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_9d.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfQ
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_0f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerPreimageEqOfLocalInnerLatticeEq
import Definitions.hex_70.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalInnerLatticeEqOfInnerPreimageEq
import Definitions.hex_44.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ApproxGen
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_00.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IoEqOfGraph
import Theorems.hex_8c.hex_2f.Thm_GlobalTheory_IotaLocA_smul_gS_mem
import Theorems.hex_9f.hex_2a.Thm_GlobalTheory_IotaLocA_isLattice_NgX
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_2f.hex_fb.Thm_GlobalTheory_Unfold_LsubG_mem_of_local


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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
open GlobalTheory GlobalTheory.IotaLocA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)
namespace GlobalTheory.IotaLocA
theorem _root_.solution (g : Loc.SplitG (Zd.M p).L) (hs : (Zd.M p).split = some g) {T T' : D.host.E}
    (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T') {Λ₁ : LV D} (h₁ : Submodule.IsLattice D.host.E Λ₁)
    {x x' w w' : Vp D p} {l l' : (VS D).V} (hw : w ∈ lattice₂ D Zd.M p Λ₁) (hw' : w' ∈ lattice₂ D Zd.M p Λ₁)
    (e : baseChange₂ D p l - x = (D.s.atP p).ιE ((gS D : ℕ) : D.host.E) • w)
    (e' : baseChange₂ D p l' - x' = (D.s.atP p).ιE ((gS D : ℕ) : D.host.E) • w')
    (ho : ∀ q : PlF D, q ≠ p → baseChange₂ D q l ∈ lattice₂ D Zd.M q (NgX Λ₁ (gS D) F F'))
    (ho' : ∀ q : PlF D, q ≠ p → baseChange₂ D q l' ∈ lattice₂ D Zd.M q (NgX Λ₁ (gS D) F F'))
    (hd : x - x' ∈ lattice₂ D Zd.M p (NgX Λ₁ (gS D) F F')) : l - l' ∈ NgX Λ₁ (gS D) F F' := by
  have hp : baseChange₂ D p (l - l') ∈ lattice₂ D Zd.M p (NgX Λ₁ (gS D) F F') := by
    have e3 : baseChange₂ D p (l - l') = (x - x') + (baseChange₂ D p l - x) - (baseChange₂ D p l' - x') := by rw [map_sub]; abel
    have k1 := smul_gS_mem Zd p F F' hw
    have k2 := smul_gS_mem Zd p F F' hw'
    rw [← e] at k1
    rw [← e'] at k2
    rw [e3]
    exact sub_mem (add_mem hd k1) k2
  refine GlobalTheory.Unfold.LsubG.mem_of_local Zd _ (isLattice_NgX h₁ F F') _ fun q => ?_
  by_cases hq : q = p
  · rw [hq]; exact hp
  · rw [map_sub]; exact sub_mem (ho q hq) (ho' q hq)
end GlobalTheory.IotaLocA
