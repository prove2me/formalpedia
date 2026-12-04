-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Cnt.DualityBasisChange.h_sum_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:05:52.384148+00:00
-- url     : https://prove2.me/submissions/9d7495d0-b661-44b6-aeb8-94e8fd912761

import Mathlib
import Definitions.hex_db.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DensEqZeroOfNotMem
import Definitions.hex_ea.hex_1b.Def_Lemmata_GeneralBFactThirdAltForm_Imports
import Definitions.hex_36.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NotIntDensOfSteps
import Theorems.hex_fa.hex_d8.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_h_sum_left
import Theorems.hex_7a.hex_2e.Thm_Formalism_L2_SG_CntLocal_h_sum_left
import Theorems.hex_8e.hex_b4.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_h_sum_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.DualityBasisChange
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : Loc.HermSp M V)
namespace Formalism.L2.SG.Pf.Cnt.DualityBasisChange
theorem _root_.solution {ι : Type} (s : Finset ι) (x : ι → V) (y : V) :
    H.h y (∑ i ∈ s, x i) = ∑ i ∈ s, H.h y (x i) := by
  rw [H.h_herm (∑ i ∈ s, x i) y, h_sum_left, map_sum]
  exact Finset.sum_congr rfl fun i _ => (H.h_herm (x i) y).symm
end Formalism.L2.SG.Pf.Cnt.DualityBasisChange
