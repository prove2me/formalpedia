-- Prove2me | solution 2 for GlobalTheory.LoopC.GluingNum.jz_mem_Wb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:21:58.257181+00:00
-- url     : https://prove2.me/submissions/53fd61d6-e56f-4b4a-8208-4c5a91bedaad

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_a0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardGluedMiddleLatticesEqPowPrimeSubOneStatement
import Definitions.hex_dc.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitRowLatticeMiddleIffGluedLatticeStatement
import Definitions.hex_17.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLatticeStatement
import Definitions.hex_41.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardMiddleLatticesOverGenusLattice
import Theorems.hex_e5.hex_52.Thm_GlobalTheory_LoopC_GluingNum_jz_apply
import Theorems.hex_0f.hex_33.Thm_GlobalTheory_LoopC_GluingNum_iXY_mem_Wb
import Theorems.hex_bd.hex_1b.Thm_GlobalTheory_LoopC_GluingNum_zmOf_mem_Wb
import Theorems.hex_53.hex_a0.Thm_GlobalTheory_LoopC_GlueCount_iXY_mem_Wb
import Theorems.hex_69.hex_95.Thm_GlobalTheory_LoopC_GlueCount_zmOf_mem_Wb
import Theorems.hex_c9.hex_ef.Thm_GlobalTheory_LoopC_RowGlue_iXY_mem_Wb
import Theorems.hex_41.hex_de.Thm_GlobalTheory_LoopC_RowGlue_zmOf_mem_Wb
import Theorems.hex_a6.hex_76.Thm_GlobalTheory_Mass_CyclicGenus_Cyc_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GluingNum
variable (D : D7)
namespace GlobalTheory.LoopC.GluingNum
theorem _root_.solution (u : D.what₂.Word) (p : (D.sp.X 0).V × D.host.E) : jz D (D.zmOf u) p ∈ Wb D := by
  rw [jz_apply]
  exact (Wb D).add_mem (iXY_mem_Wb D _) ((Wb D).smul_mem _ (zmOf_mem_Wb D u))
end GlobalTheory.LoopC.GluingNum
