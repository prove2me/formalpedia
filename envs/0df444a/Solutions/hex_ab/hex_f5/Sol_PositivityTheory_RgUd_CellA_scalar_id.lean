-- Prove2me | solution 1 for PositivityTheory.RgUd.CellA.scalar_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:40:55.964978+00:00
-- url     : https://prove2.me/submissions/8989f6ec-e378-44e7-aad5-5b9707c12cd2

import Mathlib
import Definitions.hex_56.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_JTranslate
import Definitions.hex_27.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_Imports
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_BlockIndexOfWeylShuffle
import Definitions.hex_28.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_Bridge
import Definitions.hex_1f.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellBlockShapes_OpenJ
import Definitions.hex_2a.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellBlockShapes_ValuationOneApplyLe
import Definitions.hex_6e.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_MemUnipUTwo
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_2e.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_ValuationLeOneOfNabsLt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.Rodier GlobalTheory.SplitWeil GroundTheory.Automorphic.Whittaker
open GroundTheory.Automorphic.GLnLocal ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.CellA
theorem _root_.solution (t : ℝ) (ht : 0 < t) (i m r : ℕ) :
    (t ^ i) ^ (m * r) * (t ^ i) ^ (-((m * r : ℕ) : ℝ) / 2) = Real.sqrt t ^ (i * m * r) := by
  have hti : 0 < t ^ i := pow_pos ht i
  rw [← Real.rpow_natCast (t ^ i) (m * r), ← Real.rpow_add hti, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)), ← Real.rpow_mul ht.le, ← Real.rpow_natCast t i,
    ← Real.rpow_mul ht.le]
  congr 1
  push_cast
  ring
end PositivityTheory.RgUd.CellA
