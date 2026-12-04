-- Prove2me | solution 1 for GlobalTheory.GxConj.Gv_lo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:04:53.268911+00:00
-- url     : https://prove2.me/submissions/b8743d8e-88be-4afb-9a7d-5cb726666298

import Mathlib
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_b6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GxDoubleCoset
import Theorems.hex_0d.hex_49.Thm_GlobalTheory_GxConj_Dl_lo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ComplexConjugate ENNReal
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
noncomputable section
open GlobalTheory GlobalTheory.GxConj
variable {r n : ℕ}
namespace GlobalTheory.GxConj
theorem _root_.solution (T T' : ℝ) (Z P Q : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (hP : LoUni P) (hQ : LoUni Q) :
    Formalism.L2.SG.RealObj.Gv T T' (P * Z * Qᵀ) = Formalism.L2.SG.RealObj.Gv T T' Z := by
  unfold Formalism.L2.SG.RealObj.Gv
  rw [Dl_lo Z P Q hP hQ, Dl_lo Z P Q hP hQ]
end GlobalTheory.GxConj
