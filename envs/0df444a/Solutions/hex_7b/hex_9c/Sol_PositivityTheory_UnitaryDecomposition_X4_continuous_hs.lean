-- Prove2me | solution 1 for PositivityTheory.UnitaryDecomposition.X4.continuous_hs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:47:53.509541+00:00
-- url     : https://prove2.me/submissions/4ca09d64-eb3f-40ec-b4cc-7ab2d010f874

import Definitions.hex_64.hex_14.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_Unfold
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_79.hex_e2.Def_Development_WeilBound_CoreStatements_BranchingTraces_HilbertSchmidtTraces_IsFdAbs
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta GlobalTheory.SmVec GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.X4
namespace PositivityTheory.UnitaryDecomposition.X4
theorem _root_.solution {X : Type} [TopologicalSpace X] {m : ℕ} {f : X → Matrix (Fin m) (Fin m) ℂ} (hf : Continuous f) :
    Continuous fun x => hs (f x) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hf.matrix_elem i j).norm.pow 2
end PositivityTheory.UnitaryDecomposition.X4
