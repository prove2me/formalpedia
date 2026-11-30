-- Prove2me | solution 1 for GlobalTheory.LoopC.RowSplit.StarStable.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:48:24.627118+00:00
-- url     : https://prove2.me/submissions/3d921ec8-3f1e-4121-bfbc-3423b19fa074

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_e8.hex_1f.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusBasic
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLattice
import Theorems.hex_d9.hex_d3.Thm_GlobalTheory_LoopC_RowSplit_starStable_one
import Theorems.hex_c9.hex_3a.Thm_GlobalTheory_LoopC_RowSplit_StarStable_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.RowSplit
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
namespace GlobalTheory.LoopC.RowSplit
namespace StarStable
theorem _root_.solution {I : FI E} (hI : StarStable I) (n : ℕ) : StarStable (I ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact starStable_one
  | succ n ih => rw [pow_succ]; exact ih.mul hI
end StarStable
end GlobalTheory.LoopC.RowSplit
