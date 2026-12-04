-- Prove2me | solution 1 for GlobalTheory.LoopC.FrEx.hT_swap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:16:03.010005+00:00
-- url     : https://prove2.me/submissions/134768bc-ca82-4e05-acf2-80d6a03f2752

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardIntegralFramesFixedLiftLeStatement
import Definitions.hex_2e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSublatticeLiftsModuloFixingUnipotentStatement
import Definitions.hex_72.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardExactGramIntegralFrameClassesLe
import Theorems.hex_1a.hex_49.Thm_GlobalTheory_LoopC_FixedLift_hT_symm0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC GlobalTheory.LoopC.FrEqv
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrEx
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
theorem _root_.solution {x y : S.V} (h : S.hT x y = 0) : S.hT y x = 0 := by
  first
  | exact (GlobalTheory.LoopC.FixedLift.hT_symm0 h)
  | (intros; exact (GlobalTheory.LoopC.FixedLift.hT_symm0 h))
  | (apply GlobalTheory.LoopC.FixedLift.hT_symm0 <;> first | assumption | infer_instance)
