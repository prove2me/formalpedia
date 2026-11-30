-- Prove2me | solution 1 for GlobalTheory.LoopC.Lifts.iXY_mem_Wb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:32:55.97614+00:00
-- url     : https://prove2.me/submissions/50c6eca0-f264-4793-b010-b0a681a846f5

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Definitions.hex_12.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LinearFormsBoundedRepresentativesStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_53.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSublatticeLiftsModuloFixingUnipotent
import Theorems.hex_a0.hex_10.Thm_GlobalTheory_LoopC_Lifts_hT_zero_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_LoopC_Lifts_orth_span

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
open scoped ENNReal Classical nonZeroDivisors
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.Lifts
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
namespace GlobalTheory.LoopC.Lifts
theorem _root_.solution (v : (D.sp.X 0).V) : D.sp.iXY 0 v ∈ Wb D := by
  refine orth_span _ ?_
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · exact hT_zero_symm _ (D.sp.hyp_orthX a v).1
  · exact hT_zero_symm _ (D.sp.hyp_orthX a v).2
end GlobalTheory.LoopC.Lifts
