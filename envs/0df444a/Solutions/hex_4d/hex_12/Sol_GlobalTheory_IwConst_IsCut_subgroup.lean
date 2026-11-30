-- Prove2me | solution 1 for GlobalTheory.IwConst.IsCut.subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:49:12.332223+00:00
-- url     : https://prove2.me/submissions/07f48757-216e-47a7-a181-b8430deb7c22

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRiemannianHaarOnSubgroupMapMulRightUnitary
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Theorems.hex_69.hex_d9.Thm_GlobalTheory_GaugeSubLoc_isClosed_algSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.IwConst
variable {n d : ℕ}
namespace GlobalTheory.IwConst
namespace IsCut
theorem _root_.solution {ε : Fin n → Bool} {S : Set (Formalism.REAL.UJ ε)} {E : Fin d → Matrix (Fin n) (Fin n) ℂ}
    (h : IsCut ε S E) : ∃ H : Subgroup (Formalism.REAL.UJ ε), (H : Set (Formalism.REAL.UJ ε)) = S ∧ IsClosed S := by
  obtain ⟨A, hA, -, -, rfl⟩ := h
  exact ⟨GlobalTheory.GaugeSubLoc.algSub ε A hA, rfl, GlobalTheory.GaugeSubLoc.isClosed_algSub A hA⟩
end IsCut
end GlobalTheory.IwConst
