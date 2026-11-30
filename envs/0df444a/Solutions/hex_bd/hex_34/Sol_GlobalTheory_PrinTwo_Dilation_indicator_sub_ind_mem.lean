-- Prove2me | solution 1 for GlobalTheory.PrinTwo.Dilation.indicator_sub_ind_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:02:31.294913+00:00
-- url     : https://prove2.me/submissions/85df2218-a251-4024-ab1a-63313fa20cf7

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo.Dilation
theorem _root_.solution (c : k) (s : kˣ) : (ball c s).indicator (1 : k → ℂ) - ind s ∈ elemSpan k :=
  Submodule.subset_span ⟨(c, 0, s), rfl⟩
end GlobalTheory.PrinTwo.Dilation
