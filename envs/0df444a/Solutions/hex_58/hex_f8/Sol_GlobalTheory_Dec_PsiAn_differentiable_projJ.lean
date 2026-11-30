-- Prove2me | solution 1 for GlobalTheory.Dec.PsiAn.differentiable_projJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:27:16.902711+00:00
-- url     : https://prove2.me/submissions/f40b898c-e237-4f10-af70-4a8663212dc9

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_eb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOneStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_64.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Formalism.MainNotions.S Formalism.REAL
open scoped InnerProductSpace ComplexOrder ContDiff Topology Matrix.Norms.L2Operator MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PsiAn
variable {n : ℕ}
namespace GlobalTheory.Dec.PsiAn
theorem _root_.solution (ε : Fin n → Bool) : Differentiable ℂ (projJ ε) := by
  show Differentiable ℂ (fun y : Matrix (Fin n) (Fin n) ℂ => (1 / 2 : ℂ) • (y + Jm ε * y * Jm ε))
  fun_prop
end GlobalTheory.Dec.PsiAn
