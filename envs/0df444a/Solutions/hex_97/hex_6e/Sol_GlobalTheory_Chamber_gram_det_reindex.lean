-- Prove2me | solution 1 for GlobalTheory.Chamber.gram_det_reindex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:39:57.422217+00:00
-- url     : https://prove2.me/submissions/a02623cb-ecf3-4eb0-a856-63059316b1b1

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_b3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootDecomposeOrthogonalStatement
import Definitions.hex_29.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramDetOptionFormulaStatement
import Definitions.hex_2f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramRootDeterminantErase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory GlobalTheory.Chamber
namespace GlobalTheory.Chamber
theorem _root_.solution {k : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (f : ι → A0 k) : (Matrix.gram ℝ (f ∘ e)).det = (Matrix.gram ℝ f).det := by
  have : Matrix.gram ℝ (f ∘ e) = (Matrix.gram ℝ f).submatrix e e := by
    ext i j; simp [Matrix.gram]
  rw [this, Matrix.det_submatrix_equiv_self]
end GlobalTheory.Chamber
