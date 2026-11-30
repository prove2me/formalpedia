-- Prove2me | solution 1 for GlobalTheory.SepReal.UnitaryMatrixFamily.rep_inner_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:58:52.368786+00:00
-- url     : https://prove2.me/submissions/b09b601c-90f9-4342-9800-c518b6cfacb2

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientProjection
import Theorems.hex_8f.hex_8f.Thm_GlobalTheory_SepReal_UnitaryMatrixFamily_rep_inner
import Theorems.hex_6b.hex_b3.Thm_GlobalTheory_SepReal_UnitaryMatrixFamily_rep_inv_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
noncomputable section
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.UnitaryMatrixFamily
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.SepReal.UnitaryMatrixFamily
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (a : UJ ε) (x y : H) :
    ⟪σ (umat a) x, y⟫_ℂ = ⟪x, σ (umat a⁻¹) y⟫_ℂ := by
  conv_lhs => rw [← rep_inv_apply hσ a y]
  exact rep_inner hσ a x _
end GlobalTheory.SepReal.UnitaryMatrixFamily
