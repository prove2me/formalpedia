-- Prove2me | solution 2 for GlobalTheory.UnfoldSum.typeFrame_bas_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:31:05.792599+00:00
-- url     : https://prove2.me/submissions/84ace075-21cc-4f5d-885a-8b2c6e62597f

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_e5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralPeriodicCompactSupportEqFiniteSumStatement
import Definitions.hex_e8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralEqFiniteSumOverNumberField
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_UnfoldSum_wt_ne_zero
import Theorems.hex_7e.hex_3f.Thm_GlobalTheory_UnfoldSum_typeFrame_bas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.UnfoldSum
variable {k : Type} [Field k]
variable {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] {m m' : ℕ}
namespace GlobalTheory.UnfoldSum
theorem _root_.solution (ϖ : kˣ) :
    ((typeFrame ϖ (Equiv.refl (V ⊕ Fin m))).bas⁻¹).val = diagonal fun r => (wt ϖ r)⁻¹ := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [typeFrame_bas, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext r
  exact mul_inv_cancel₀ (wt_ne_zero ϖ r)
end GlobalTheory.UnfoldSum
