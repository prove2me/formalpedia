-- Prove2me | solution 1 for GlobalTheory.UnfoldSum.coords_apply
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:21:19.116242+00:00
-- url     : https://prove2.me/submissions/1a6045f1-3b6f-4cfb-acab-d57223811c6b

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_91.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizerStatement
import Definitions.hex_e5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralPeriodicCompactSupportEqFiniteSumStatement
import Definitions.hex_e8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingIntegralEqFiniteSumOverNumberField
import Theorems.hex_7e.hex_3f.Thm_GlobalTheory_UnfoldSum_typeFrame_bas
import Theorems.hex_54.hex_f0.Thm_GlobalTheory_UnfoldSum_typeFrame_bas_inv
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
theorem solution (ϖ : kˣ) (x : Matrix (V ⊕ Fin m) (V' ⊕ Fin m') k) (r : V ⊕ Fin m) (s : V' ⊕ Fin m') :
    (typeFrame ϖ (Equiv.refl (V ⊕ Fin m))).coords (typeFrame ϖ (Equiv.refl (V' ⊕ Fin m'))) x r s =
      (wt ϖ r)⁻¹ * x r s * wt ϖ s := by
  simp only [LatFrame.coords, typeFrame_bas, typeFrame_bas_inv, submatrix_apply, Equiv.refl_apply]
  rw [mul_diagonal, diagonal_mul]
  rfl
