-- Prove2me | solution 1 for GlobalTheory.UnipRead.col
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:53:44.407373+00:00
-- url     : https://prove2.me/submissions/061b716b-fe3a-4398-806d-de0ea880b0d4

import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_10.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemN1IffLocalHom
import Theorems.hex_c9.hex_c0.Thm_GlobalTheory_UnipRead_eN_out
import Theorems.hex_6b.hex_57.Thm_GlobalTheory_UnipRead_eN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
noncomputable section
open GlobalTheory GlobalTheory.UnipRead
variable {E : Type} [Field E] {M c : ℕ}
theorem solution {x : (Fin (M + c) → E) ≃ₗ[E] (Fin (M + c) → E)} (hU : Unip x) (j : ℕ) (l : Fin (M + c))
    (hle : lv M j ≤ lv M l.1) : x (Loc.eN E (M + c) j) l = Loc.eN E (M + c) j l := by
  by_cases h : j < M + c
  · have := eN_val (E := E) (⟨j, h⟩ : Fin (M + c))
    simp only at this
    rw [this, hU l ⟨j, h⟩ hle]
    simp [Pi.single_apply]
  · rw [eN_out h, map_zero]
