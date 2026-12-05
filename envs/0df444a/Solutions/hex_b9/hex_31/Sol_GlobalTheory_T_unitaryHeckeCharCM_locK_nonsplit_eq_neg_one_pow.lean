-- Prove2me | solution 1 for GlobalTheory.T.unitaryHeckeCharCM_locK_nonsplit_eq_neg_one_pow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:25:48.975496+00:00
-- url     : https://prove2.me/submissions/594ea759-cd26-442f-9f88-622a28d681de

import Mathlib
import Definitions.hex_64.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharCMLocKNonsplitEqNegOnePow
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_5f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharCMLocKNonsplitEqNegOnePowStatement
import Theorems.hex_a6.hex_98.Thm_GlobalTheory_BCT_inertChar_muLocK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (μ : HChar E) (e : InfinitePlace E → ℤ), IsMu μ e → ∀ w : Pl E, ¬ IsSplitAt w → ∀ k : Eˣ, ((μ.locK w k : ℂˣ) : ℂ) = (-1) ^ ordL (algebraMap E (w.adicCompletion E) (k : E)) := by
  first | exact @GlobalTheory.BCT.inertChar_muLocK | exact GlobalTheory.BCT.inertChar_muLocK | (intros; apply GlobalTheory.BCT.inertChar_muLocK <;> assumption)
