-- Prove2me | solution 1 for GlobalTheory.T.twistedConstantTermSplitPlace_regular
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:25:46.121587+00:00
-- url     : https://prove2.me/submissions/a679a498-cbfc-49cf-835d-7d710619eb1b

import Mathlib
import Definitions.hex_9c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConstantTermSplitPlaceRegular
import Definitions.hex_83.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DgMatOne
import Definitions.hex_a5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConstantTermSplitPlaceRegularStatement
import Theorems.hex_af.hex_f4.Thm_GlobalTheory_BCT_CtReg_ctMu_regAt2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.CtLevel
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b n : ℕ) (h : a + b = n) (w : Pl E)
    (μ : (w.adicCompletion E)ˣ →* ℂˣ) (f : UL n w → ℂ), IsSplitAt w →
    (∀ y, f y ≠ 0 → y.1.val.charpoly.Separable) → RegAt2 a b w (ctMu h w μ f) := by
  first | exact @GlobalTheory.BCT.CtReg.ctMu_regAt2 | exact GlobalTheory.BCT.CtReg.ctMu_regAt2 | (intros; apply GlobalTheory.BCT.CtReg.ctMu_regAt2 <;> assumption)
