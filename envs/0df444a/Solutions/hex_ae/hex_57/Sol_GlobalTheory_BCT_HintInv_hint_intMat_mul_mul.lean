-- Prove2me | solution 1 for GlobalTheory.BCT.HintInv.hint_intMat_mul_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:22:56.868289+00:00
-- url     : https://prove2.me/submissions/8d2e7851-7eef-4b75-900f-6f2d69eaae48

import Definitions.hex_83.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DgMatOne
import Definitions.hex_92.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedIntegralMatricesTwoSidedMu
import Theorems.hex_95.hex_b7.Thm_GlobalTheory_BCT_HintInv_hint_comp_equiv
import Theorems.hex_07.hex_1c.Thm_GlobalTheory_BCT_HintInv_map_intMat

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
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.HintInv
theorem solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (w : Pl E)
    (u : Multiplicative (Matrix (Fin a) (Fin b) (w.adicCompletion E)) → ℂ) (A : GLw a w) (B : GLw b w),
    A ∈ GlobalTheory.LFun.KGL w a → B ∈ GlobalTheory.LFun.KGL w b →
    hint (intMat a b w) (fun X => u (Multiplicative.ofAdd (A.val * Multiplicative.toAdd X * B.val))) =
      hint (intMat a b w) u := by
  intro E _ _ _ a b w u A B hA hB
  exact hint_comp_equiv (intMat a b w) (lrEquiv A B).toMultiplicative (map_intMat a b w A B hA hB) u
