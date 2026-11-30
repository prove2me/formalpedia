-- Prove2me | solution 1 for GlobalTheory.Published.glHoweDuality_of_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:45:51.922326+00:00
-- url     : https://prove2.me/submissions/4ef20532-ce19-4ff4-9874-7c511009e735

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroMapEqZeroOfWeightNe
import Definitions.hex_5f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwiningGlOfUnitary
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleDistinctUnitary
import Theorems.hex_cb.hex_6c.Thm_GlobalTheory_GLDuality_irreducibleDistinct_unitary
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_GLDuality_irreducibleDistinct_gl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open scoped DirectSum TensorProduct Kronecker Matrix
noncomputable section
open GlobalTheory GlobalTheory.Published
open GlobalTheory.GLDuality
namespace GlobalTheory.Published
theorem _root_.solution
    (h : ∀ n n' : ℕ, 1 ≤ n → 1 ≤ n' → Nonempty ((Representation.directSum fun a : Part (min n n') =>
      pieceRep (MonoidHom.id (GL (Fin n) ℂ)) (MonoidHom.id (GL (Fin n') ℂ)) a).Equiv
        (polyRep (MonoidHom.id (GL (Fin n) ℂ)) (MonoidHom.id (GL (Fin n') ℂ))))) : GLHoweDuality := by
  intro n n' hn hn'
  obtain ⟨e⟩ := h n n' hn hn'
  refine ⟨⟨⟨e⟩, irreducibleDistinct_gl (min_le_left _ _), irreducibleDistinct_gl (min_le_right _ _)⟩,
    ⟨⟨Representation.Equiv.mk e.toLinearEquiv fun u => e.isIntertwining' (unitaryIncl n u.1, unitaryIncl n' u.2)⟩,
      irreducibleDistinct_unitary (min_le_left _ _), irreducibleDistinct_unitary (min_le_right _ _)⟩⟩
end GlobalTheory.Published
