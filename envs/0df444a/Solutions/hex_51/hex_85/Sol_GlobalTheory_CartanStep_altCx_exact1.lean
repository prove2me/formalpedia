-- Prove2me | solution 1 for GlobalTheory.CartanStep.altCx_exact1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:25:56.075545+00:00
-- url     : https://prove2.me/submissions/8d2a4330-9574-451f-9457-c93f822b8e3c

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_64.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCofaceComplexOfFunctorDZeroOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.CartanStep
variable {T : Type 1} [Category.{0} T]
namespace GlobalTheory.CartanStep
theorem _root_.solution (X : CosimplicialObject T) (F : T ⥤ AddCommGrpCat.{1}) (h : (altCx X F).ExactAt 1)
    (w : F.obj (X.obj (SimplexCategory.mk 1))) (hw : (altCx X F).d 1 2 w = 0) :
    ∃ v : F.obj (X.obj (SimplexCategory.mk 0)), (altCx X F).d 0 1 v = w := by
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp), ShortComplex.ab_exact_iff] at h
  exact h w hw
end GlobalTheory.CartanStep
