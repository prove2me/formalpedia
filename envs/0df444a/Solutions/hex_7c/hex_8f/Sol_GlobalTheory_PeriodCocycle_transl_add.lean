-- Prove2me | solution 1 for GlobalTheory.PeriodCocycle.transl_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:22.560018+00:00
-- url     : https://prove2.me/submissions/ed9c8421-f7b2-4fcd-958e-bd2f8795eb2c

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_f1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiperiodicDifferenceSymmetricFamilyStatement
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCocycleZeroOfGeneratorsStatement
import Definitions.hex_b0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveCocycleNormalizedTrivial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.PeriodCocycle
namespace GlobalTheory.PeriodCocycle
theorem _root_.solution {g : ℕ} {E : Type} (τ : E → Matrix (Fin g) (Fin g) ℂ) (x y : Fl g) (P : Pt E g) :
    transl τ (x + y) P = transl τ x (transl τ y P) := by
  refine Prod.ext rfl ?_
  funext j
  simp only [transl, per, Pi.add_apply, Complex.ofReal_add, Matrix.vecMul, dotProduct, add_mul,
    Finset.sum_add_distrib]
  ring
end GlobalTheory.PeriodCocycle
