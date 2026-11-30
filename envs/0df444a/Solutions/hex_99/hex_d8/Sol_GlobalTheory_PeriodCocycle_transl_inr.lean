-- Prove2me | solution 1 for GlobalTheory.PeriodCocycle.transl_inr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:01:20.539717+00:00
-- url     : https://prove2.me/submissions/ba9dad15-59f0-469b-aa2e-42556ecb928b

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
theorem _root_.solution {g : ℕ} {E : Type} (τ : E → Matrix (Fin g) (Fin g) ℂ) (i : Fin g) (P : Pt E g) :
    transl τ (Pi.single (Sum.inr i) (1 : ℝ)) P = (P.1, P.2 + Pi.single i 1) := by
  classical
  refine Prod.ext rfl ?_
  funext j
  simp only [transl, per, Matrix.vecMul, dotProduct, Pi.single_apply, Pi.add_apply]
  split_ifs <;> simp_all
end GlobalTheory.PeriodCocycle
