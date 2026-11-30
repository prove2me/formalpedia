-- Prove2me | solution 1 for GlobalTheory.LatFacts.det_act_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:23:09.926769+00:00
-- url     : https://prove2.me/submissions/56f8d77e-5fa8-4ddc-8f51-159edc9fa820

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Theorems.hex_fa.hex_f1.Thm_GlobalTheory_LatFacts_det_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase Module
noncomputable section
open GlobalTheory GlobalTheory.LatFacts
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
namespace GlobalTheory.LatFacts
theorem _root_.solution (g : MatInf E j) :
    LinearMap.det (act E j fun w => (Matrix.of (g w))⁻¹) = (detNorm E j g)⁻¹ := by
  rw [det_act, detNorm, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv, inv_pow]
end GlobalTheory.LatFacts
