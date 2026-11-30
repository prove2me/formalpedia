-- Prove2me | solution 1 for GlobalTheory.LatDom.detNorm_scl_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:11:58.790157+00:00
-- url     : https://prove2.me/submissions/a9610ec6-2463-46ac-bd44-46df93a72da3

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
import Theorems.hex_b3.hex_7c.Thm_GlobalTheory_LatDom_detNorm_pos_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.LatDom
theorem _root_.solution {t : ℝ} (ht : 0 < t) {x : MatInf E j} (hx : 0 < detNorm E j x) :
    0 < detNorm E j (scl t x) := by
  rw [detNorm_pos_iff] at hx ⊢
  intro w
  have : Matrix.of (scl t x w) = (t : ℂ) • Matrix.of (x w) := rfl
  rw [this, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 ht.ne')) (hx w)
end GlobalTheory.LatDom
