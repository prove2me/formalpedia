-- Prove2me | solution 1 for GlobalTheory.IwConst.Adapted.hs_neg_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:50:48.412866+00:00
-- url     : https://prove2.me/submissions/1d268aaf-777a-4bd6-9f0c-aaa63e2e42e1

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_cc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceCmbMulCmbStar
import Theorems.hex_ec.hex_9d.Thm_GlobalTheory_IwConst_nrm_conjTranspose
import Theorems.hex_e4.hex_02.Thm_GlobalTheory_IwConst_nrm_neg
import Theorems.hex_af.hex_01.Thm_GlobalTheory_IwConst_nrm_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
open GlobalTheory GlobalTheory.IwConst GlobalTheory.IwConst.Adapted
variable {n a b c e : ℕ}
namespace GlobalTheory.IwConst.Adapted
theorem _root_.solution (X : Matrix (Fin n) (Fin n) ℂ) : Formalism.REAL.hs (-Xᴴ) = Formalism.REAL.hs X := by
  rw [← nrm_sq, ← nrm_sq, nrm_neg, nrm_conjTranspose]
end GlobalTheory.IwConst.Adapted
