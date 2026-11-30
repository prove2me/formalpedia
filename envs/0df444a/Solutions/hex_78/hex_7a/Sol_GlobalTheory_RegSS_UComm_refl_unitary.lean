-- Prove2me | solution 1 for GlobalTheory.RegSS.UComm.refl_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:16:11.550328+00:00
-- url     : https://prove2.me/submissions/2b01ad91-9961-4b42-be2e-1386b4a10d21

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupCommutantScalars
import Theorems.hex_f1.hex_4b.Thm_GlobalTheory_RegSS_UComm_sigma_hform
import Theorems.hex_97.hex_85.Thm_GlobalTheory_RegSS_UComm_cT_proj_mul
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_RegSS_UComm_refl_mul_self
import Theorems.hex_d0.hex_4f.Thm_GlobalTheory_RegSS_cT_add
import Theorems.hex_4f.hex_1c.Thm_GlobalTheory_RegSS_cT_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.UComm
variable {A : Type} [Field A] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.RegSS.UComm
theorem _root_.solution (σ : A →+* A) (hσ : ∀ x, σ (σ x) = x) {J : Matrix n n A} (hH : IsHerm σ J)
    (v : n → A) (hv : hform σ J v v ≠ 0) :
    cT σ (refl σ J v) * J * refl σ J v = J := by
  have hq : σ (hform σ J v v) = hform σ J v v := sigma_hform σ hσ hH v v
  have hc : σ (-(2 / hform σ J v v)) = -(2 / hform σ J v v) := by
    rw [map_neg, map_div₀, hq, map_ofNat]
  have h1 : cT σ (refl σ J v) * J = J * refl σ J v := by
    rw [refl, cT_add, cT_smul, Formalism.UG.cT_one, hc, add_mul, Matrix.one_mul, Matrix.smul_mul,
      cT_proj_mul σ hσ hH, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  rw [h1, Matrix.mul_assoc, refl_mul_self σ J v hv, Matrix.mul_one]
end GlobalTheory.RegSS.UComm
