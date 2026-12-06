-- Prove2me | solution 1 for GlobalTheory.ThK.DetProdSatake.exists_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:38:40.5366+00:00
-- url     : https://prove2.me/submissions/9098da84-fc21-4238-829f-e2905690997b

import Mathlib
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_e5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesIrreducibleStatement
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Definitions.hex_d2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetShalikaExcludesRatioGap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_f7.hex_58.Thm_GlobalTheory_SmGL_absPow_add
import Theorems.hex_4d.hex_4f.Thm_GlobalTheory_SmGL_absPow_neg
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
import Theorems.hex_a2.hex_37.Thm_GlobalTheory_SmGL_val_absPow_ofReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DetProdSatake
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.DetProd ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.ThK.DetProdSatake
theorem _root_.solution {χ : kˣ →* ℂˣ} (h : IsUnram χ) {s : ℝ} (hs : ∀ u : kˣ, ‖(χ u : ℂ)‖ = nabs k u ^ s) :
    ∃ ψ : kˣ →* ℂˣ, IsUnram ψ ∧ (∀ u, ‖(ψ u : ℂ)‖ = 1) ∧ χ = ψ * absPow k (s : ℂ) := by
  refine ⟨χ * absPow k (-(s : ℂ)), fun x hx => ?_, fun u => ?_, ?_⟩
  · rw [MonoidHom.mul_apply, h x hx, isUnram_absPow k _ x hx, one_mul]
  · have hp := Real.rpow_pos_of_pos (nabs_pos' k u) s
    rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, hs, absPow_neg, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
      norm_inv, val_absPow_ofReal, Complex.norm_real, Real.norm_of_nonneg hp.le, mul_inv_cancel₀ hp.ne']
  · rw [mul_assoc, ← absPow_add, neg_add_cancel, absPow_zero, mul_one]
end GlobalTheory.ThK.DetProdSatake
