-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EulerThree.differentiableAt_cubicFactor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:34:32.724852+00:00
-- url     : https://prove2.me/submissions/94890bd0-3807-46ff-9e83-eca13bd0d322

import Mathlib
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
import Theorems.hex_f5.hex_aa.Thm_GlobalTheory_CompanionTheory_EulerThree_norm_param_mul
import Theorems.hex_b4.hex_ee.Thm_GlobalTheory_CompanionTheory_EulerThree_rpow_neg_le_half
import Theorems.hex_5e.hex_24.Thm_GlobalTheory_CompanionTheory_EulerThree_one_sub_ne_zero_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree
namespace GlobalTheory.CompanionTheory.EulerThree
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) {a b c s : ℂ} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ (fun z => cubicFactor p a b c z) s := by
  have hp0 : (p : ℂ) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (p : ℂ) ^ (-z)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl hp0)
  have key : ∀ {u : ℂ}, ‖u‖ = 1 →
      DifferentiableAt ℂ (fun z : ℂ => (1 - u * (p : ℂ) ^ (-z))⁻¹) s := fun hu => by
    refine ((differentiableAt_const _).sub ((differentiableAt_const _).mul hpow)).inv ?_
    exact one_sub_ne_zero_of_le ((norm_param_mul hp hu s).le.trans (rpow_neg_le_half hp hs))
  exact ((key ha).mul (key hb)).mul (key hc)
end GlobalTheory.CompanionTheory.EulerThree
