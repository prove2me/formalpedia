-- Prove2me | solution 1 for GlobalTheory.ResSel.AltSpan.coboundary_of_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:50:01.342382+00:00
-- url     : https://prove2.me/submissions/8de3cbf1-b306-43ee-b6d9-367cdc6a4a54

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanTwoOfGaloisHypothesis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.AltSpan
variable {G K : Type} [Group G] [Field K] {r : ℕ} (T : G →* Matrix (Fin r) (Fin r) K)
namespace GlobalTheory.ResSel.AltSpan
theorem _root_.solution (L : Subgroup G) (hL : ∀ h ∈ L, T h = 1) (z : G) (d : K) (hd : d ≠ 1)
    (hz : T z = d • (1 : Matrix (Fin r) (Fin r) K)) (hc : ∀ g, g * z * g⁻¹ * z⁻¹ ∈ L) (f : G → Fin r → K)
    (hf : ∀ g h, f (g * h) = f g + T g *ᵥ f h) (h0 : ∀ h ∈ L, f h = 0) : ∃ m, ∀ g, f g = T g *ᵥ m - m := by
  have hd' : d - 1 ≠ 0 := sub_ne_zero.mpr hd
  refine ⟨(d - 1)⁻¹ • f z, fun g => ?_⟩
  have e1 : f (g * z) = f (z * g) := by
    have : g * z = (g * z * g⁻¹ * z⁻¹) * (z * g) := by group
    rw [this, hf, h0 _ (hc g), hL _ (hc g), one_mulVec, zero_add]
  rw [hf, hf, hz, smul_mulVec, one_mulVec] at e1
  rw [mulVec_smul, ← smul_sub]
  have e2 : T g *ᵥ f z - f z = (d - 1) • f g := by
    rw [sub_smul, one_smul]
    linear_combination (exp := 1) e1
  rw [e2, smul_smul, inv_mul_cancel₀ hd', one_smul]
end GlobalTheory.ResSel.AltSpan
