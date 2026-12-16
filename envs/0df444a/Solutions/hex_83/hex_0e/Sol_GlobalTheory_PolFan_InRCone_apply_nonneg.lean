-- Prove2me | solution 1 for GlobalTheory.PolFan.InRCone.apply_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:41:02.589603+00:00
-- url     : https://prove2.me/submissions/f980cae9-8ac5-4843-85da-75b7ed1d81d8

import Mathlib
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Theorems.hex_1f.hex_5f.Thm_GlobalTheory_PolFan_apply_eq_of_toReal_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan
variable {X : Type} [AddCommGroup X]
namespace GlobalTheory.PolFan
namespace InRCone
theorem _root_.solution {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X} {β : LinearMap.BilinForm ℤ X}
    (h : InRCone γ β) (ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) (hℓ : ∀ i, 0 ≤ ℓ (γ i)) : 0 ≤ ℓ β := by
  obtain ⟨c, hc, hβ⟩ := h
  have e := apply_eq_of_toReal_eq hβ ℓ
  have hr : (0 : ℝ) ≤ ℓ β := by
    rw [e]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (by exact_mod_cast hℓ i)
  exact_mod_cast hr
end InRCone
end GlobalTheory.PolFan
