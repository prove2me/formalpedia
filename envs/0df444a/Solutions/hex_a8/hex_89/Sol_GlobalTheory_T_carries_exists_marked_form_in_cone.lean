-- Prove2me | solution 1 for GlobalTheory.T.carries_exists_marked_form_in_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:14:16.058115+00:00
-- url     : https://prove2.me/submissions/f36d0bda-8d6e-4583-a4eb-9e5347d55944

import Mathlib
import Definitions.hex_5e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriesExistsMarkedFormInCone
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_db.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriesExistsMarkedFormInConeStatement
import Theorems.hex_29.hex_fc.Thm_GlobalTheory_PolFan_carries_exists_marked


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] (bar : O → O) (w0 : O) (c : FormFamily O) {X₀ : Type} [AddCommGroup X₀] [Module O X₀] [Module.Finite O X₀] {m : ℕ} (δ₀ : Fin m → LinearMap.BilinForm ℤ X₀) (v : LinearMap.BilinForm ℤ X₀) (t : Fin m → ℝ),
  v ∈ balForms bar X₀ → v ≠ 0 → (∀ y, 0 ≤ v y y) → c.Carries δ₀ → (∀ i, 0 ≤ t i) → toReal v = ∑ i, t i • toReal (δ₀ i) →
  ∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] (m' : ℕ) (δ : Fin m' → LinearMap.BilinForm ℤ X), c.Carries δ →
    ∃ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) ∧ (OrbMark.orbFun O w0 v).evalZ β = 1 ∧ InRCone δ β := by
  first | exact @GlobalTheory.PolFan.carries_exists_marked | exact GlobalTheory.PolFan.carries_exists_marked | (intros; apply GlobalTheory.PolFan.carries_exists_marked <;> assumption)
end _root_.GlobalTheory.T
