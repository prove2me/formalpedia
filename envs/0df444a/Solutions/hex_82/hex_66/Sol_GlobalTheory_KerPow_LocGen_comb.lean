-- Prove2me | solution 1 for GlobalTheory.KerPow.LocGen.comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:57:29.205517+00:00
-- url     : https://prove2.me/submissions/100c0e47-f1d9-4547-9018-bd2d000d2396

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KerPow
variable {X Y Y' B B' : Scheme.{0}} {L : LB X} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K'']
namespace GlobalTheory.KerPow
namespace LocGen
theorem _root_.solution (hL : L.IsLB) {π : Y ⟶ B} {φ : K → (Y ⟶ X)} {ε : K → ℤ} {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ}
    {φ'' : K'' → (Y ⟶ X)} {ε'' : K'' → ℤ} (H : LocGen L π φ ε) (H' : LocGen L π φ' ε')
    (e : ∀ (U : Type) [CommGroup U] (h : (Y ⟶ X) → U),
      (∏ k, h (φ k) ^ ε k) * (∏ k, h (φ' k) ^ ε' k)⁻¹ = ∏ k, h (φ'' k) ^ ε'' k) : LocGen L π φ'' ε'' := by
  intro p
  obtain ⟨V, hV, t⟩ := H p
  obtain ⟨V', hV', t'⟩ := H' p
  refine ⟨V ⊓ V', ⟨hV, hV'⟩, ?_⟩
  have a := t.pull (Y.homOfLE (show π ⁻¹ᵁ (V ⊓ V') ≤ π ⁻¹ᵁ V from fun _ h => h.1))
    (φ' := fun k => (π ⁻¹ᵁ (V ⊓ V')).ι ≫ φ k) (fun k => by rw [← Category.assoc, Scheme.homOfLE_ι])
  have a' := t'.pull (Y.homOfLE (show π ⁻¹ᵁ (V ⊓ V') ≤ π ⁻¹ᵁ V' from fun _ h => h.2))
    (φ' := fun k => (π ⁻¹ᵁ (V ⊓ V')).ι ≫ φ' k) (fun k => by rw [← Category.assoc, Scheme.homOfLE_ι])
  exact a.comb hL a' fun U _ h => e U fun q => h ((π ⁻¹ᵁ (V ⊓ V')).ι ≫ q)
end LocGen
end GlobalTheory.KerPow
