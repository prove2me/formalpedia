-- Prove2me | solution 1 for GlobalTheory.AV.AbVar.bcMap_functorial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:31:49.109665+00:00
-- url     : https://prove2.me/submissions/79ca5476-f4c8-4614-986b-4bc1cdabfff2

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_68.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapSurjective
import Theorems.hex_19.hex_8e.Thm_GlobalTheory_AV_AbVar_bcMap_injective
import Theorems.hex_a9.hex_71.Thm_GlobalTheory_AV_AbVar_bcMap_add
import Theorems.hex_b4.hex_79.Thm_GlobalTheory_AV_AbVar_bcMap_comp
import Theorems.hex_7e.hex_02.Thm_GlobalTheory_AV_AbVar_bcMap_id
import Theorems.hex_0f.hex_78.Thm_GlobalTheory_FieldModel_bcMap_comp
import Theorems.hex_d3.hex_c3.Thm_GlobalTheory_Spread_bcMap_id
import Theorems.hex_1a.hex_5e.Thm_GlobalTheory_UU_bcMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar
namespace GlobalTheory.AV.AbVar
theorem _root_.solution : ∀ (K : Type) [Field K] (L : Type) [Field L] [Algebra K L] (A B C : AbVar K),
    (∀ f g : A ⟶ B, bcMap L (f + g) = bcMap L f + bcMap L g) ∧
    (∀ (f : A ⟶ B) (g : B ⟶ C), bcMap L (f ≫ g) = bcMap L f ≫ bcMap L g) ∧ bcMap L (𝟙 A) = 𝟙 _ ∧
    Function.Injective (bcMap L : (A ⟶ B) → _) :=
  fun _ _ L _ _ A B _ => ⟨bcMap_add L, bcMap_comp L, bcMap_id L A, bcMap_injective L A B⟩
end GlobalTheory.AV.AbVar
