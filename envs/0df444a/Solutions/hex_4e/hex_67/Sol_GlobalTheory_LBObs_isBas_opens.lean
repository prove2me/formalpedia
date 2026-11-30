-- Prove2me | solution 1 for GlobalTheory.LBObs.isBas_opens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:07:27.910787+00:00
-- url     : https://prove2.me/submissions/422e47a9-8d2a-45ca-ac4d-238e97fba274

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
open GlobalTheory GlobalTheory.LBObs
variable {X : Scheme.{0}} {C : Type} [Category.{0} C]
namespace GlobalTheory.LBObs
theorem _root_.solution : IsBas (C := (X.Opens)ᵒᵖ) fun U ↦ U.unop :=
  ⟨fun _ U hx ↦ ⟨Opposite.op U, hx, le_rfl⟩, fun t₁ t₂ _ U hx h₁ h₂ ↦
    ⟨Opposite.op (t₁.unop ⊓ t₂.unop ⊓ U), ⟨(homOfLE (inf_le_left.trans inf_le_left)).op⟩,
      ⟨(homOfLE (inf_le_left.trans inf_le_right)).op⟩, ⟨⟨h₁, h₂⟩, hx⟩, inf_le_right⟩⟩
end GlobalTheory.LBObs
