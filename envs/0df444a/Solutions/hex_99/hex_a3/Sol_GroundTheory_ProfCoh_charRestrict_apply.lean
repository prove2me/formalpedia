-- Prove2me | solution 1 for GroundTheory.ProfCoh.charRestrict_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:16:16.705362+00:00
-- url     : https://prove2.me/submissions/eff4e148-d2d6-4d3f-af88-0035b21437d9

import Mathlib
import Definitions.hex_29.hex_e6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolDefs
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_2d.hex_14.Def_GroundTheory_ProfiniteCohomology_CyclicCup
import Definitions.hex_25.hex_56.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsEqNsmulOfProjEqZero
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel groupCohomology
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution (E : IntermediateField F Ω) [Normal F E]
    (ψ : Additive Gal(Ω/F) →ₜ+ QZ) (hE : ∀ g ∈ E.fixingSubgroup, ψ (Additive.ofMul g) = 0)
    (g : Gal(Ω/F)) :
    charRestrict E ψ hE (Additive.ofMul (AlgEquiv.restrictNormalHom E g)) = charAdd ψ (Additive.ofMul g) := by
  have h : g⁻¹ * (AlgEquiv.restrictNormalHom E g).liftNormal Ω ∈ E.fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv]
    change (AlgEquiv.restrictNormalHom E g)⁻¹ *
      ((AlgEquiv.restrictNormalHom E g).liftNormal Ω).restrictNormal E = 1
    rw [AlgEquiv.restrict_liftNormal, inv_mul_cancel]
  have e := hE _ h
  rw [ofMul_mul, map_add, ofMul_inv, map_neg, neg_add_eq_zero] at e
  change QZ.toAddCircle (ψ (Additive.ofMul ((AlgEquiv.restrictNormalHom E g).liftNormal Ω))) = _
  rw [← e]
  rfl
end GroundTheory.ProfCoh
