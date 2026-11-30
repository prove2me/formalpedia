-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.layer_inflation_h2_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:48:58.564781+00:00
-- url     : https://prove2.me/submissions/5c7f738f-6d24-4b93-8fad-2e7358ec88b8

import Mathlib
import Definitions.hex_ad.hex_83.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsIntEKMulVbar
import Definitions.hex_29.hex_fb.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_GalBasic
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Definitions.hex_ff.hex_81.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfResEqZeroOfCoprime
import Definitions.hex_5b.hex_38.Def_ReciprocityTheory_GroupCohomology_FiniteLevel
import Definitions.hex_9b.hex_76.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_EqZeroOfMemBrKerOfCoprime
import Theorems.hex_18.hex_dc.Thm_ReciprocityTheory_Coh_InflationRestrictionInvariants_invariants_isInvRep
import Theorems.hex_66.hex_e4.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_isClosed_subG
import Theorems.hex_33.hex_7b.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_multiplicative_inflation_h2_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
variable (p : ℕ) [Fact p.Prime] (K L : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {p K L}
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution [(subG p K L).Normal] : Injective ((layerInf p K L).hom.H 2) :=
  multiplicative_inflation_h2_injective p K (subG p K L) (isClosed_subG p K L) _ _ (InflationRestrictionInvariants.invariants_isInvRep _ _)
end ReciprocityTheory.DiscreteGroups.LocalClassField
