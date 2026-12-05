-- Prove2me | solution 1 for GlobalTheory.T.chosenTwist_annihilates_selmerGroups
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:40:21.92853+00:00
-- url     : https://prove2.me/submissions/cf995f18-cf96-42ec-b876-04bfbc196c31

import Mathlib
import Definitions.hex_cc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChosenTwistAnnihilatesSelmerGroups
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_dc.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChosenTwistAnnihilatesSelmerGroupsStatement
import Theorems.hex_a9.hex_4e.Thm_GlobalTheory_NLink_twist_kills_selmer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (C : NChoice D) (I : TwIn D) (ρ : FamilyRepresentationConstants.RhoFam D), NChTie D C → TwGoodAt D C I → KillingConditions.SignatureChoiceCondition ρ C → KillingConditions.KillAt ρ := by
  first | exact @GlobalTheory.NLink.twist_kills_selmer | exact GlobalTheory.NLink.twist_kills_selmer | (intros; apply GlobalTheory.NLink.twist_kills_selmer <;> assumption)
