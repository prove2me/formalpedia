-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.cyclic_composition_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:41:32.609824+00:00
-- url     : https://prove2.me/submissions/71cde277-3ff0-44d6-b41d-c5051492fd39

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_e8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleConjOfTraceEqual
import Definitions.hex_8d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilTraceEqOfSameWd
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_74.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_FiniteGLInvariants_AffineLieInvariants_Imports
import Definitions.hex_3b.hex_af.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CyclicComposition
import Theorems.hex_7a.hex_45.Thm_PositivityTheory_Pf1_CLGD_K_CyclicComposition_lift_self
import Theorems.hex_06.hex_6d.Thm_PositivityTheory_Pf1_CLGD_K_CyclicComposition_range_self
import Theorems.hex_3d.hex_52.Thm_PositivityTheory_Pf1_CLGD_K_CyclicComposition_tower_ne_top
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open CyclicComposition
namespace PositivityTheory.Pf1.CLGD.K
theorem _root_.solution : LocalHeckeAlgebra := by
  intro hG hL hO E Ω _ _ _ _ _ _ a ha π hc hr l _ ι r wt HT hR H hH hT
  by_cases hne : H = ⊤
  · subst hne
    exact ⟨CMExt.self E Ω, π, range_self, lift_self hL π hc hr⟩
  · exact tower_ne_top hG hO H.index E Ω a ha π hc hr l ι r wt HT hR H hH hT hne le_rfl
end PositivityTheory.Pf1.CLGD.K
