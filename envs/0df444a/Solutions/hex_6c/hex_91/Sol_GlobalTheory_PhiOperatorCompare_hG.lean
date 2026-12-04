-- Prove2me | solution 1 for GlobalTheory.PhiOperatorCompare.hG
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:34:24.122488+00:00
-- url     : https://prove2.me/submissions/4fa5f1da-4ff3-4abc-9b6b-2ef6c6818608

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_85.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_PairingRatioBijection
import Definitions.hex_6b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsZeroOfIsAddSelf
import Definitions.hex_a1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaOperatorsProjectiveRepresentation
import Definitions.hex_cf.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_WeilQkPairingExistsUniqueTorus
import Definitions.hex_b9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PtEqOfProportional
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_64.hex_26.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueLineGen
import Theorems.hex_e0.hex_0e.Thm_GlobalTheory_AbLaw_AllLaws_laws_of_h0_eq_one
import Theorems.hex_a8.hex_1c.Thm_GlobalTheory_AbLaw_finrank_sections_principal_polarisation_eq_one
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PhiOperatorCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.TorusPointForms GlobalTheory.IndefiniteRowSideFullHecke.TranslatedLineGenerators
open GlobalTheory.GtPointsCompare (castGen pairEquiv ptEquiv rel_iff)
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
variable {F : Type} [Field F] [Algebra (FractionRing R) F] {k : ℕ}

theorem solution : GlobalFnsSt := by
  have repairedLemma : _root_.ReciprocityTheory.ChartRestriction.G.Out.Laws ∧ _root_.ReciprocityTheory.ChartRestriction.G.Out.Laws2 :=
    _root_.GlobalTheory.AbLaw.AllLaws.laws_of_h0_eq_one _root_.GlobalTheory.AbLaw.finrank_sections_principal_polarisation_eq_one
  exact repairedLemma.1.globalFns
