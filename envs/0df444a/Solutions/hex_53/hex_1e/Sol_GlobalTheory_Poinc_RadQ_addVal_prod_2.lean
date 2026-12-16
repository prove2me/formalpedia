-- Prove2me | solution 2 for GlobalTheory.Poinc.RadQ.addVal_prod
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:30:00.885456+00:00
-- url     : https://prove2.me/submissions/65f567f7-2873-448b-ab0a-667f7dd0cf46

import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeastVectorUniqueInClassModStatement
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierMonomialMemRadicalExtendedMaximalIdeal
import Theorems.hex_4f.hex_db.Thm_Formalism_LatticeIndexTer_LatticeIndexDeterminant_addVal_prod
import Theorems.hex_c2.hex_59.Thm_GlobalTheory_AdditiveValuationProduct_addVal_prod
import Theorems.hex_fa.hex_35.Thm_GlobalTheory_LengthQuotientSpanValuation_addVal_prod
import Theorems.hex_30.hex_74.Thm_GlobalTheory_LengthQuotientValuationDet_addVal_prod
import Theorems.hex_d6.hex_65.Thm_GlobalTheory_RelativeLengthSpanDet_addVal_prod
import Theorems.hex_49.hex_89.Thm_ReciprocityTheory_MultiplicativeHeights_addVal_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.RadQ
open IsDiscreteValuationRing
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
theorem _root_.solution {J : Type*} (S : Finset J) (f : J → R) :
    addVal R (∏ i ∈ S, f i) = ∑ i ∈ S, addVal R (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, (addVal R).map_mul, ih]
