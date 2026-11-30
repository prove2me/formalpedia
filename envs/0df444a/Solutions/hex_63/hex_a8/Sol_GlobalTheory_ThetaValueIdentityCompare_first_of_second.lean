-- Prove2me | solution 1 for GlobalTheory.ThetaValueIdentityCompare.first_of_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:30:30.210434+00:00
-- url     : https://prove2.me/submissions/340ea7cf-1afa-4aa6-84f9-e46ebf27bc6e

import Mathlib
import Definitions.hex_e3.hex_83.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HarmonicValueSplitOfExtension
import Definitions.hex_bb.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ThetaValueRamifiedExtension
import Definitions.hex_28.hex_35.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FirstFormIffSecondForm
import Theorems.hex_c1.hex_47.Thm_GlobalTheory_ThetaValueIdentityCompare_firstForm_iff_secondForm
import Theorems.hex_d7.hex_e0.Thm_GlobalTheory_ThetaValueIdentityCompare_FirstForm_mono
import Theorems.hex_7c.hex_9f.Thm_GlobalTheory_ThetaValueIdentityCompare_first_iff
import Theorems.hex_b8.hex_a9.Thm_GlobalTheory_ThetaValueIdentityCompare_second_iff
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono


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
open GlobalTheory GlobalTheory.ThetaValueIdentityCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaValueRamifiedExtension
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ThetaValueIdentityCompare
theorem _root_.solution (hB : ThetaValueIdentity) : HarmonicValueAfterExtension :=
  first_iff.2 (((firstForm_iff_secondForm _).2 (second_iff.1 hB)).mono fun _ _ _ _ _ _ _ _ _ _ => trivial)
end GlobalTheory.ThetaValueIdentityCompare
