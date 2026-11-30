-- Prove2me | solution 1 for GlobalTheory.EndOnTorsion.nonzeroLocus_tensSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:43:44.471084+00:00
-- url     : https://prove2.me/submissions/cf818064-daed-4a15-8f0a-540cec984ce8

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit
import Theorems.hex_db.hex_4e.Thm_GlobalTheory_nonzeroLocus_eq_of
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EndOnTorsion
open CechPic LBGerm TorsionZero
variable {X Y : Scheme.{0}}
namespace GlobalTheory.EndOnTorsion
theorem _root_.solution {A B : LB X} (s : A.Sec) (t : B.Sec) :
    nonzeroLocus (tensSec s t) = nonzeroLocus s ⊓ nonzeroLocus t := by
  refine nonzeroLocus_eq_of _ _ (fun y hy => ?_) fun y p hp => ?_
  · obtain ⟨j, hj⟩ := exists_chart_of_mem_nonzeroLocus hy.1
    obtain ⟨j', hj'⟩ := exists_chart_of_mem_nonzeroLocus hy.2
    exact ⟨(j, j'), hj, hj'⟩
  · have e : gs (𝟙 X) y _ ((tensSec s t).f p) = gs (𝟙 X) y _ (s.f p.1) * gs (𝟙 X) y _ (t.f p.2) :=
      (gs_mul _ y _ hp _ _).trans (congrArg₂ (· * ·) (gs_res _ y _ hp _) (gs_res _ y _ hp _))
    rw [e, IsUnit.mul_iff]
    exact and_congr (mem_nonzeroLocus_iff_isUnit s hp.1).symm (mem_nonzeroLocus_iff_isUnit t hp.2).symm
end GlobalTheory.EndOnTorsion
