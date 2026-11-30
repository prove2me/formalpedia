-- Prove2me | solution 1 for GlobalTheory.GenLimit.whiskerRight_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:24:53.825456+00:00
-- url     : https://prove2.me/submissions/02fa1b4f-4660-4879-8a73-cb1f61123a65

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GenLimit
variable {S : Scheme.{0}} (A : Over S)
variable [GrpObj A] (L : LB A.left)
namespace GlobalTheory.GenLimit
theorem _root_.solution {T T' : Over S} (a : T' ⟶ T) (x : T ⟶ A) (k : Fin 2) :
    ![(lift (fst T' A ≫ a ≫ x) (snd T' A) ≫ μ[A]).left, (snd T' A).left] k =
      (a ▷ A).left ≫ ![(lift (fst T A ≫ x) (snd T A) ≫ μ[A]).left, (snd T A).left] k := by
  fin_cases k
  · refine congrArg (fun q => q.left) (show lift (fst T' A ≫ a ≫ x) (snd T' A) ≫ μ[A] =
      (a ▷ A) ≫ lift (fst T A ≫ x) (snd T A) ≫ μ[A] from ?_)
    rw [← Category.assoc (a ▷ A), comp_lift, whiskerRight_fst_assoc, whiskerRight_snd]
  · exact congrArg (fun q => q.left) (whiskerRight_snd a A).symm
end GlobalTheory.GenLimit
