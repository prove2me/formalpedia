-- Prove2me | solution 1 for P2M_GlobalTheory_TorusTangent_gt_T_const_d1dcdb878c58
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:21:03.679083+00:00
-- url     : https://prove2.me/submissions/b908872f-3a14-4f9d-99dc-87a672510158

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Theorems.hex_d5.hex_25.Thm_GlobalTheory_TorusTangent_zeroT_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusTangent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
variable {R : Type} [CommRing R] [IsDomain R] {D : Out.DegPre R} {T : Over (Spec (CommRingCat.of R))}
namespace GlobalTheory.TorusTangent
theorem _root_.solution (χ : D.X) (k : Fin 4) :
    ∃ x : Spec (CommRingCat.of R) ⟶ D.P.A.left, Out.DegPre.gtφT D T (Out.DegPre.zeroT D T) χ k = T.hom ≫ x := by
  fin_cases k
  · refine ⟨(D.c χ).left, ?_⟩
    show (Out.DegPre.cT D T χ * 1).left = _
    rw [_root_.mul_one]; rfl
  · exact ⟨(D.c χ).left, rfl⟩
  · exact ⟨_, zeroT_left⟩
  · exact ⟨_, zeroT_left⟩
end GlobalTheory.TorusTangent
