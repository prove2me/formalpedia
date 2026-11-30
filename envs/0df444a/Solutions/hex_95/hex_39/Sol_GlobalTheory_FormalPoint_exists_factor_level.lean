-- Prove2me | solution 1 for GlobalTheory.FormalPoint.exists_factor_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:16:06.701105+00:00
-- url     : https://prove2.me/submissions/b7d5bd5f-bed4-464d-a437-92bbd3f50c7a

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_b2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPushoutQuotientMap
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Theorems.hex_80.hex_56.Thm_GlobalTheory_NilpotentLift_isPushout_quotient_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormalPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] (I : Ideal R) {S : Type} [CommRing S] (φ : R →+* S)
namespace GlobalTheory.FormalPoint
theorem _root_.solution {e : ℕ} {Z : Scheme.{0}} (r : Z ⟶ Spec (CommRingCat.of S))
    (σ : Z ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) (h : r ≫ spMap φ = σ ≫ thick R I e) :
    ∃ l, l ≫ adicLevelι (I.map φ) (e + 1) = r := by
  have H := isPullback_SpecMap_of_isPushout _ _ _ _
    (NilpotentLift.isPushout_quotient_map (I ^ (e + 1)) (CommRingCat.ofHom φ))
  have hle : I.map φ ^ (e + 1) ≤ (I ^ (e + 1)).map φ := (Ideal.map_pow φ I (e + 1)).ge
  refine ⟨H.lift r σ h ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor hle)), ?_⟩
  rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.factor_comp_mk]
  exact H.lift_fst r σ h
end GlobalTheory.FormalPoint
