-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.orderAt_controlledTransform_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:45:54.569827+00:00
-- url     : https://prove2.me/submissions/08722606-d097-4043-b8ad-e5caaccd12e8

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_62.hex_27.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupSmoothness
import Definitions.hex_34.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ControlledTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_1b.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_BlowupDerivativeIdealBound
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_03.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheafOrderDecrease
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_61.hex_de.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_ControlledTransformOrderBound
import Theorems.hex_93.hex_c5.Thm_FunctorialResolution_EmbeddedResolution_stalkIdeal_derivIdealSheafIterate_eq_top_iff_orderAt_le
import Theorems.hex_a1.hex_cf.Thm_FunctorialResolution_EmbeddedResolution_comap_derivIdealSheafIterate_le_exceptionalIdeal_pow_mul
import Theorems.hex_03.hex_86.Thm_FunctorialResolution_EmbeddedResolution_smooth_comp_of_isBlowupAlongIdealSheaf
import Theorems.hex_2b.hex_91.Thm_FunctorialResolution_EmbeddedResolution_stalkIdeal_comap
import Theorems.hex_b1.hex_de.Thm_FunctorialResolution_EmbeddedResolution_stalkIdeal_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (hZ : HasStrictNormalCrossingsWith p Z E) (hπ : Blowup.IsBlowupAlongIdealSheaf π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (z : X) (hz : orderAt I z ≤ (m : ℕ∞)) (x₁ : X₁)
    (hx₁ : π.base x₁ = z) :
    orderAt (controlledTransform π Z I m hπ hI) x₁ ≤ (m : ℕ∞) := by
  subst hx₁
  have hsm : AlgebraicGeometry.Smooth (π ≫ p) := smooth_comp_of_isBlowupAlongIdealSheaf hZ hπ
  have h1 : stalkIdeal (derivIdealSheafIterate k p m I) (π.base x₁) = ⊤ :=
    (stalkIdeal_derivIdealSheafIterate_eq_top_iff_orderAt_le k p I m (π.base x₁)).2 hz
  have h2 : (derivIdealSheafIterate k p m I).comap π ≤
      Blowup.exceptionalIdeal π Z ^ (m - m) *
        derivIdealSheafIterate k (π ≫ p) m (controlledTransform π Z I m hπ hI) :=
    comap_derivIdealSheafIterate_le_exceptionalIdeal_pow_mul k p π Z E hZ hπ I m hI m le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at h2
  have h3 : stalkIdeal ((derivIdealSheafIterate k p m I).comap π) x₁ = ⊤ := by
    rw [stalkIdeal_comap, h1, Ideal.map_top]
  have h4 := stalkIdeal_mono h2 x₁
  rw [h3, top_le_iff] at h4
  exact (stalkIdeal_derivIdealSheafIterate_eq_top_iff_orderAt_le k (π ≫ p)
    (controlledTransform π Z I m hπ hI) m x₁).1 h4
end FunctorialResolution.EmbeddedResolution
