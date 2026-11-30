-- Prove2me | solution 1 for GlobalTheory.LetterDenom.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:20:01.457992+00:00
-- url     : https://prove2.me/submissions/3ee66bb1-7920-4adc-8623-398e937f9552

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_8b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLetterRingOverDVRPolynomialDenominators
import Theorems.hex_9b.hex_2b.Thm_GlobalTheory_LetterDenom_map_arcDetR
import Theorems.hex_ac.hex_1b.Thm_GlobalTheory_LetterDenom_den_ne_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
noncomputable section
open GlobalTheory GlobalTheory.LetterDenom
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable (Dw : Datum H) (V K : Type) [CommRing V] [IsDomain V] [Field K] {ϖ : V}
namespace GlobalTheory.LetterDenom
theorem _root_.solution (hϖ : ϖ ≠ 0) (φ : PowerSeries V →+* LaurentSeries K) (hφ : Function.Injective φ) :
    ∃ ψ : ArcSR Dw V ϖ →+* ArcS Dw K,
      ψ.comp (algebraMap (MvPolynomial (ArcLt Dw) (PowerSeries V)) (ArcSR Dw V ϖ)) =
        (algebraMap (MvPolynomial (ArcLt Dw) (LaurentSeries K)) (ArcS Dw K)).comp (MvPolynomial.map φ) := by
  have hu : IsUnit (((algebraMap (MvPolynomial (ArcLt Dw) (LaurentSeries K)) (ArcS Dw K)).comp
      (MvPolynomial.map φ)) (MvPolynomial.C (PowerSeries.C ϖ * PowerSeries.X) * arcDetR Dw V)) := by
    rw [map_mul]
    refine IsUnit.mul ?_ ?_
    · have hne : φ (PowerSeries.C ϖ * PowerSeries.X) ≠ 0 := by
        intro h
        apply den_ne_zero Dw V hϖ
        rw [hφ (h.trans (map_zero _).symm), map_zero, zero_mul]
      rw [RingHom.comp_apply, MvPolynomial.map_C]
      exact (hne.isUnit.map MvPolynomial.C).map _
    · rw [RingHom.comp_apply, map_arcDetR]
      exact IsLocalization.Away.algebraMap_isUnit _
  exact ⟨IsLocalization.Away.lift _ hu, IsLocalization.Away.lift_comp _ hu⟩
end GlobalTheory.LetterDenom
