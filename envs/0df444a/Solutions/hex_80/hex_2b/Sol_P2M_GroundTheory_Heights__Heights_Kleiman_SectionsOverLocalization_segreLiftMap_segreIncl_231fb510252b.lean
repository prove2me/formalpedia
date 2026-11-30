-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreLiftMap_segreIncl_231fb510252b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:48:36.870776+00:00
-- url     : https://prove2.me/submissions/fabb214a-9889-4be2-94f5-e27f43dbb332

import Mathlib
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_0f.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailTer
import Definitions.hex_28.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimSegreLift
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsRelevant)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
variable {F : Type} [Field F] {K : Type} [Fintype K] {ι : K → Type}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (W : Ideal (MRing ι F)) (s : MRing ι F) :
    segreLiftMap ι F W (segreIncl ι F s) = Polynomial.C (Ideal.Quotient.mk W s) := by
  have h : (segreLiftMap ι F W).comp (segreIncl ι F) =
      (IsScalarTower.toAlgHom F (MRing ι F ⧸ W) (Polynomial (MRing ι F ⧸ W))).comp
        (Ideal.Quotient.mkₐ F W) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp [segreIncl, segreLiftMap, segreLiftVal]
  simpa using DFunLike.congr_fun h s
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
