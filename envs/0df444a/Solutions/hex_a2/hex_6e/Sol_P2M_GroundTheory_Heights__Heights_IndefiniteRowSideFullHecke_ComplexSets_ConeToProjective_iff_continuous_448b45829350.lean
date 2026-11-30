-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_ConeToProjective_iff_continuous_448b45829350
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:35:35.093133+00:00
-- url     : https://prove2.me/submissions/91721410-3926-41bd-826a-91359a465356

import Mathlib
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_e4.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_Assembly
import Definitions.hex_3c.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PAffineChartTrdeg
import Definitions.hex_c8.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_ChowForms_PChartDehomog
import Definitions.hex_e7.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsCurrent
import Definitions.hex_3f.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_EqZeroOfMemZeroLocusLineOriginIdeal
import Definitions.hex_bd.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_ImportsBis
import Definitions.hex_92.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_GraphChartEventuallyEqSheet
import Definitions.hex_7b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_MeasurableOfContinuousOnNeZero
import Theorems.hex_d7.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_slice_integral_eq_c6b2c0cc8675
import Theorems.hex_43.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_isProjPrime_of_isAffVariety_efd74202bd31
import Theorems.hex_86.hex_42.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_exists_isChowForm_iff_242631feee59

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
open MvPolynomial MeasureTheory Filter Topology Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
namespace ConeToProjective
theorem _root_.solution :
    GroundTheory.Heights₂.Heights.ConeToProjective.Statement ↔ ConeToProjectiveContinuous.Statement := by
  constructor
  · intro H n e h J ℓ g hA hH hℓ hgc hg
    have hP := isProjPrime_of_isAffVariety hA hH
    obtain ⟨F, hF⟩ := (exists_isChowForm_iff (e := e) hP).mpr hA
    rw [H n e h J F ℓ g hP hF hℓ (fun t x ht => hg t ht x) hgc, slice_integral_eq h g hA hH hℓ]
  · intro H n e h J F ℓ g hP hF hℓ hg hgc
    have hA : IsAffVariety J (e + 1) := (exists_isChowForm_iff hP).mp ⟨F, hF⟩
    rw [H n e h J ℓ g hA hP.isHomog hℓ hgc (fun c hc y => hg c y hc),
      slice_integral_eq h g hA hP.isHomog hℓ]
end ConeToProjective
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ComplexSets
