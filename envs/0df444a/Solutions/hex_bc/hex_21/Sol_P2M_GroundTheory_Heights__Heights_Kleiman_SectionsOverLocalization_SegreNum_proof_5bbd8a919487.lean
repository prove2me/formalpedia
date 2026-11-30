-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_proof_5bbd8a919487
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:08:15.476667+00:00
-- url     : https://prove2.me/submissions/3d9730c2-8e43-4aff-a88d-fa1c8de33e36

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
import Theorems.hex_88.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_eventuallyEq_mixedDiff_631d69e0a62d
import Theorems.hex_44.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_mixedDiff_shift_a3cb14563ed5
import Theorems.hex_20.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_eventually_shift_iff_bd58be7afc6c
import Theorems.hex_60.hex_db.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_hilbFn_segreJoin_3de22e774062
import Theorems.hex_d3.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_Relabel_eventualValue_congr_ad72207f60cd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open SegreNum
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace SegreNum
theorem _root_.solution : SegreNum.Statement := by
  intro F _ K _ _ ι _ Ω _ _ y _ n μs
  unfold NumbersDVR.intNum
  have hE : NumbersDVR.hilbFn (mIdealOver F (segreJoin y)) =ᶠ[atTop]
      fun D => NumbersDVR.hilbFn (mIdealOver F y) (shiftDeg D) := by
    filter_upwards [eventually_ge_atTop 0] with D hD
    exact hilbFn_segreJoin y D fun j => hD j
  have hM := eventuallyEq_mixedDiff (fun j => IndefiniteRowSideFullHecke.Kleiman2.pullDeg (K₁ := Unit) (μs j)) hE
  rw [mixedDiff_shift] at hM
  refine FieldNumbers.Relabel.eventualValue_congr fun c => ?_
  rw [← eventually_shift_iff (NumbersDVR.mixedDiff μs (NumbersDVR.hilbFn (mIdealOver F y))) c]
  constructor
  · intro h
    filter_upwards [h, hM] with D h1 h2
    rw [← h2, h1]
  · intro h
    filter_upwards [h, hM] with D h1 h2
    rw [h2, h1]
end SegreNum
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
