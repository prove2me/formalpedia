-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.QRH.measurableEmbedding_qrW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:43:33.873811+00:00
-- url     : https://prove2.me/submissions/3bde7099-eadd-434b-9ce2-b44584b5ce80

import Definitions.hex_35.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_LeftMulMapEqTransposeConj
import Definitions.hex_92.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriUniq
import Definitions.hex_d9.hex_91.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QrMapMeasurableSetImage
import Definitions.hex_fc.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DetNull
import Definitions.hex_b0.hex_b0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QRHaarA
import Theorems.hex_0d.hex_0c.Thm_ReciprocityTheory_ChartRestriction_DS_QRH_measurableSet_qrDom
import Theorems.hex_54.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_QRH_measurable_qrMap
import Theorems.hex_83.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_qrMap_injOn
import Theorems.hex_87.hex_fe.Thm_ReciprocityTheory_ChartRestriction_DS_qrMap_measurableSet_image


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.QRH
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.QRH
theorem _root_.solution : MeasurableEmbedding (qrW (N := N)) where
  injective := by
    intro p q h
    exact Subtype.ext (qrMap_injOn p.2 q.2 h)
  measurable := measurable_qrMap.comp measurable_subtype_coe
  measurableSet_image' := by
    intro s hs
    have h1 : MeasurableSet (Subtype.val '' s : Set (UNgrp N × TriCo N)) :=
      (MeasurableEmbedding.subtype_coe measurableSet_qrDom).measurableSet_image' hs
    have h2 : qrW '' s = qrMap '' (Subtype.val '' s) := by
      rw [Set.image_image]; rfl
    rw [h2]
    refine qrMap_measurableSet_image _ h1 ?_
    rintro _ ⟨p, _, rfl⟩
    exact p.2
end ReciprocityTheory.ChartRestriction.DS.QRH
