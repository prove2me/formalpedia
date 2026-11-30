-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.gco_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:05:46.008958+00:00
-- url     : https://prove2.me/submissions/a3fb4de7-1c7f-475c-9612-4c9c1de7e35e

import Definitions.hex_c6.hex_bc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQ
import Definitions.hex_61.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_MeasurableEmbeddingUpqMat
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology Filter
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ} {P Q : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) :
    (volume : Measure (KCo ε)).IsAddHaarMeasure ∧ (volume : Measure (PCoord ε → ℂ)).IsAddHaarMeasure ∧
      (volume : Measure (GCo ε)).IsAddHaarMeasure := by
  have h1 : (volume : Measure (Fin n → ℝ)).IsAddHaarMeasure := by
    show (Measure.pi fun _ => (volume : Measure ℝ)).IsAddHaarMeasure; infer_instance
  have h2 : (volume : Measure (KPair ε → ℂ)).IsAddHaarMeasure := by
    show (Measure.pi fun _ => (volume : Measure ℂ)).IsAddHaarMeasure; infer_instance
  have h3 : (volume : Measure (PCoord ε → ℂ)).IsAddHaarMeasure := by
    show (Measure.pi fun _ => (volume : Measure ℂ)).IsAddHaarMeasure; infer_instance
  have h4 : (volume : Measure (KCo ε)).IsAddHaarMeasure := by
    show ((volume : Measure (Fin n → ℝ)).prod (volume : Measure (KPair ε → ℂ))).IsAddHaarMeasure
    infer_instance
  refine ⟨h4, h3, ?_⟩
  show ((volume : Measure (KCo ε)).prod (volume : Measure (PCoord ε → ℂ))).IsAddHaarMeasure
  exact MeasureTheory.Measure.prod.instIsAddHaarMeasure _ _
end ReciprocityTheory.ChartRestriction.DS
