-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_sum_lintegral_eq_mInt_4667187761f2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:02:53.411056+00:00
-- url     : https://prove2.me/submissions/3115ed66-d5ec-4584-a4f7-860ac51df453

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
import Theorems.hex_41.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_weight_nonneg_5d8d43ad90ff
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_8b.hex_94.Thm_ReciprocityTheory_AnForm_M_integrableOn_weight


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens ChartPartition)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {Yo : Set X}
  {th : LocPot X} {u : Fin D → X → ℝ}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
theorem _root_.solution [CompactSpace X] [T2Space X] (hYo : IsOpen Yo)
    (hth : IsPotential A th) (hu : ∀ i, A.SmoothOn Yo (u i))
    (hnn : ∀ i, FormNonneg A Yo (potForm th (u i))) (h : X → ℝ) (h0 : ∀ x, 0 ≤ h x)
    (hoff : ∀ x, x ∉ Yo → h x = 0) (hI : MIntegrable A (fun i => potForm th (u i)) h) :
    ∑ i, ∫⁻ z in (A.chart i).target,
      ENNReal.ofReal ((ReciprocityTheory.AnForm.M.existsPartition A).some.χ i ((A.chart i).symm z) *
        h ((A.chart i).symm z) * locDens A (fun i => potForm th (u i)) i z) = ENNReal.ofReal (mInt A (fun i => potForm th (u i)) h) := by
  rw [mInt, dif_pos (ReciprocityTheory.AnForm.M.existsPartition A)]
  unfold ReciprocityTheory.AnForm.M.integralWith
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => setIntegral_nonneg
    (A.chart i).open_target.measurableSet fun z hz => weight_nonneg hYo hth hu hnn _ h h0 hoff i hz)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (ofReal_integral_eq_lintegral_ofReal
    (ReciprocityTheory.AnForm.M.integrableOn_weight A _ _ h hI i)
    (ae_restrict_of_forall_mem (A.chart i).open_target.measurableSet
      fun z hz => weight_nonneg hYo hth hu hnn _ h h0 hoff i hz)).symm
end GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
