-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_recR_congr_metric_ce99da0e2dba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:18:48.789779+00:00
-- url     : https://prove2.me/submissions/cabc8b44-9b6f-4d27-8f99-11ec90a27583

import Mathlib
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ff.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterExtLocal
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_b2.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocal
import Theorems.hex_df.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_ptsLocal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
open GroundTheory.Heights₂.Heights.ForSecondHalf.MetricLocal
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.ForSecondHalf.MetricLocal
theorem _root_.solution (I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ)
    (P : Ideal (MRing ι)) {m : ℕ} (L L' : Fin m → HermLine ι) (C C' : HermLine ι) (s : MRing ι)
    (hI : ∀ W ∈ divSupp P s, IsHorizontal W → I W m L = I W m L')
    (ha : ∀ j, (L j).a = (L' j).a) (hh : ∀ j, ∀ z ∈ mcPts P, (L j).h z = (L' j).h z)
    (hC : ∀ z ∈ mcPts P, C.h z = C'.h z) :
    recR I P L C s = recR I P L' C' s := by
  classical
  have hdeg : (fun j => (L j).a) = (fun j => (L' j).a) := funext ha
  unfold recR
  congr 1
  · refine finsum_mem_congr rfl fun W hW => ?_
    by_cases hhor : IsHorizontal W
    · rw [if_pos hhor, if_pos hhor, hI W hW hhor]
    · rw [if_neg hhor, if_neg hhor, hdeg]
  · unfold arInt
    refine (ReciprocityTheory.ChartRestriction.G.Geo.ptsLocal K ι P m 0 _ _ _ _ (fun j z hz => ?_) (fun z hz => ?_)).2
    · simp only [hh j z hz]
    · simp only [logNorm, hC z hz]
end GroundTheory.Heights₂.Heights.ForSecondHalf.MetricLocal
