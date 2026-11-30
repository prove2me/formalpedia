-- Prove2me | solution 1 for GlobalTheory.nonzeroLocus_chartSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:25:07.506211+00:00
-- url     : https://prove2.me/submissions/df464525-41a2-4edd-9d4a-5f41808b04fd

import Mathlib
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Theorems.hex_43.hex_63.Thm_GlobalTheory_gs_chartSec
import Theorems.hex_ad.hex_f8.Thm_GlobalTheory_exists_chart_of_mem_nonzeroLocus
import Theorems.hex_63.hex_97.Thm_GlobalTheory_mem_nonzeroLocus_iff_isUnit
import Theorems.hex_3f.hex_26.Thm_GlobalTheory_mem_nonzeroLocus_iff_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open LBGerm
variable {X Y Y' Z : Scheme.{0}}
variable {A' : LB Y'} {A : LB Y} {h : Y' ⟶ Y}
namespace GlobalTheory
theorem _root_.solution (a : ChartPull A' A h) (s : A.Sec)
    (hc : ∀ (y : Y') j, h y ∈ A.U j → ∃ i, y ∈ A'.U i) :
    nonzeroLocus (chartSec a s) = h ⁻¹ᵁ nonzeroLocus s := by
  refine SetLike.ext fun y => ?_
  have key : ∀ i, y ∈ A'.U i → (y ∈ nonzeroLocus (chartSec a s) ↔ h y ∈ nonzeroLocus s) := fun i hi => by
    rw [mem_nonzeroLocus_iff_isUnit _ hi, mem_nonzeroLocus_iff_pull s h y (a.le i hi), gs_chartSec a s (𝟙 Y') y i hi,
      Category.id_comp]
  constructor
  · intro hy
    obtain ⟨i, hi⟩ := exists_chart_of_mem_nonzeroLocus hy
    exact (key i hi).1 hy
  · intro hy
    obtain ⟨j, hj⟩ := exists_chart_of_mem_nonzeroLocus (show h y ∈ nonzeroLocus s from hy)
    obtain ⟨i, hi⟩ := hc y j hj
    exact (key i hi).2 hy
end GlobalTheory
