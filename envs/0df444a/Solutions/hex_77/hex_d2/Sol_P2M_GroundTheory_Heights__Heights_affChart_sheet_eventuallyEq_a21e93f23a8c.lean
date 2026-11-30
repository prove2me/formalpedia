-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_affChart_sheet_eventuallyEq_a21e93f23a8c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:56:15.759505+00:00
-- url     : https://prove2.me/submissions/099246ed-feb3-447f-b8f9-74d7a02b51ab

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaneSliceMass
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaneSliceMass
import Theorems.hex_f5.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_tailProj_mulVec_88c4b9642889
import Theorems.hex_85.hex_04.Thm_P2M_GroundTheory_Heights__Heights_mem_zeroSet_affChartIdeal_3511a2d30686

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology ComplexSets
open scoped ContDiff Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {e : ℕ} {y : Fin e → ℂ} {s : (Fin e → ℂ) → Fin (e + 1) → ℂ}
    (h : IsSheetAt (affChartIdeal e) (tailProj e) (Fin.cons 1 y) s) :
    s =ᶠ[𝓝 y] fun y' => (Fin.cons 1 y' : Fin (e + 1) → ℂ) := by
  obtain ⟨U, hU, hyU, -, -, hsec, -⟩ := h
  rw [tailProj_mulVec, Fin.tail_cons] at hyU
  filter_upwards [hU.mem_nhds hyU] with y' hy'
  obtain ⟨h1, h2⟩ := hsec y' hy'
  rw [tailProj_mulVec] at h1
  rw [mem_zeroSet_affChartIdeal] at h2
  rw [← Fin.cons_self_tail (s y'), h2, h1]
end GroundTheory.Heights₂.Heights
