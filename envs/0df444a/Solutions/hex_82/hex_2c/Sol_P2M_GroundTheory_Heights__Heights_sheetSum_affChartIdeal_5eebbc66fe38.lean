-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_sheetSum_affChartIdeal_5eebbc66fe38
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:21:03.49261+00:00
-- url     : https://prove2.me/submissions/d5c8600b-806c-4f71-a653-890730dc4ca8

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaneSliceMass
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaneSliceMass
import Theorems.hex_af.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_fibre_affChartIdeal_01abe1aae831
import Theorems.hex_f2.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_isSheetAt_consOne_39631f9fd924
import Theorems.hex_77.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_affChart_sheet_eventuallyEq_a21e93f23a8c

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
theorem _root_.solution {e : ℕ} (F : (Fin (e + 1) → ℂ) → ((Fin e → ℂ) → Fin (e + 1) → ℂ) → ℝ)
    (y : Fin e → ℂ) (hF : ∀ s, s =ᶠ[𝓝 y] (fun y' => (Fin.cons 1 y' : Fin (e + 1) → ℂ)) →
      F (Fin.cons 1 y) s = F (Fin.cons 1 y) fun y' => Fin.cons 1 y') :
    sheetSum (affChartIdeal e) (tailProj e) F y = F (Fin.cons 1 y) fun y' => Fin.cons 1 y' := by
  unfold sheetSum
  rw [fibre_affChartIdeal, finsum_mem_singleton]
  have hex : ∃ s, IsSheetAt (affChartIdeal e) (tailProj e) (Fin.cons 1 y) s := ⟨_, isSheetAt_consOne y⟩
  rw [dif_pos hex]
  exact hF _ (affChart_sheet_eventuallyEq hex.choose_spec)
end GroundTheory.Heights₂.Heights
