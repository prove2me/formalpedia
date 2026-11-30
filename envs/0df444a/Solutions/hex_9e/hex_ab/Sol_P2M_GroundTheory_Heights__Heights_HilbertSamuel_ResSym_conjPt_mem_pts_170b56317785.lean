-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_conjPt_mem_pts_170b56317785
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:47:26.039463+00:00
-- url     : https://prove2.me/submissions/90204ad1-72fd-44d5-a06d-748b60e65a58

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
import Theorems.hex_7c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_conjPt_ne_zero_ed7464b45544
import Theorems.hex_ce.hex_6b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_eval_conjPt_map_int_51102b2feae3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M
open scoped ENNReal
noncomputable section
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J]
variable {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
theorem _root_.solution {x : J → Ω} {z : J → ℂ} (hz : z ∈ pts (coordIdeal ℤ x)) :
    conjPt z ∈ pts (coordIdeal ℤ x) :=
  ⟨conjPt_ne_zero hz.1, fun f hf => by rw [eval_conjPt_map_int, hz.2 f hf, map_zero]⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
