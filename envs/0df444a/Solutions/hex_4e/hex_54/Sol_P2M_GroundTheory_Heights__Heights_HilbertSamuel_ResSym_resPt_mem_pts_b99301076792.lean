-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_resPt_mem_pts_b99301076792
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:31:04.85194+00:00
-- url     : https://prove2.me/submissions/810c16fc-8eb2-4b0b-a4e1-aa7120e33c3a

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
import Theorems.hex_4b.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_lift_mem_pts_b05642f0c8aa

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
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
theorem _root_.solution (d : HSMDatum D Ω κ) (y : d.R.X) : resPt d y ∈ pts (coordIdeal ℤ d.x) :=
  lift_mem_pts d (d.R.mem_U y)
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
