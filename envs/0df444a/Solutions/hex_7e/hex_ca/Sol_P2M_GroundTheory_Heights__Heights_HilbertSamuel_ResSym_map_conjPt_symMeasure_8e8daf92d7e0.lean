-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_map_conjPt_symMeasure_8e8daf92d7e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:31:38.157822+00:00
-- url     : https://prove2.me/submissions/bc406bfd-0f85-42b9-a2e9-42ad6e0a76bb

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
import Theorems.hex_7b.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_conjPt_conjPt_a5043828b4dc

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
theorem _root_.solution (d : HSMDatum D Ω κ) : (symMeasure d).map conjPt = symMeasure d := by
  have hm := measurable_symPt d
  have hcj : Measurable (conjPt : (Ix κ → ℂ) → Ix κ → ℂ) := continuous_conjPt.measurable
  rw [symMeasure, Measure.map_smul, Measure.map_add _ _ hcj, Measure.map_map hcj hm,
    Measure.map_map hcj (hcj.comp hm)]
  have : conjPt ∘ (conjPt ∘ symPt d) = symPt d := by
    funext y
    exact conjPt_conjPt _
  rw [this, add_comm]
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
