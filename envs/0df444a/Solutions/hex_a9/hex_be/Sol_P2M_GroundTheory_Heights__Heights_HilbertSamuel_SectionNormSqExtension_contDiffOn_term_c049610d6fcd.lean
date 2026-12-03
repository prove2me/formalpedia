-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffOn_term_c049610d6fcd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:44:41.70094+00:00
-- url     : https://prove2.me/submissions/7fbd8d5d-e6b9-434c-a702-69d0b3c3436f

import Mathlib
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Theorems.hex_07.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Nd_pos_75aaaa12f9cb
import Theorems.hex_00.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiff_Nd_7e9fae10b0ee
import Theorems.hex_82.hex_63.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiff_normSq_eval_b0fe4f855d2f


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution (F : MRing ι) (d : K → ℕ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun x => ‖ev F x‖ ^ 2 / Nd d x) (blockNZ ι) :=
  (contDiff_normSq_eval _).contDiffOn.div (contDiff_Nd d).contDiffOn fun _ hx => (Nd_pos d hx).ne'
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
