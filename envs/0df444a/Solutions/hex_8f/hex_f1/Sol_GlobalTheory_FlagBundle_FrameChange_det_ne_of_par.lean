-- Prove2me | solution 1 for GlobalTheory.FlagBundle.FrameChange.det_ne_of_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:42:11.927198+00:00
-- url     : https://prove2.me/submissions/f08331ec-2d10-4f5b-bf40-1671317f1fed

import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_0a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagParahoricRelativeCriterion
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_41.hex_ed.Thm_GlobalTheory_FlagBundle_Fr_det_ne
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_c1.hex_76.Thm_ReciprocityTheory_L2DbarEstimates_Y_ExponentialProfileBounds_det_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open CategoryTheory.Limits
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.FrameChange
variable {ι : Type} {m k : ι → ℕ} {K : Type} [Field K]
namespace GlobalTheory.FlagBundle.FrameChange
theorem _root_.solution {O : Subring K} {A B : GlobalTheory.FlagBundle.Mat m K}
    (h : GlobalTheory.FlagBundle.Par k O (A * B⁻¹)) (τ : ι) : (B τ).det ≠ 0 := by
  intro hB
  have := h.det_ne τ
  rw [Pi.mul_apply, Matrix.det_mul, Pi.inv_apply, Matrix.det_nonsing_inv, hB, Ring.inverse_zero, mul_zero] at this
  exact this rfl
end GlobalTheory.FlagBundle.FrameChange
