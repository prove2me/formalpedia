-- Prove2me | solution 1 for GlobalTheory.CovTop.VolUp.LowBall.exists_exp_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:04:45.386948+00:00
-- url     : https://prove2.me/submissions/5d6dcf7d-6e4e-40c9-a93d-de6b14dce615

import Mathlib
import Definitions.hex_cd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermMMulTranspose
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_83.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianLieMeasureFrameBoxGeStatement
import Definitions.hex_55.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieHaarLeTwoMulTangentNormalizedHaarStatement
import Definitions.hex_24.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarFrameBallLowerBound
import Theorems.hex_1b.hex_a5.Thm_GlobalTheory_CovTop_VolUp_LowBall_exists_exp_bound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.VolUp GlobalTheory.CovTop.VolUp.LowBall
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CovTop.VolUp.LowBall
theorem _root_.solution (n : Type) [Fintype n] [DecidableEq n] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (ε : ℝ) (Y : Matrix n n ℂ), 0 < ε → ε < δ → (∀ a b, ‖Y a b‖ < ε / 2) →
      ∀ a b, ‖(NormedSpace.exp Y - 1) a b‖ < ε := by
  obtain ⟨δ, hδ, h⟩ := exists_exp_bound n
  refine ⟨δ, hδ, fun ε Y hε hεδ hY a b => ?_⟩
  have hYn : ‖Y‖ < ε / 2 := (Matrix.norm_lt_iff (by positivity)).2 hY
  calc ‖(NormedSpace.exp Y - 1) a b‖ ≤ ‖NormedSpace.exp Y - 1‖ := Matrix.norm_entry_le_entrywise_sup_norm _
    _ ≤ 2 * ‖Y‖ := h Y (by linarith)
    _ < ε := by linarith
end GlobalTheory.CovTop.VolUp.LowBall
