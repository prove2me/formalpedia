-- Prove2me | solution 1 for GlobalTheory.SgInf.ProjLine.inner_rankOneInnerOperator_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:21:26.62468+00:00
-- url     : https://prove2.me/submissions/7b0fc20e-6faf-4433-8cc3-b7230cbef69b

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_a3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalStandardSideStatement
import Definitions.hex_87.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormIdentityBesselCoefficientQuotientStatement
import Definitions.hex_c0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariantStatement
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelProjectorOnLine
import Theorems.hex_0d.hex_df.Thm_GlobalTheory_SgInf_ProjLine_rankOneInnerOperator_self_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.ProjLine
namespace GlobalTheory.SgInf.ProjLine
theorem _root_.solution {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] (x : Wp) :
    ⟪x, rk1 x x x⟫_ℂ = (((‖x‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  rw [rankOneInnerOperator_self_apply, inner_smul_right, inner_self_eq_norm_sq_to_K]
  have e : ((‖x‖ : ℝ) : ℂ) = (RCLike.ofReal ‖x‖ : ℂ) := rfl
  push_cast
  rw [← e]; ring
end GlobalTheory.SgInf.ProjLine
