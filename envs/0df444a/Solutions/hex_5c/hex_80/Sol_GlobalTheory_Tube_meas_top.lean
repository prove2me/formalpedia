-- Prove2me | solution 1 for GlobalTheory.Tube.meas_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:01:03.722718+00:00
-- url     : https://prove2.me/submissions/3bcbe613-f6c8-426e-bddd-98a1286fae94

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KapMulLast
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_Tube_comp
import Theorems.hex_3f.hex_5e.Thm_GlobalTheory_Tube_meas_bet
import Theorems.hex_ce.hex_fe.Thm_GlobalTheory_Tube_meas_sec
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.Tube
variable {k : ℕ} {η : ℝ}
namespace GlobalTheory.Tube
theorem _root_.solution : Measurable fun g : PI.MtM (k + 1) => (Matrix.of.symm (top η (Matrix.of g)) : PI.MtM k) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  show Measurable fun g : PI.MtM (k + 1) => ∑ l, g i.castSucc l * sec η (-bet (Matrix.of g)) l j.castSucc
  refine Finset.measurable_sum _ fun l _ => Measurable.mul (by fun_prop) ?_
  exact (meas_sec l j.castSucc).comp (measurable_pi_lambda _ fun a => (meas_bet a).neg)
end GlobalTheory.Tube
