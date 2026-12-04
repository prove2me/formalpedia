-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThTot.EucT.integrable_gauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:51:39.799478+00:00
-- url     : https://prove2.me/submissions/6c77a324-f676-4314-b5a2-df5b2c100cb2

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_86.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuclideanTotal
import Theorems.hex_85.hex_41.Thm_GlobalTheory_CompanionTheory_ThTot_EucT_exp_bound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.EucT
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
namespace GlobalTheory.CompanionTheory.ThTot.EucT
theorem _root_.solution (lam : Measure Z) [lam.IsAddHaarMeasure] (a b : ℝ) (ha : 0 < a) :
    Integrable (fun z : Z => Real.exp (b * ‖z‖ - a * ‖z‖ ^ 2)) lam := by
  have hn : ((Module.finrank ℝ Z : ℕ) : ℝ) < ((Module.finrank ℝ Z + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  have hi := (integrable_one_add_norm (E := Z) (μ := lam) hn).const_mul
    (((Module.finrank ℝ Z + 1).factorial : ℝ) * Real.exp (1 + (1 + b) ^ 2 / (4 * a)))
  refine hi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact exp_bound a b ha _ _ (norm_nonneg z)
end GlobalTheory.CompanionTheory.ThTot.EucT
