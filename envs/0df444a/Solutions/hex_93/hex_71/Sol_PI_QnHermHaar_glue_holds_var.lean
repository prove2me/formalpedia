-- Prove2me | solution 1 for PI.QnHermHaar.glue_holds_var
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:04:32.324536+00:00
-- url     : https://prove2.me/submissions/e223f538-c487-465e-8ab4-c57a7e63d7ce

import Definitions.hex_65.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_RepOnOfEq
import Definitions.hex_0f.hex_74.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_RepresentsTransferOneOne
import Theorems.hex_7a.hex_5a.Thm_PI_QnHermHaar_rep_tL
import Theorems.hex_0f.hex_04.Thm_PI_QnHermHaar_uC_star
import Theorems.hex_f9.hex_88.Thm_PI_QnHermHaar_Gen_pr_of_repOn
import Theorems.hex_8f.hex_30.Thm_PI_QnHermHaar_eyComm
import Theorems.hex_be.hex_56.Thm_PI_QnHermHaar_eybComm
import Theorems.hex_82.hex_76.Thm_PI_QnHermHaar_glRel_A
import Theorems.hex_0b.hex_e1.Thm_PI_QnHermHaar_mem_testSub
import Theorems.hex_e5.hex_4b.Thm_PI_QnHermHaar_starE_A
import Theorems.hex_12.hex_d4.Thm_PI_QnHermHaar_yComm
import Theorems.hex_0d.hex_c4.Thm_PI_QnHermHaar_ybComm
import Theorems.hex_62.hex_0a.Thm_PI_QnHermHaar_ybStar
import Theorems.hex_f1.hex_a6.Thm_PI_QnHermHaar_yybComm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff
noncomputable section
open PI PI.QnHermHaar
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Gen
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {i : Fin (r + 1)} {μ : Measure (Mt k r)}
namespace PI.QnHermHaar
theorem _root_.solution : Glue := by
  intro hAlg hET hEA hMT hTI hYb hXb hHm hEP hGl hYL k r z z' i μ hμ hz hz' f₁ f₂ hs₁ hs₂ hc₁ hc₂ Y a b
  have H : Hyp k r z z' i μ := ⟨hμ, hz, hz', hET, hEA, hMT, hTI, hYb, hXb, hHm, hEP, hGl, hYL⟩
  have hstar := hAlg (A (hI H)) (mdim k r i) (EA H) (YA H) (YbA H) (Hm k r i) (xv k r z' i) (xbv k r z' i)
    (glRel_A H) (hHm k r i).1 (hHm k r i).2 (starE_A H) (yComm H) (ybComm H) (yybComm H) (eyComm H) (eybComm H)
    (ybStar H) (hXb k r z' i hz') (uC k r i Y) a b
  have hT := rep_tL H Y a b
  have hS : RepOn (hI H) (star (tA (EA H) (YA H) (YbA H) (xv k r z' i) (xbv k r z' i) (uC k r i Y) a b))
      (tL k r z z' i (star Y) b a) := by
    rw [hstar, uC_star]
    exact rep_tL H (star Y) b a
  exact pr_of_repOn (hI H) hT hS (mem_testSub.2 ⟨hs₁, hc₁⟩) (mem_testSub.2 ⟨hs₂, hc₂⟩)
end PI.QnHermHaar
