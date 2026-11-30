-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.eval_pt_var
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:54:17.921512+00:00
-- url     : https://prove2.me/submissions/f2520ca2-c2f9-457c-ab22-b4d62dba7ee6

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Theorems.hex_40.hex_06.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_subR_X_false
import Theorems.hex_72.hex_72.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_subR_X_true

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution (u : Matrix (Fin m) (Fin m) ℂ) (x : Fin m → Fin n → ℂ) (k : Fin m × Fin n × Bool) :
    eval (pt x) (subR u (X k)) = pt (act u x) k := by
  rcases k with ⟨a, i, _ | _⟩
  · rw [subR_X_false]; simp [pt, act]
  · rw [subR_X_true]; simp [pt, act, star_sum]
end PositivityTheory.Rg.Sw.FFTSteps.CA
