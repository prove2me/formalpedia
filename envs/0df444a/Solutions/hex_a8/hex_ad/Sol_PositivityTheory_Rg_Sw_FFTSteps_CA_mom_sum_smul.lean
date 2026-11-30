-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.mom_sum_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:37:07.515136+00:00
-- url     : https://prove2.me/submissions/213ddf88-cd21-4a02-9aae-3089160a652f

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
import Theorems.hex_60.hex_e2.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_evX_eq
import Theorems.hex_fa.hex_6e.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_integrable_evX_gs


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
variable (ε : Fin m → Bool)
namespace PositivityTheory.Rg.Sw.FFTSteps.CA
theorem _root_.solution {c : ℝ} (hc : 0 < c) (S : Finset ((Fin m × Fin n × Bool) →₀ ℕ)) (a : _ → ℂ)
    (M : ((Fin m × Fin n × Bool) →₀ ℕ) → PX m n) :
    mom c (∑ s ∈ S, a s • M s) = ∑ s ∈ S, a s * mom c (M s) := by
  unfold mom
  have e : ∀ x, evX (∑ s ∈ S, a s • M s) x * gs c x = ∑ s ∈ S, a s * (evX (M s) x * gs c x) := by
    intro x
    simp only [evX_eq, map_sum, smul_eq_C_mul, map_mul, eval_C, Finset.sum_mul, mul_assoc]
  simp_rw [e]
  rw [integral_finsetSum _ fun s _ => (integrable_evX_gs hc (M s)).const_mul (a s)]
  simp_rw [integral_const_mul]
end PositivityTheory.Rg.Sw.FFTSteps.CA
