-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.coeff_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:39:43.47095+00:00
-- url     : https://prove2.me/submissions/1adaf6b1-d8fa-43e1-a1c4-09b1d6344946

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
import Theorems.hex_d8.hex_77.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_support_subR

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
theorem _root_.solution (P : PX m n) (t) : coeff t (avg ε P) = ∫ k, coeff t (subR (gK ε k) P) ∂(Formalism.REAL.muK ε) := by
  unfold avg
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases ht : t ∈ D m n P.totalDegree
  · rw [Finset.sum_eq_single t (fun b _ hb => if_neg hb) (fun h => absurd ht h), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (fun h : b = t => ht (h ▸ hb)))]
    have : ∀ k, coeff t (subR (gK ε k) P) = 0 := fun k =>
      notMem_support_iff.1 (fun h => ht (support_subR _ P h))
    simp [this]
end PositivityTheory.Rg.Sw.FFTSteps.CA
