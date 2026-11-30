-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.FFTSteps.CA.mom_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:25:48.533448+00:00
-- url     : https://prove2.me/submissions/b614b430-0cc9-487d-897d-fc9e072a4253

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
import Theorems.hex_d8.hex_77.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_support_subR
import Theorems.hex_21.hex_af.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_expand
import Theorems.hex_42.hex_9a.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_gK_mem
import Theorems.hex_bb.hex_b0.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_integrable_coeff
import Theorems.hex_f0.hex_12.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_muK_univ
import Theorems.hex_83.hex_20.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_mono_eq
import Theorems.hex_a8.hex_ad.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_mom_sum_smul
import Theorems.hex_c6.hex_7e.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_mom_R_subR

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
theorem _root_.solution {c : ℝ} (hc : 0 < c) {R : PX m n}
    (hR : R ∈ Algebra.adjoin ℂ (Set.range fun ij : Fin n × Fin n => (Qp ε ij.1 ij.2 : PX m n))) (P : PX m n) :
    mom c (R * avg ε P) = mom c (R * P) := by
  have e1 : R * avg ε P = ∑ s ∈ D m n P.totalDegree,
      (∫ k, coeff s (subR (gK ε k) P) ∂(Formalism.REAL.muK ε)) • (R * monomial s 1) := by
    unfold avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_eq_C_mul, mono_eq s]; ring
  rw [e1, mom_sum_smul hc]
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ fun s _ => (integrable_coeff ε P s).mul_const _]
  have e2 : ∀ k : Formalism.REAL.KG ε, ∑ s ∈ D m n P.totalDegree, coeff s (subR (gK ε k) P) * mom c (R * monomial s 1) =
      mom c (R * P) := by
    intro k
    rw [← mom_sum_smul hc, ← mom_R_subR ε (gK_mem ε k) hR P]
    congr 1
    conv_rhs => rw [expand (subR (gK ε k) P) P.totalDegree (support_subR _ P)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_eq_C_mul, mono_eq s (coeff s _)]; ring
  simp_rw [e2]
  rw [integral_const]
  simp [Measure.real, muK_univ]
end PositivityTheory.Rg.Sw.FFTSteps.CA
