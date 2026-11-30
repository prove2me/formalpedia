-- Prove2me | solution 1 for GlobalTheory.MomCrit.monomial_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:08:10.767825+00:00
-- url     : https://prove2.me/submissions/3ac85e99-8cf7-4aa8-9439-dd2e43927f80

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_eb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMeasureOfBoundedMoments
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_5f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureM
import Theorems.hex_67.hex_88.Thm_GlobalTheory_MomCrit_X_pow_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MomCrit
variable {q : ℕ} [Fact q.Prime] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.MomCrit
theorem _root_.solution {κ : Type} [Fintype κ] (m : κ →₀ ℕ) :
    MvPolynomial.monomial m (1 : ℂ) ∈ Submodule.span ℂ (Set.range (Bp (κ := κ))) := by
  classical
  have hX : ∀ k, ∃ c : ℕ →₀ ℂ, (c.sum fun j a => a • descPochhammer ℂ j) = Polynomial.X ^ k :=
    fun k => (Finsupp.mem_span_range_iff_exists_finsupp).1 (X_pow_mem_span k)
  choose c hc using hX
  have e1 : MvPolynomial.monomial m (1 : ℂ) = ∏ i, ∑ j ∈ (c (m i)).support,
      c (m i) j • Polynomial.aeval (MvPolynomial.X i : MvPolynomial κ ℂ) (descPochhammer ℂ j) := by
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := congrArg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial κ ℂ)) (hc (m i))
    rw [Polynomial.aeval_X_pow, Finsupp.sum, map_sum] at this
    rw [← this]
    simp only [map_smul]
  rw [e1, Finset.prod_univ_sum]
  refine Submodule.sum_mem _ fun p _ => ?_
  have e2 : ∏ i, c (m i) (p i) • Polynomial.aeval (MvPolynomial.X i : MvPolynomial κ ℂ) (descPochhammer ℂ (p i)) =
      (∏ i, c (m i) (p i)) • Bp p := by
    simp_rw [MvPolynomial.smul_eq_C_mul]
    rw [Finset.prod_mul_distrib, ← map_prod, Bp]
  rw [e2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p))
end GlobalTheory.MomCrit
