-- Prove2me | solution 1 for PI.HwFix.UnitaryGroupMassFormula.sc_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:01:46.198662+00:00
-- url     : https://prove2.me/submissions/2f59a26e-5463-4b53-b007-9a6a53148e9f

import Mathlib
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
variable {σ : Type*} {K : Type*} [Field K]
namespace PI.HwFix.UnitaryGroupMassFormula
theorem _root_.solution (w : σ → ℕ) (c : K) (m : σ →₀ ℕ) (a : K) :
    sc w c (monomial m a) = monomial m (c ^ Finsupp.weight w m * a) := by
  classical
  rw [sc, aeval_monomial]
  simp only [mul_pow, Finsupp.prod_mul]
  have h1 : (m.prod fun v k => (C (c ^ w v) : MvPolynomial σ K) ^ k) = C (c ^ Finsupp.weight w m) := by
    simp only [← C_pow, ← map_finsuppProd]
    congr 1
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [monomial_eq, algebraMap_eq, C_mul, h1]
  ring
end PI.HwFix.UnitaryGroupMassFormula
