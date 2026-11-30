-- Prove2me | solution 1 for BaseChangeColon.evL_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:13:38.963717+00:00
-- url     : https://prove2.me/submissions/919bd973-a00a-4af7-b8e9-0e8c9577645a

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open BaseChangeColon
noncomputable section
variable {σ σ' G : Type}
namespace BaseChangeColon
theorem _root_.solution (φ : (σ →₀ ℕ) → ℝ) (μ : σ →₀ ℕ) (c : ℝ) :
    evL φ (monomial μ c) = c * φ μ := by
  have hm : monomial μ c = c • (basisMonomials σ ℝ) μ := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [evL, hm, map_smul, Module.Basis.constr_basis, smul_eq_mul]
end BaseChangeColon
