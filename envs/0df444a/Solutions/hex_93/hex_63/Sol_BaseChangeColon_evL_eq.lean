-- Prove2me | solution 1 for BaseChangeColon.evL_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:31:28.207805+00:00
-- url     : https://prove2.me/submissions/045ccf31-5f8e-4e2f-ba89-0c4b3629ce77

import Mathlib
import Definitions.hex_27.hex_49.Def_Development_WeilBound_CoreStatements_IdealCycleValues_ProdMapToMultiset
import Theorems.hex_55.hex_f2.Thm_BaseChangeColon_evL_monomial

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
theorem _root_.solution (φ : (σ →₀ ℕ) → ℝ) (H : MvPolynomial σ ℝ) :
    ∑ μ ∈ H.support, H.coeff μ * φ μ = evL φ H := by
  conv_rhs => rw [H.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun μ _ => (evL_monomial φ μ _).symm)
end BaseChangeColon
