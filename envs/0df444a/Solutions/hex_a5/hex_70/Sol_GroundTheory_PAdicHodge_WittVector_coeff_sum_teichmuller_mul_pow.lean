-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittVector.coeff_sum_teichmuller_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T00:18:16.690463+00:00
-- url     : https://prove2.me/submissions/66dd097e-283b-4339-9509-54358c8b5556

import Mathlib
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
import Definitions.hex_7c.hex_cf.Def_GroundTheory_PAdicHodge_KerFontaineThetaCompFrobeniusEquivSymmPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open WittVector
variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]
variable [CharP R p]
namespace GroundTheory.PAdicHodge
namespace WittVector
theorem _root_.solution (a : ℕ → R) (n j : ℕ) :
    (∑ i ∈ Finset.Iic n, teichmuller p (a i) * (p : WittVector p R) ^ i).coeff j =
      if j ≤ n then a j ^ p ^ j else 0 := by
  rw [WittVector.sum_coeff_eq_coeff_sum]
  · split_ifs with hj
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_Iic.2 hj) fun i _ hij =>
        teichmuller_mul_pow_coeff_of_ne _ (Ne.symm hij), teichmuller_mul_pow_coeff]
    · refine Finset.sum_eq_zero fun i hi => teichmuller_mul_pow_coeff_of_ne _ ?_
      rintro rfl
      exact hj (Finset.mem_Iic.1 hi)
  · refine fun m => ⟨fun ⟨i, _, hi⟩ ⟨k, _, hk⟩ => ?_⟩
    ext
    dsimp only [ne_eq, Set.mem_ofPred_eq] at hi hk ⊢
    rw [← Not.imp_symm (teichmuller_mul_pow_coeff_of_ne _) hi]
    exact Not.imp_symm (teichmuller_mul_pow_coeff_of_ne _) hk
end WittVector
end GroundTheory.PAdicHodge
