-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_eval_eq_zero_of_block_zero_e9c3ec5057a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:17:44.423138+00:00
-- url     : https://prove2.me/submissions/d92c8df0-8c01-4fb9-8383-f8193b21e8b3

import Mathlib
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_a9.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntNumOffBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial Filter GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type*} [DecidableEq K] {ι : K → Type*}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution {m : K → ℕ} (hm : ∀ k, 1 ≤ m k) {f : MvPolynomial (Σ k, ι k) ℂ}
    (hf : IsWeightedHomogeneous (blockWeight ι) f m) {x : (Σ k, ι k) → ℂ} {k : K}
    (hx : ∀ i, x ⟨k, i⟩ = 0) : eval x f = 0 := by
  classical
  rw [MvPolynomial.eval_eq]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hw := hf (MvPolynomial.mem_support_iff.mp hd)
  obtain ⟨v, hv, hvk⟩ : ∃ v ∈ d.support, v.1 = k := by
    by_contra hno
    push Not at hno
    have h0 : (Finsupp.weight (blockWeight ι) d) k = 0 := by
      rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun v hv => ?_
      simp [blockWeight, hno v hv]
    have := hm k
    rw [hw] at h0
    omega
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hv ?_)
  obtain ⟨k', i⟩ := v
  subst hvk
  rw [hx i]
  exact zero_pow (Finsupp.mem_support_iff.mp hv)
end GroundTheory.Heights₂.Heights.HilbertSamuel
