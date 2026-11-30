-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_sum_block_exponents_afe71c34c0c4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:03:21.122289+00:00
-- url     : https://prove2.me/submissions/0bff30bf-3115-43e4-ad7c-66e45213d04d

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_3a.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {m : Coord n →₀ ℕ} {δ : ι → ℕ}
    (h : Finsupp.weight (coordDeg n) m = δ) (k : ι) :
    ∑ i : Fin (n k + 1), m ⟨k, i⟩ = δ k := by
  classical
  have h1 := congrFun h k
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_apply] at h1
  rw [← h1, Fintype.sum_sigma]
  simp only [coordDeg, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
end GroundTheory.Heights₂.Heights
