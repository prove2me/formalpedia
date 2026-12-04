-- Prove2me | solution 1 for GlobalTheory.HolRead.Holo.frame_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T03:07:22.383743+00:00
-- url     : https://prove2.me/submissions/7bb607b7-f6a2-4d0e-9bca-8b029f801ee5

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_69.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramSchmidtFlagDomainOrthonormalFramesStatement
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HolRead Filter
open scoped Topology Classical
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.Holo
variable {E : Type} [Field E] {Ψ : Finset (E →+* ℂ)} {r : ℕ}
theorem solution (W : Frame Ψ r) : W = ∑ τ, ∑ a, ∑ b, W τ a b • unitFr τ a b := by
  funext τ' a' b'
  simp only [unitFr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single τ', Finset.sum_eq_single a', Finset.sum_eq_single b']
  · simp
  all_goals first
    | (intro x _ hx; simp [Ne.symm hx])
    | (intro h; exact absurd (Finset.mem_univ _) h)
