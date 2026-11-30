-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.damped
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:49.963298+00:00
-- url     : https://prove2.me/submissions/2d0c187e-f3fc-45b0-8af8-78911e4e00e3

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_6b.hex_18.Thm_GlobalTheory_Chamber_DampedCone_sum_vec_gen_pos
import Theorems.hex_13.hex_41.Thm_GlobalTheory_Chamber_DampedCone_term

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
variable {P S R : Finset (SV k)}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution (k : ℕ) (P R : Finset (SV k)) (Y : A0 k) (h : IsPar P) (_hR : R ⊆ P) : ∃ m : A0 k, ∀ t : ℝ, 0 < t →
    ∀ l : A0 k, Integrable (fun H : aMQ (aP P) R => eLC l (t • m) H * gamP P R Y H) ∧
    ∫ H : aMQ (aP P) R, eLC l (t • m) H * gamP P R Y H = ∑ S ∈ between P R, (-1) ^ (P \ S).card *
      epsOfC (P \ S) (wt S) l (t • m) * epsOfC (S \ R) (rt S) l (t • m) * eLC l (t • m) (pr S Y - pr R Y) := by
  refine ⟨∑ v ∈ P, vec v, fun t ht l => ?_⟩
  have hb : ∀ S ∈ between P R, S ⊆ P ∧ R ⊆ S := fun S hS => by simpa [between] using hS
  have T := fun S hS => term h (hb S hS).1 (hb S hS).2 Y l (t • ∑ v ∈ P, vec v) fun i => by
    rw [real_inner_smul_left]
    exact mul_pos ht (sum_vec_gen_pos h (hb S hS).1 i)
  simp only [gamP, Complex.ofReal_sum, mul_sum]
  refine ⟨integrable_finset_sum _ fun S hS => (T S hS).1, ?_⟩
  rw [integral_finset_sum _ fun S hS => (T S hS).1]
  exact sum_congr rfl fun S hS => (T S hS).2
end GlobalTheory.Chamber.DampedCone
