-- Prove2me | solution 1 for GlobalTheory.FlagHook.prod_factorial_hookRho_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:55:06.384343+00:00
-- url     : https://prove2.me/submissions/e283185a-a5c9-44bf-9f3d-83c6f7f40b1d

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatioStatement
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookQuotientCoefficientBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook
namespace GlobalTheory.FlagHook
theorem _root_.solution (N k r : ℕ) (hr : r < N) :
    (∏ c, (hookRho N k r c).factorial) * (N - 1 - r).factorial =
      (∏ c, (rho N c).factorial) * (N - 1 + (k - r)).factorial := by
  unfold hookRho rho
  rw [Fin.prod_univ_eq_prod_range
      (fun c => (N - 1 - c + (if c = 0 then k - r else if c ≤ r then 1 else 0)).factorial) N,
    Fin.prod_univ_eq_prod_range (fun c => (N - 1 - c).factorial) N]
  obtain ⟨t, ht⟩ : ∃ t, N = (r + 1) + t := ⟨N - (r + 1), by omega⟩
  have e1 : ∀ f : ℕ → ℕ, ∏ c ∈ range N, f c =
      (∏ c ∈ range (r + 1), f c) * ∏ c ∈ range t, f (r + 1 + c) := by
    intro f
    rw [ht, Finset.prod_range_add]
  rw [e1, e1 (fun c => (N - 1 - c).factorial), Finset.prod_range_succ', Finset.prod_range_succ]
  have a1 : ∏ c ∈ range r,
      (N - 1 - (c + 1) + (if c + 1 = 0 then k - r else if c + 1 ≤ r then 1 else 0)).factorial =
      ∏ c ∈ range r, (N - 1 - c).factorial := by
    refine Finset.prod_congr rfl fun c hc => ?_
    have hc' := Finset.mem_range.1 hc
    rw [if_neg (by omega), if_pos (by omega)]
    congr 1
    omega
  have a2 : ∏ c ∈ range t,
      (N - 1 - (r + 1 + c) + (if r + 1 + c = 0 then k - r else if r + 1 + c ≤ r then 1 else 0)).factorial =
      ∏ c ∈ range t, (N - 1 - (r + 1 + c)).factorial := by
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [if_neg (by omega), if_neg (by omega), add_zero]
  rw [a1, a2]
  simp only [if_true, Nat.sub_zero]
  ring
end GlobalTheory.FlagHook
