-- Prove2me | solution 1 for WinLoseMinimax.theorem_3_1_step_3
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T17:56:45.091754+00:00
-- url     : https://prove2.me/submissions/13fec4c7-946d-4d4c-a423-e5f50692a8db

import Definitions.hex_64.hex_14.Def_WinLoseMinimax_Families
import Definitions.hex_77.hex_dd.Def_WinLoseMinimax_Game
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas


open scoped ENNReal
open Filter
open scoped Topology
namespace WinLoseMinimax

universe u v

/-- **Proof of Theorem 3.1, Step 3: `inf sup ≤ v`.** Holzman, arXiv:2310.19314v1, proof of
Theorem 3.1, Step 3, p.12: `inf_{q ∈ ∆(T)} sup_{p ∈ ∆(S)} π_mix(p, q) ≤ v`, where `v` is the limit
of the values `vₙ` of the truncated games `Gₙ` from Step 2.

**Formalization Note.** The data of Step 2 are hypotheses: an enumeration `e : ℕ ≃ T`, values
`v n` of the truncated games `trunc π e n` for `n ≥ 1` (with optimal strategies, `HasValue`), and
their limit `w`. "Countable game" means countably infinite `S` and `T`. The LNG-freeness standing
in the proof of Theorem 3.1 is not assumed: this step does not use it (it is also the second part
of Step 3 of the proof of Theorem 2.2, p.7). -/
theorem _root_.solution {S : Type u} {T : Type v} [Countable S] [Infinite S]
    (π : S → T → Bool) (e : ℕ ≃ T) (v : ℕ → ℝ≥0∞)
    (hv : ∀ n : ℕ, 1 ≤ n → HasValue (trunc π e n) (v n))
    (w : ℝ≥0∞) (hlim : Tendsto v atTop (𝓝 w)) :
    (⨅ q : PMF T, ⨆ p : PMF S, payoff π p q) ≤ w := by
  classical
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  obtain ⟨q,hq⟩ := (hv n hn).2
  let up : truncSet e n → T := Subtype.val
  refine (iInf_le _ (q.map up)).trans (iSup_le fun p => ?_)
  have heq : payoff π p (q.map up) = payoff (trunc π e n) p q := by
    unfold payoff
    refine tsum_congr fun s => ?_
    calc
      (∑' t : T, p s * (q.map up) t * (if π s t then 1 else 0)) =
          ∑' t : T, ∑' r : truncSet e n, p s * (if t = up r then q r else 0) *
            (if π s t then 1 else 0) := by
        refine tsum_congr fun t => ?_
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, PMF.map_apply]
      _ = _ := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun r => ?_
        have h (t : T) : (if π s t then if t = up r then p s * q r else 0 else 0) =
          if t = up r then p s * q r * (if π s (up r) then 1 else 0) else 0 := by
          by_cases ht : t = up r
          · subst t
            cases π s (up r) <;> simp
          · simp [ht]
        simp only [mul_ite,ite_mul,mul_one,mul_zero,zero_mul]
        simp only [h, trunc,up,mul_ite,mul_one,mul_zero]
        exact tsum_ite_eq _ _
  rw [heq]
  exact hq p


end WinLoseMinimax
