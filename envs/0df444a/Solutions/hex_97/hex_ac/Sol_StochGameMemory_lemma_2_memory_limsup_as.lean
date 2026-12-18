-- Prove2me | solution 1 for StochGameMemory.lemma_2_memory_limsup_as
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:35:26.240716+00:00
-- url     : https://prove2.me/submissions/6a8cc63c-19ec-4c33-9001-74378a6d2baf

import Mathlib
import Definitions.hex_a9.hex_8b.Def_StochGameMemory_SigmaEML
import Theorems.hex_78.hex_67.Thm_StochGameMemory_lemma_1_memory_tail_bound

open MeasureTheory ProbabilityTheory Finset Filter StochGameMemory

theorem solution
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (hr : ∀ z a b, 0 ≤ Γ.r z a b ∧ Γ.r z a b ≤ 1)
    (ε M : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hM : 2 < M) (lamf : ℝ → ℝ) (hlam : ∀ s, 1 < s → 0 < lamf s ∧ lamf s < 1)
    (hlaw : Γ.Sec4LawIsProb ε M lamf)
    (act : StationaryMemStrategy Z I ℕ) (K : ℝ) (hK : 4 / Real.log (gammaEps ε) ≤ K)
    (τ : P2Strategy Z ℕ I J) (z₁ : Z) :
    ∀ᵐ ω ∂(Γ.sec4Measure ε M lamf act τ z₁),
      limsup (fun n : ℕ => (((maxMem ω n : ℝ) / Real.log n : ℝ) : EReal)) atTop ≤ (K : EReal) := by
  set P := Γ.sec4Measure ε M lamf act τ z₁
  set N0 := ⌈M⌉₊
  let s : ℕ → Set (Play Z ℕ I J) := fun n =>
    if N0 ≤ n then {ω | K * Real.log n ≤ (maxMem ω n : ℝ)} else ∅
  have hs : ∀ n, P (s n) ≤ ENNReal.ofReal (1 / (n : ℝ) ^ 2) := by
    intro n
    by_cases hn : N0 ≤ n
    · simp only [s, if_pos hn]
      have : M ≤ (n : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast hn)
      exact lemma_1_memory_tail_bound Γ hr ε M hε0 hε1 hM lamf hlam hlaw act K hK τ z₁ n this
    · simp [s, if_neg hn]
  have hsum : ∑' n, P (s n) ≠ ⊤ := by
    have hsm : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 (by norm_num)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hω, eventually_ge_atTop (max N0 2)] with n hn hn2
  have hN0 : N0 ≤ n := le_of_max_le_left hn2
  have h2 : 2 ≤ n := le_of_max_le_right hn2
  simp only [s, if_pos hN0, Set.mem_ofPred_eq, not_le] at hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [EReal.coe_le_coe_iff, div_le_iff₀ hlog]
  linarith
