-- Prove2me | solution 1 for PPADSIS.SubexpSIS.corollary_7_9_rat
-- status  : ACCEPTED   (prove)
-- author  : @arka
-- created : 2026-12-02T20:52:27.484315+00:00
-- url     : https://prove2.me/submissions/ca863fc2-76a0-4f34-9c8c-98ef65c0e5be

import Mathlib
import Theorems.hex_9c.hex_c6.Thm_PPADSIS_SubexpSIS_corollary_4_8_flag
import Theorems.hex_ab.hex_ef.Thm_PPADSIS_SubexpSIS_corollary_6_16_rat_pos
import Theorems.hex_02.hex_4c.Thm_PPADSIS_SubexpSIS_lemma_7_8_rat

namespace PPADSIS.SubexpSIS.Cor79
open PPADSIS.SubexpSIS

theorem coinAvg_le_one (N : ℕ) (f : (Fin N → Bool) → ℝ) (h : ∀ c, f c ≤ 1) : coinAvg N f ≤ 1 := by
  unfold coinAvg
  rw [div_le_one (by positivity)]
  calc ∑ c, f c ≤ ∑ _c : Fin N → Bool, (1 : ℝ) := Finset.sum_le_sum (fun c _ => h c)
    _ = 2 ^ N := by simp [Finset.card_univ, Fintype.card_fun]

open Classical in
theorem prob_term_le_one (B : ProbCircuit) (x : List Bool) (E : List Bool → Prop) (c : Fin B.coins → Bool) :
    (match B.out x c with | some y => if E y then (1 : ℝ) else 0 | none => 0) ≤ 1 := by
  split
  · split_ifs <;> norm_num
  · norm_num

theorem prob_le_one (B : ProbCircuit) (x : List Bool) (E : List Bool → Prop) : B.prob x E ≤ 1 :=
  coinAvg_le_one _ _ (prob_term_le_one B x E)

/-- Dropping the first output wire. -/
def stripA (A : Adversary) : Adversary := fun lam ℓ =>
  ⟨⟨(A lam ℓ).circ.nIn, (A lam ℓ).circ.gates, (A lam ℓ).circ.outs.tail⟩, (A lam ℓ).coins⟩

theorem stripA_poly (A : Adversary) (hA : A.PolySize) : (stripA A).PolySize := by
  obtain ⟨c, hc⟩ := hA
  refine ⟨c, fun lam ℓ => ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hc lam ℓ
  exact ⟨⟨h1, fun o ho => h2 o (List.mem_of_mem_tail ho), h3.sublist (List.tail_sublist _)⟩, h4⟩

open Classical in
theorem stripA_prob (A : Adversary) (lam : ℕ) (x F : List Bool) :
    A.prob lam x (fun y => y = true :: F) ≤ (stripA A).prob lam x (fun y => y = F) := by
  unfold Adversary.prob ProbCircuit.prob coinAvg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum; intro c _
  have ev : (Circuit.eval ⟨(A lam x.length).circ.nIn, (A lam x.length).circ.gates, (A lam x.length).circ.outs.tail⟩
      (x ++ List.ofFn c)) = ((A lam x.length).circ.eval (x ++ List.ofFn c)).tail := by
    simp only [Circuit.eval, List.map_tail]
  by_cases h : (A lam x.length).circ.nIn = x.length + (A lam x.length).coins
  · have e1 : (A lam x.length).out x c = some ((A lam x.length).circ.eval (x ++ List.ofFn c)) := by
      simp [ProbCircuit.out, h]
    have e2 : (stripA A lam x.length).out x c = some (((A lam x.length).circ.eval (x ++ List.ofFn c)).tail) := by
      unfold ProbCircuit.out; exact (if_pos h).trans (congrArg some ev)
    rw [e1, e2]
    by_cases hy : (A lam x.length).circ.eval (x ++ List.ofFn c) = true :: F
    · simp [hy]
    · simp only [if_neg hy]; split_ifs <;> norm_num
  · have e1 : (A lam x.length).out x c = none := by simp [ProbCircuit.out, h]
    have e2 : (stripA A lam x.length).out x c = none := by
      unfold ProbCircuit.out; exact if_neg h
    rw [e1, e2]

/-- Corollary 7.9 from the three milestones. -/
theorem corollary_7_9_check (e ν : ℚ) (he₀ : 0 < e) (he₁ : e < 5 / 9) (hν₀ : 4 * e / 5 < ν)
    (hν₁ : ν < 1 - e) (h77 : Assumption77 (e : ℝ) (ν : ℝ)) :
    ∃ D : CoinAlg unary, IsHardEOML D := by
  obtain ⟨U, hU, hH, hUniq⟩ := corollary_6_16_rat_pos e ν he₀ he₁ hν₀ hν₁ h77
  obtain ⟨hS, hE, hT, hHard⟩ := lemma_7_8_rat e ν he₀ he₁ hν₀ hν₁
  refine corollary_4_8_flag U hU _ ⟨hS, hE, hT⟩ (fun A hA _ => ?_) hUniq
  obtain ⟨δ, hδ, hb⟩ := hHard h77 (stripA A) (stripA_poly A hA)
  refine ⟨fun lam => if lam = 0 then 1 else δ lam, ⟨fun lam => ?_, ?_⟩, fun lam => ?_⟩
  · change 0 ≤ (if lam = 0 then 1 else δ lam)
    split_ifs
    · norm_num
    · exact hδ.1 lam
  · intro c hc
    obtain ⟨l, hl⟩ := hδ.2 c hc
    refine ⟨max l 1, fun n hn => ?_⟩
    change (if n = 0 then 1 else δ n) ≤ _
    rw [if_neg (by omega)]
    exact hl n (by omega)
  · change _ ≤ (if lam = 0 then 1 else δ lam)
    by_cases hz : lam = 0
    · rw [if_pos hz]
      exact coinAvg_le_one _ _ (fun _ => prob_le_one _ _ _)
    · rw [if_neg hz, hH, max_eq_left (by omega : 1 ≤ lam)]
      refine le_trans ?_ (hb lam)
      unfold coinAvg
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum (fun c _ => stripA_prob A lam _ _)

end PPADSIS.SubexpSIS.Cor79

open PPADSIS.SubexpSIS in
theorem solution (e ν : ℚ) (he₀ : 0 < e) (he₁ : e < 5 / 9) (hν₀ : 4 * e / 5 < ν)
    (hν₁ : ν < 1 - e) (h77 : Assumption77 (e : ℝ) (ν : ℝ)) :
    ∃ D : CoinAlg unary, IsHardEOML D :=
  Cor79.corollary_7_9_check e ν he₀ he₁ hν₀ hν₁ h77
