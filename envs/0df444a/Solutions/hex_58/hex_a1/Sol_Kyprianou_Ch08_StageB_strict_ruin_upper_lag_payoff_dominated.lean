-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strict_ruin_upper_lag_payoff_dominated
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:54:04.294794+00:00
-- url     : https://prove2.me/submissions/32d3a539-7de8-48ec-bf0d-f8fa9c0e21ad

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal Topology

private theorem lower_value_at_approximating_hit (U V : ℝ≥0 → ℝ)
    (hUV : ∀ t, U t ≤ V t) (t : ℝ≥0)
    (ht : tauMinus (fun s (_ : Unit) => V s) 0 () = (t : WithTop ℝ≥0))
    (hU : ContinuousWithinAt U (Ici t) t) : U t ≤ 0 := by
  let A : Set ℝ≥0 := {s | 0 < s ∧ V s < 0}
  let τ := tauMinus (fun s (_ : Unit) => V s) 0 ()
  have hre : τ = ⨅ r ∈ A, (r : WithTop ℝ≥0) := by
    apply le_antisymm
    · refine le_iInf fun r => le_iInf fun hr => sInf_le ?_
      exact ⟨r, hr.1, rfl, hr.2⟩
    · refine le_sInf ?_
      rintro _ ⟨r, hr, rfl, hv⟩
      exact iInf_le_of_le r (iInf_le _ (show r ∈ A from ⟨hr, hv⟩))
  have hn : A.Nonempty := by
    have hh : (⨅ r ∈ A, (r : WithTop ℝ≥0)) < ⊤ := by
      rw [← hre]
      change tauMinus (fun s (_ : Unit) => V s) 0 () < ⊤
      rw [ht]
      exact WithTop.coe_lt_top t
    obtain ⟨s, hs⟩ := iInf_lt_iff.mp hh
    obtain ⟨hs', _⟩ := iInf_lt_iff.mp hs
    exact ⟨s, hs'⟩
  have hbd : BddBelow A := ⟨0, fun s _ => zero_le⟩
  have hI : sInf A = t := WithTop.coe_injective ((WithTop.coe_sInf hn hbd).trans (hre.symm.trans ht))
  have hd : A ⊆ Ici t := by rw [← hI]; exact fun s hs => csInf_le hbd hs
  have hcl : t ∈ closure A := by rw [← hI]; exact csInf_mem_closure hn hbd
  have hh := (hU.mono hd).mem_closure hcl (t := Iic 0) (fun s hs => (hUV s).trans hs.2.le)
  simpa only [isClosed_Iic.closure_eq, mem_Iic] using hh

theorem solution (U : ℝ≥0 → ℝ) (V : ℕ → ℝ≥0 → ℝ)
    (q θ a : ℝ) (hq : 0 ≤ q) (ha : 0 ≤ a) (hU0 : 0 ≤ U 0)
    (hL : ∀ n t, U t ≤ V n t) (hU : ∀ n t, V n t ≤ U t + 1)
    (hNest : ∀ n t, V n t ≤ V 0 t)
    (hrc : ∀ t, ContinuousWithinAt U (Ici t) t) :
    let σ : ℕ → ℝ≥0∞ := fun n => tauMinus (fun t (_ : Unit) => V n t) 0 ()
    let payoff := fun (d : ℝ) (n : ℕ) => if σ n = ⊤ then 0 else
      Real.exp (-d * ((σ n).toNNReal : ℝ) - θ * (a - V n (σ n).toNNReal))
    ∀ n, |payoff q n| ≤ Real.exp (|θ| * (a + 1)) + Real.exp |θ| * payoff 0 0 := by
  intro σ payoff n
  have hpos (d : ℝ) (j : ℕ) : 0 ≤ payoff d j := by
    unfold payoff
    split <;> positivity
  rw [abs_of_nonneg (hpos q n)]
  have hC : 0 ≤ Real.exp |θ| * payoff 0 0 := mul_nonneg (Real.exp_pos _).le (hpos 0 0)
  by_cases hn : σ n = ⊤
  · rw [show payoff q n = 0 from if_pos hn]
    exact add_nonneg (Real.exp_pos _).le hC
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hn
  have ht' : (t : ℝ≥0∞) = σ n := ht
  have hpay : payoff q n = Real.exp (-q * (t : ℝ) - θ * (a - V n t)) := by
    simp only [payoff, ← ht', ENNReal.coe_ne_top, if_false, ENNReal.toNNReal_coe]
  rw [hpay]
  have hdisc : 0 ≤ q * (t : ℝ) := mul_nonneg hq t.coe_nonneg
  have horder : σ n ≤ σ 0 := by
    refine le_sInf ?_
    rintro _ ⟨s, hs, rfl, hs0⟩
    exact sInf_le ⟨s, hs, rfl, (hNest n s).trans_lt hs0⟩
  by_cases hθ : 0 ≤ θ
  · have hUt : U t ≤ 0 :=
      lower_value_at_approximating_hit U (V n) (hL n) t ht.symm (hrc t)
    have hVt : V n t ≤ 1 := by linarith [hU n t]
    have hmult : θ * (V n t) ≤ θ * 1 := mul_le_mul_of_nonneg_left hVt hθ
    have hθa : 0 ≤ θ * a := mul_nonneg hθ ha
    apply le_trans ?_ (le_add_of_nonneg_right hC)
    apply Real.exp_le_exp.mpr
    rw [abs_of_nonneg hθ]
    linarith
  · have hnegθ : 0 ≤ -θ := by linarith
    rcases lt_or_eq_of_le horder with hlt | heq
    · have hV0 : 0 ≤ V 0 t := by
        rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with ht0 | ht0
        · rw [← ht0]; exact hU0.trans (hL _ _)
        · by_contra! hn0
          have hc : σ 0 ≤ (t : ℝ≥0∞) := sInf_le ⟨t, ht0, rfl, hn0⟩
          rw [ht'] at hc
          exact hlt.not_ge hc
      have hv : -1 ≤ V n t := by linarith [hU 0 t, hL n t]
      have hbound := mul_le_mul_of_nonneg_left (show a - V n t ≤ a + 1 by linarith) hnegθ
      apply le_trans ?_ (le_add_of_nonneg_right hC)
      apply Real.exp_le_exp.mpr
      rw [abs_of_neg (lt_of_not_ge hθ)]
      linarith
    · have htc : (t : ℝ≥0∞) = σ 0 := ht'.trans heq
      have hpay0 : payoff 0 0 = Real.exp (-θ * (a - V 0 t)) := by
        simp only [payoff, ← htc, ENNReal.coe_ne_top, if_false, ENNReal.toNNReal_coe,
          neg_zero, zero_mul, zero_sub, neg_mul]
      have hv : a - V n t ≤ a - V 0 t + 1 := by linarith [hU 0 t, hL n t]
      have hbound := mul_le_mul_of_nonneg_left hv hnegθ
      apply le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
      rw [hpay0, ← Real.exp_add, abs_of_neg (lt_of_not_ge hθ)]
      exact Real.exp_le_exp.mpr (by linarith)
