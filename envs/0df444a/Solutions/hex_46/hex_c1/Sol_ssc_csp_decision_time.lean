-- Prove2me | solution 1 for ssc_csp_decision_time
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:24.303197+00:00
-- url     : https://prove2.me/submissions/c2c88555-795d-478f-a5b9-5e136e61b452

import Theorems.hex_07.hex_34.Thm_ssc_incidence_csp_time
import Theorems.hex_43.hex_a9.Thm_ssc_tm_postprocess
private theorem binaryNonzero (bits : List Bool) :
    bits.any id = true ↔ Ssc.bitsValue bits ≠ 0 := by
  induction bits with
  | nil => simp [Ssc.bitsValue]
  | cons b bits ih =>
    cases b <;> simp [Ssc.bitsValue] at * <;> assumption

theorem solution (A : ℕ) (tensor : Ssc.TensorSolver A) :
    ∃ (q : ℕ) (M : Ssc.Machine q) (c d : ℕ), 0 < c ∧
      ∀ (n p e : ℕ) (I : Ssc.IncidenceCsp n p e), 16 ≤ n → e+1 ≤ A*n → n+p ≤ A*n →
        (∀ v, (Ssc.leftEdges (Ssc.incidenceNetwork I) v).length ≤ 4) →
        (∀ j, (Ssc.rightEdges (Ssc.incidenceNetwork I) j).length ≤ ⌈(n:ℝ)^(9/10:ℝ)⌉₊) →
        let input := Ssc.encodeCsp I
        ∃ t : ℕ, Ssc.HaltsUsing M input
          (fun bits => (bits = [true] ∧ Ssc.CspSat I) ∨ (bits = [false] ∧ ¬ Ssc.CspSat I))
          t ((n+input.length+2)^d + e+2) ∧
          (t:ℝ) ≤ (2:ℝ)^((c:ℝ)*Ssc.cspExponent n) * ((n+input.length+2:ℕ):ℝ)^d + e+6 := by
  obtain ⟨q, raw, c, d, hc, solve⟩ := ssc_incidence_csp_time A tensor
  refine ⟨q+6, Ssc.withZeroTest raw, c, d, hc, ?_⟩
  intro n p e I hn he hp hl hr
  obtain ⟨t, run, bound⟩ := solve n p e I hn he hp hl hr
  obtain ⟨bits, ⟨len, correct⟩, done⟩ := ssc_tm_postprocess raw _ _ t _ run
  refine ⟨t+bits.length+5, ?_, ?_⟩
  · obtain ⟨conf, pos, lo, hi, output, path, halt, atHead, eq, low, high, width, visited⟩ := done
    refine ⟨conf, pos, lo, hi, output, path, halt, atHead, ?_, low, high, ?_, visited⟩
    · subst output
      cases hb : bits.any id with
      | false => exact Or.inr ⟨rfl, fun sat =>
          Bool.noConfusion (hb.symm.trans ((binaryNonzero bits).mpr (correct.mp sat)))⟩
      | true => exact Or.inl ⟨rfl, correct.mpr ((binaryNonzero bits).mp hb)⟩
    · omega
  · rw [len]
    push_cast at bound ⊢
    linarith
