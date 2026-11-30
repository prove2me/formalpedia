-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:44:50.738811+00:00
-- url     : https://prove2.me/submissions/de9a5d95-28bc-4d41-a729-d35fc72643d6

import Theorems.hex_fc.hex_aa.Thm_STOC2027BoolCSP_Approximation_lemma_7_1_G0_props
import Theorems.hex_f5.hex_8b.Thm_STOC2027BoolCSP_Approximation_lemma_7_1_G0_machine

open STOC2027BoolCSP.Approximation

theorem solution (k : ℕ) (hk : 5 ≤ k) :
    ∃ (Mach : CoinMachine) (P : Polynomial ℕ), ∀ C : ConjInstance k,
      ∃ G₀ : Matrix (Idx C.n C.M) (Idx C.n C.M) ℚ,
        Mach.HaltsWithin C.code [] (P.eval (1 + C.code.length)) (gramCode G₀) ∧
        (∀ i j, (ratCode (G₀ i j)).length ≤ P.eval (1 + C.code.length)) ∧
        C.Feasible (ratToReal G₀) ∧
        (ratToReal G₀ - ((1 : ℝ) / (2 * C.M + 4 * (k + 1))) • (1 : Matrix _ _ ℝ)).PosSemidef ∧
        (∀ E : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ, C.InAffine (ratToReal G₀ + E) →
          frobNorm E ≤ ((1 : ℝ) / (2 * C.M + 4 * (k + 1))) / 2 → C.Feasible (ratToReal G₀ + E)) ∧
        (∀ G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ, C.Feasible G →
          frobNorm (G - ratToReal G₀) ≤ 2 * ((C.n : ℝ) + 1 + C.M)) := by
  obtain ⟨⟨c, hc⟩, hprops⟩ := lemma_7_1_G0_props k hk
  obtain ⟨Mach, P, hM⟩ := lemma_7_1_G0_machine k hk
  refine ⟨Mach, P + Polynomial.C c, fun C => ⟨G0mat C, ?_, ?_, (hprops C).1, (hprops C).2.1,
    (hprops C).2.2.1, (hprops C).2.2.2⟩⟩
  · obtain ⟨s, cf, hs, h1, h2, h3⟩ := hM C
    refine ⟨s, cf, ?_, h1, h2, h3⟩
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    omega
  · intro i j
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    have := hc C i j
    omega
