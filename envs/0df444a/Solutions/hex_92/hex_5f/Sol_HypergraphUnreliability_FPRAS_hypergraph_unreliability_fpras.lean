-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.hypergraph_unreliability_fpras
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:47:07.289903+00:00
-- url     : https://prove2.me/submissions/30343300-caba-43b3-bd0d-333f24c44b85

import Mathlib
import Definitions.hex_4f.hex_26.Def_HypergraphUnreliability_FPRAS_Instance
import Definitions.hex_91.hex_d9.Def_HypergraphUnreliability_FPRAS_DiscreteSampler
import Theorems.hex_2c.hex_e8.Thm_HypergraphUnreliability_FPRAS_Discrete_output_guarantee
import Theorems.hex_e1.hex_ef.Thm_HypergraphUnreliability_FPRAS_Discrete_implementation_cost

open scoped BigOperators Classical
open HypergraphUnreliability.FPRAS LabeledHypergraph

theorem solution :
    ∃ (M : CoinMachine) (P : Polynomial ℕ), ∀ x : RawInstance, x.Valid →
      ∀ T : ℕ, P.eval x.resourceSize < T →
        (∀ ω : Fin T → Bool, ∃ û : Frac, 0 < û.den ∧ 0 ≤ û.val ∧ û.val ≤ 1 ∧
          M.RunsWithin x.encode (tapeList ω) (P.eval x.resourceSize) (fracCode û)) ∧
        1 - ((x.δ.val : ℚ) : ℝ) ≤ fairProb T (fun ω =>
          ∃ û : Frac, 0 < û.den ∧
            M.RunsWithin x.encode (tapeList ω) (P.eval x.resourceSize) (fracCode û) ∧
            |((û.val : ℚ) : ℝ) - x.target| ≤ ((x.ε.val : ℚ) : ℝ) * x.target) := by
  obtain ⟨M, P, hMP⟩ := Discrete.implementation_cost
  refine ⟨M, P, fun x hx T hT => ?_⟩
  obtain ⟨hbits, hrun⟩ := hMP x hx
  have hg := Discrete.output_guarantee x hx T (hbits.trans hT.le)
  refine ⟨fun ω => ?_, ?_⟩
  · obtain ⟨û, hden, hval, hR⟩ := hrun T hT ω
    exact ⟨û, hden, hval ▸ (hg.1 _).1, hval ▸ (hg.1 _).2, hR⟩
  · refine hg.2.trans ?_
    unfold fairProb
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hcard := Finset.card_le_card (s := Finset.univ.filter (fun ω : Fin T → Bool =>
        |((Discrete.output x (tapeBit ω) : ℚ) : ℝ) - x.target| ≤ ((x.ε.val : ℚ) : ℝ) * x.target))
      (t := Finset.univ.filter (fun ω : Fin T → Bool => ∃ û : Frac, 0 < û.den ∧
            M.RunsWithin x.encode (tapeList ω) (P.eval x.resourceSize) (fracCode û) ∧
            |((û.val : ℚ) : ℝ) - x.target| ≤ ((x.ε.val : ℚ) : ℝ) * x.target)) (by
      intro ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hω
      obtain ⟨û, hden, hval, hR⟩ := hrun T hT ω
      exact ⟨û, hden, hR, by rw [hval]; exact hω⟩)
    exact_mod_cast hcard
