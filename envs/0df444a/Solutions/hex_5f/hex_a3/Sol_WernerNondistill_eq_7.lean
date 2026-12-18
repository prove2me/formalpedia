-- Prove2me | solution 1 for WernerNondistill.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:50:03.933966+00:00
-- url     : https://prove2.me/submissions/710c6e91-8efa-4d85-a464-fa60229ef71b

import Mathlib
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma
import Theorems.hex_63.hex_14.Thm_WernerNondistill_corollary_9_4
import Theorems.hex_51.hex_88.Thm_WernerNondistill_table_1
import Theorems.hex_e3.hex_f9.Thm_WernerNondistill_gamma_well_defined

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Eq. (7), p. 3: "The first values are `γ2 = 1/2`, `γ3 = 1/6`, `γ4 ≈ 0.1241036`,
`γ5 ≈ 0.0981112`, and `k γ_k → arsinh(1/2) = log((1 + √5)/2)` (7)."

`≈` with seven printed decimals: within half a unit of the last printed digit (`5·10⁻⁸`).
-/

open Matrix
open Filter Topology

open WernerNondistill

private lemma pPoly_two' (a : ℝ) : pPoly 2 a = 1 + 2 * a ^ 2 - 3 * a := by
  unfold pPoly
  norm_num [Nat.odd_iff]

private lemma pPoly_three' (a : ℝ) : pPoly 3 a = 1 - 6 * a := by
  unfold pPoly
  norm_num [Nat.odd_iff]
  ring

/-- **Eq. (7).** `γ₂ = 1/2`, `γ₃ = 1/6`, `γ₄ ≈ 0.1241036`, `γ₅ ≈ 0.0981112` (within `5·10⁻⁸`), and
`k γ_k → arsinh(1/2) = log((1 + √5)/2)`. -/
theorem solution :
    gamma 2 = 1 / 2 ∧ gamma 3 = 1 / 6 ∧
      |gamma 4 - 0.1241036| ≤ 5 / 10 ^ 8 ∧ |gamma 5 - 0.0981112| ≤ 5 / 10 ^ 8 ∧
      Tendsto (fun k : ℕ => (k : ℝ) * gamma k) atTop (𝓝 (Real.arsinh (1 / 2))) ∧
      Real.arsinh (1 / 2) = Real.log ((1 + Real.sqrt 5) / 2) := by
  obtain ⟨_, _, _, _, _, h4, _, h5, _⟩ := table_1
  obtain ⟨_, hg2, hp2⟩ := gamma_well_defined 2 le_rfl
  obtain ⟨_, hg3, hp3⟩ := gamma_well_defined 3 (by norm_num)
  obtain ⟨hlim, hlog⟩ := corollary_9_4
  refine ⟨?_, ?_, ?_, ?_, hlim, hlog⟩
  · rw [pPoly_two'] at hp2
    have hfac : (2 * gamma 2 - 1) * (gamma 2 - 1) = 0 := by linarith
    rcases mul_eq_zero.1 hfac with h | h
    · linarith
    · have := hg2.2; linarith
  · rw [pPoly_three'] at hp3
    linarith
  · rw [abs_le] at h4 ⊢
    constructor <;> norm_num at h4 ⊢ <;> linarith [h4.1, h4.2]
  · rw [abs_le] at h5 ⊢
    constructor <;> norm_num at h5 ⊢ <;> linarith [h5.1, h5.2]
