-- Prove2me | solution 1 for AgnosticTNS.Aux.C59.agnostic_contraction_params
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:01:52.657131+00:00
-- url     : https://prove2.me/submissions/9333085a-5120-47d7-9d9d-e6b05980eda3

import Mathlib
import Theorems.hex_e9.hex_b0.Thm_AgnosticTNS_Aux_S5_lemma_5_5
import Definitions.hex_d7.hex_8b.Def_AgnosticTNS_aAgn

namespace AgnosticTNS.Aux.C59pf
open AgnosticTNS AgnosticTNS.Supplement

lemma ratio_le (r L n : ℕ) (rC : ℕ) (u : ℝ) (hu : 0 < u) (hL : 1 ≤ L) (hLn : L ≤ n)
    (hr : r ≤ rC) :
    64 * (r : ℝ) / (u / (4 * L)) ^ 2 ≤ 2048 * (n : ℝ) ^ 2 * (rC : ℝ) / u ^ 2 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have e : 64 * (r : ℝ) / (u / (4 * L)) ^ 2 = 1024 * (r : ℝ) * (L : ℝ) ^ 2 / u ^ 2 := by
    field_simp; ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : (r : ℝ) ≤ rC := by exact_mod_cast hr
  have h2 : (L : ℝ) ≤ n := by exact_mod_cast hLn
  have h3 : (0 : ℝ) ≤ r := by positivity
  have h4 : (L : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by gcongr
  nlinarith [sq_nonneg (L : ℝ), sq_nonneg (n : ℝ)]

end AgnosticTNS.Aux.C59pf

open AgnosticTNS AgnosticTNS.Supplement AgnosticTNS.Aux.C59pf in
theorem solution {n : ℕ} (d χ : ℕ) (hd : 2 ≤ d) (hχ : 1 ≤ χ) (G : SimpleGraph (Fin n))
    (hG : G.Connected) (hn : 2 ≤ n) (steps : List (Finset (Fin n) × Finset (Fin n)))
    (hs : IsContractionSeq G steps) (ε ϑ : ℝ) (hε : 0 < ε) (hϑ : 0 < ϑ) :
    ∃ Ls : LearningSequence n, Ls.L = n - 1 ∧ ∀ i,
      LambdaP G χ Ls ε ϑ i ≤
        ⌈2048 * (n : ℝ) ^ 2 * ((χ ^ contrComplexity G steps : ℕ) : ℝ) / (min ε ϑ) ^ 2⌉₊ ∧
      pP d G χ Ls ε ϑ i ≤ max 1 (Nat.clog d
        ⌈2048 * (n : ℝ) ^ 2 * ((χ ^ contrComplexity G steps : ℕ) : ℝ) / (min ε ϑ) ^ 2⌉₊) ∧
      aAgn d G χ Ls ε ϑ i ≤ 2 * max 1 (Nat.clog d
        ⌈2048 * (n : ℝ) ^ 2 * ((χ ^ contrComplexity G steps : ℕ) : ℝ) / (min ε ϑ) ^ 2⌉₊) := by
  obtain ⟨Ls, hL, hIF, hcut⟩ := AgnosticTNS.Aux.S5.lemma_5_5 G hG hn steps hs
  set C := contrComplexity G steps
  set pC := max 1 (Nat.clog d
        ⌈2048 * (n : ℝ) ^ 2 * ((χ ^ C : ℕ) : ℝ) / (min ε ϑ) ^ 2⌉₊) with hpC
  have hu : 0 < min ε ϑ := lt_min hε hϑ
  have hΛ : ∀ i, LambdaP G χ Ls ε ϑ i ≤
      ⌈2048 * (n : ℝ) ^ 2 * ((χ ^ C : ℕ) : ℝ) / (min ε ϑ) ^ 2⌉₊ := by
    intro i
    unfold LambdaP alphaP
    apply Nat.ceil_mono
    exact ratio_le _ _ _ _ _ hu (by omega) (by omega) (pow_le_pow_right₀ hχ (hcut i))
  have hp : ∀ i, pP d G χ Ls ε ϑ i ≤ pC := fun i =>
    max_le_max le_rfl (Nat.clog_mono_right _ (hΛ i))
  refine ⟨Ls, hL, fun i => ⟨hΛ i, hp i, ?_⟩⟩
  unfold aAgn
  have h1 : 1 ≤ pC := le_max_left _ _
  calc (Ls.F i).card + ∑ j ∈ Ls.I i, pP d G χ Ls ε ϑ j ≤ (Ls.F i).card * pC + (Ls.I i).card * pC := by
        refine Nat.add_le_add (Nat.le_mul_of_pos_right _ h1) ?_
        rw [← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun j _ => hp j
    _ = 2 * pC := by rw [← add_mul, add_comm, hIF i]
