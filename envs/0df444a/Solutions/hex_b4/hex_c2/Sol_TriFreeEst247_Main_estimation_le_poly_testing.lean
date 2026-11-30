-- Prove2me | solution 1 for TriFreeEst247.Main.estimation_le_poly_testing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:13:27.046828+00:00
-- url     : https://prove2.me/submissions/497fa08a-fc15-43fa-ac0f-364b7b43ed49

import Mathlib
import Definitions.hex_1b.hex_8d.Def_TriFreeEst247_Main_GraphModel
import Theorems.hex_80.hex_d7.Thm_TriFreeEst247_Main_lemma_2_1
import Theorems.hex_ea.hex_fb.Thm_TriFreeEst247_Main_lemma_2_2
import Theorems.hex_c4.hex_f3.Thm_TriFreeEst247_Main_proposition_2_6
import Theorems.hex_0c.hex_99.Thm_TriFreeEst247_Aux_removal_lower

open scoped ENNReal

namespace TriFreeEst247.MGAux
open TriFreeEst247.Main QAlgorithms

def shiftTree {ι κ : Type} (δ : ℝ) : DecisionTree ι κ ℝ → DecisionTree ι κ ℝ
  | .leaf a => .leaf (a + δ)
  | .node i next => .node i (fun b => shiftTree δ (next b))

theorem shiftTree_eval {ι κ : Type} (δ : ℝ) (t : DecisionTree ι κ ℝ) (x : ι → κ) :
    (shiftTree δ t).eval x = t.eval x + δ := by
  induction t with
  | leaf a => rfl
  | node i next ih => simp only [shiftTree, DecisionTree.eval]; exact ih _

theorem shiftTree_queries {ι κ : Type} (δ : ℝ) (t : DecisionTree ι κ ℝ) (x : ι → κ) :
    (shiftTree δ t).queries x = t.queries x := by
  induction t with
  | leaf a => rfl
  | node i next ih => simp only [shiftTree, DecisionTree.queries]; rw [ih]

theorem outputProb_mono {ι κ α : Type} (A : RandDecisionTree ι κ α) (o : ι → κ)
    (E1 E2 : α → Prop) (h : ∀ z, E1 z → E2 z) :
    outputProb A o E1 ≤ outputProb A o E2 := by
  classical
  unfold outputProb
  rw [PMF.map_comp, PMF.map_comp, PMF.map_apply, PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun t => ?_
  by_cases h1 : E1 ((Function.comp (fun t => t.eval o) id t))
  · have h2 := h _ h1
    simp only [Function.comp_apply, id] at h1 h2 ⊢
    simp [h1, h2]
  · simp only [Function.comp_apply, id] at h1 ⊢
    simp [h1]

theorem outputProb_shift {ι κ : Type} (A : RandDecisionTree ι κ ℝ) (o : ι → κ) (δ : ℝ)
    (E : ℝ → Prop) :
    outputProb (A.map (shiftTree δ)) o E = outputProb A o (fun z => E (z + δ)) := by
  classical
  unfold outputProb
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
  congr 2
  funext t
  simp [Function.comp_apply, shiftTree_eval]

theorem shift_makesAtMost {ι κ : Type} (A : RandDecisionTree ι κ ℝ) (δ : ℝ) (q : ℕ)
    (h : RandMakesAtMost A q) : RandMakesAtMost (A.map (shiftTree δ)) q := by
  intro t ht x
  rw [PMF.support_map] at ht
  obtain ⟨t0, ht0, rfl⟩ := ht
  rw [shiftTree_queries]
  exact h t0 ht0 x

theorem one_le_removalParameter (ε : ℝ) : 1 ≤ removalParameter ε := by
  unfold removalParameter
  refine le_sInf ?_
  rintro _ ⟨R, hR, rfl⟩
  have : (1 : ℝ) ≤ R := hR.1
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal this

theorem real_bound (C2 C6 lam ε q k : ℝ) (d2 : ℕ) (hC2 : 0 < C2) (hC6 : 0 < C6) (hε : 0 < ε)
    (hk : 1 ≤ k) (hlam : lam = C6 * k ^ 6) (hlam1 : 1 ≤ lam)
    (hinv : 1 / (ε / 8) ≤ 64 * lam)
    (hq : q ≤ C2 * (1 + lam) ^ d2 * (ε / 2)⁻¹ ^ d2) :
    q ≤ C2 * 32 ^ d2 * C6 ^ (2 * d2) * k ^ (12 * d2 + 1) := by
  have h1 : 1 + lam ≤ 2 * lam := by linarith
  have h2 : (ε / 2)⁻¹ ≤ 16 * lam := by
    have : (ε / 2)⁻¹ = (1 / (ε / 8)) / 4 := by field_simp; ring
    rw [this]; linarith
  have h0 : 0 ≤ (ε / 2)⁻¹ := by positivity
  calc q ≤ C2 * (1 + lam) ^ d2 * (ε / 2)⁻¹ ^ d2 := hq
    _ ≤ C2 * (2 * lam) ^ d2 * (16 * lam) ^ d2 := by
        gcongr
    _ = C2 * 32 ^ d2 * C6 ^ (2 * d2) * k ^ (12 * d2) := by
        rw [hlam]; rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, pow_mul C6 2 d2,
          show (32 : ℝ) ^ d2 = 2 ^ d2 * 16 ^ d2 by rw [← mul_pow]; norm_num]; ring
    _ ≤ C2 * 32 ^ d2 * C6 ^ (2 * d2) * k ^ (12 * d2 + 1) := by
        gcongr
        omega

end TriFreeEst247.MGAux

open TriFreeEst247.Main TriFreeEst247.MGAux QAlgorithms

theorem solution :
    ∃ C : ℝ, ∃ d : ℕ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      (estimationComplexity ε).toENNReal ≤
        ENNReal.ofReal C * (testingComplexity (ε / 8)).toENNReal^d := by
  obtain ⟨c6, C6, hc6, hC6, h26⟩ := proposition_2_6
  obtain ⟨C2, d2, hC2, h22⟩ := lemma_2_2
  refine ⟨C2 * 32 ^ d2 * C6 ^ (2 * d2), 12 * d2 + 1, by positivity, ?_⟩
  intro ε hε hε1
  have hε8 : 0 < ε / 8 := by positivity
  have hε8' : ε / 8 < 1 / 4 := by linarith
  have hCpos : 0 < C2 * 32 ^ d2 * C6 ^ (2 * d2) := by positivity
  rcases eq_top_or_lt_top (testingComplexity (ε / 8)) with hT | hT
  · rw [hT, ENat.toENNReal_top, ENNReal.top_pow (by omega), ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 hCpos).ne'
  obtain ⟨k, hk⟩ : ∃ k : ℕ, testingComplexity (ε / 8) = (k : ℕ∞) :=
    ⟨(testingComplexity (ε / 8)).toNat, (ENat.natCast_toNat hT.ne).symm⟩
  rw [hk, ENat.toENNReal_coe]
  have hup := (h26 (ε / 8) hε8 hε8').2
  rw [hk, ENat.toENNReal_coe] at hup
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = C6 * (k : ℝ) ^ 6 := ⟨_, rfl⟩
  have hRlam : removalParameter (ε / 8) ≤ ENNReal.ofReal lam := by
    rw [hlam, ENNReal.ofReal_mul hC6.le, ENNReal.ofReal_pow (Nat.cast_nonneg k),
      ENNReal.ofReal_natCast]
    exact hup
  have hlam1 : 1 ≤ lam := by
    have := (one_le_removalParameter (ε / 8)).trans hRlam
    rw [← ENNReal.ofReal_one] at this
    exact (ENNReal.ofReal_le_ofReal_iff (by rw [hlam]; positivity)).1 this
  have hk1 : (1 : ℝ) ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [hlam, h0] at hlam1; norm_num at hlam1
    · exact_mod_cast h0
  have hinv : 1 / (ε / 8) ≤ 64 * lam := by
    have h1 := (TriFreeEst247.Aux.removal_lower (ε / 8) hε8 (by linarith)).trans
      (by gcongr : (64:ℝ≥0∞) * removalParameter (ε / 8) ≤ 64 * ENNReal.ofReal lam)
    rw [show (64 : ℝ≥0∞) * ENNReal.ofReal lam = ENNReal.ofReal (64 * lam) by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 h1
  obtain ⟨q, hq, alg, hqb, hgood⟩ := h22 lam (ε / 2) (by linarith) (by positivity) (by linarith)
  let alg' : GraphAlgorithm ℝ := fun n => (alg n).map (shiftTree (ε / 16))
  have hqb' : hasQueryBound alg' q := fun n => shift_makesAtMost _ _ _ (hqb n)
  have hest : isEstimator ε alg' := by
    intro n hn G
    have h21 := lemma_2_1 hn G (ε / 8) lam ⟨hε8, by linarith⟩ hRlam
    have h23 : (2 / 3 : ℝ≥0∞) ≤ 5 / 6 := by
      rw [show (2 / 3 : ℝ≥0∞) = ENNReal.ofReal (2/3) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
        show (5 / 6 : ℝ≥0∞) = ENNReal.ofReal (5/6) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    refine le_trans (le_trans h23 (hgood n hn G)) ?_
    show _ ≤ outputProb ((alg n).map (shiftTree (ε / 16))) _ _
    rw [outputProb_shift]
    refine outputProb_mono _ _ _ _ (fun z hz => ?_)
    rw [abs_le] at hz ⊢
    constructor <;> linarith [h21.1, h21.2]
  have hE : estimationComplexity ε ≤ (q : ℕ∞) := by
    unfold estimationComplexity
    exact sInf_le ⟨q, rfl, alg', hqb', hest⟩
  have hE' : (estimationComplexity ε).toENNReal ≤ (q : ℝ≥0∞) := by
    rw [← ENat.toENNReal_coe]; exact ENat.toENNReal_le.2 hE
  refine hE'.trans ?_
  have hreal := real_bound C2 C6 lam ε q k d2 hC2 hC6 hε hk1 hlam hlam1 hinv hq
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_pow (Nat.cast_nonneg k),
    ← ENNReal.ofReal_mul hCpos.le]
  exact ENNReal.ofReal_le_ofReal hreal
