-- Prove2me | solution 1 for OpenProblems.QEDM032.thin_prod_offline_algorithm_recursion_work_bound
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-03T18:34:52.977817+00:00
-- url     : https://prove2.me/submissions/dc15838d-d11d-4b33-b42b-10045773675f

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction
import Definitions.hex_5c.hex_f2.Def_QED_M032_Recursion

/-!
# QED-M032: the implementation-level operation count is a constant multiple of the profile

`recursionWork` adds an input scan and fixed constant factors (4 on the leaves, 2 on the
encodings, 2 on the setup) to the paper's profile `offlineCost`.  This file proves that the result
is at most `6 * offlineCost` for every instance with `N ≥ 1` and `D ≥ 2`.

The only non-formal input is the dominance of the input scan `4 N D + 4 |W| + 8` by the profile.
The pair term is absorbed by the setup term `L² |W|`, since `L ≥ 2`; the additive `8` is absorbed
by `N L⁴`, since `N ≥ 1` and `L ≥ 2`; and the matrix term `4 N D` is absorbed by the encoding term,
because

$$ \mathrm{encodingOps} = \frac{m\, 25^L N}{K_g N_0} \ge \frac{m\, 25^L N}{2^L 4^{L-m}}
= m N 4^m \left(\frac{25}{8}\right)^L \ge N D, $$

using `K_g ≤ C(L,m) ≤ 2^L`, `N₀ = 4^{L-m}`, `m ≥ 1`, `(25/8)^L ≥ 1` and `4^m ≥ D` (the defining
property of `padLevel`).  No hypothesis on `y` is needed for this bookkeeping; the numerical
hypotheses are carried along to keep the statement in the same context as its parent.
-/

namespace OpenProblems.QEDM032

noncomputable section

lemma padLevel_pos {D : ℕ} (hD : 2 ≤ D) : 1 ≤ padLevel D := by
  unfold padLevel
  rw [if_neg (by omega)]
  omega

lemma padLevel_le_pow (D : ℕ) : D ≤ 4 ^ padLevel D := by
  unfold padLevel
  by_cases h : D ≤ 1
  · rw [if_pos h]
    have : D = 1 ∨ D = 0 := by omega
    rcases this with rfl | rfl <;> norm_num
  · rw [if_neg h]
    have hlt := Nat.lt_pow_succ_log_self (b := 4) (by norm_num) (D - 1)
    have hD1 : D - 1 + 1 = D := by omega
    rw [← hD1]
    exact Nat.succ_le_of_lt hlt

lemma levelCount_two_le {c : ℝ} {D : ℕ} (hc : 1 < c) (hD : 2 ≤ D) :
    2 ≤ levelCount c D := by
  unfold levelCount
  have hm1 : (1 : ℝ) ≤ (padLevel D : ℝ) := by
    have := padLevel_pos hD
    exact_mod_cast this
  have h1 : ((1 : ℕ) : ℝ) < c * (padLevel D : ℝ) := by
    push_cast
    nlinarith
  have h2 : 1 < ⌈c * (padLevel D : ℝ)⌉₊ :=
    (Nat.lt_ceil (a := c * (padLevel D : ℝ)) (n := 1)).mpr h1
  omega

lemma levelCount_padLevel_le {c : ℝ} {D : ℕ} (hc : 1 < c) (hD : 2 ≤ D) :
    padLevel D ≤ levelCount c D := by
  unfold levelCount
  have hm : (0 : ℝ) < (padLevel D : ℝ) := by
    have := padLevel_pos hD
    exact_mod_cast this
  have hle : (padLevel D : ℝ) ≤ c * (padLevel D : ℝ) := by nlinarith
  have h2 : (padLevel D : ℝ) ≤ ((⌈c * (padLevel D : ℝ)⌉₊ : ℕ) : ℝ) :=
    hle.trans (Nat.le_ceil _)
  exact_mod_cast h2

lemma goodSetCount_le_two_pow (c : ℝ) (D : ℕ) :
    goodSetCount c D ≤ 2 ^ levelCount c D := by
  unfold goodSetCount blockCount
  have h1 : Nat.choose (levelCount c D) (padLevel D) ≤ 2 ^ levelCount c D :=
    Nat.choose_le_two_pow _ _
  have h2 : Nat.choose (levelCount c D) (padLevel D) / 144 ≤ 2 ^ levelCount c D := by
    exact (Nat.div_le_self _ _).trans h1
  exact max_le Nat.one_le_two_pow h2

/-- The encoding term dominates the matrix input scan. -/
lemma natCast_le_encodingOps {c : ℝ} {N D : ℕ} (hc : 1 < c) (hN : 1 ≤ N) (hD : 2 ≤ D) :
    (N : ℝ) * (D : ℝ) ≤ encodingOps c N D := by
  have hm1 : 1 ≤ padLevel D := padLevel_pos hD
  have hmL : padLevel D ≤ levelCount c D := levelCount_padLevel_le hc hD
  have hL2 : 2 ≤ levelCount c D := levelCount_two_le hc hD
  have hmpos : (0 : ℝ) < (padLevel D : ℝ) := by exact_mod_cast hm1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h4m : (D : ℝ) ≤ (4 : ℝ) ^ padLevel D := by exact_mod_cast padLevel_le_pow D
  have hKg : (goodSetCount c D : ℝ) ≤ (2 : ℝ) ^ levelCount c D := by
    exact_mod_cast goodSetCount_le_two_pow c D
  have hKgpos : (0 : ℝ) < (goodSetCount c D : ℝ) := by
    have : 0 < goodSetCount c D := by unfold goodSetCount; positivity
    exact_mod_cast this
  have hpowadd : (4 : ℝ) ^ padLevel D * (4 : ℝ) ^ (levelCount c D - padLevel D) =
      (4 : ℝ) ^ levelCount c D := by
    rw [← pow_add, Nat.add_sub_of_le hmL]
  have h8 : (2 : ℝ) ^ levelCount c D * (4 : ℝ) ^ levelCount c D = (8 : ℝ) ^ levelCount c D := by
    rw [← mul_pow]; norm_num
  have h258 : (8 : ℝ) ^ levelCount c D ≤ (25 : ℝ) ^ levelCount c D :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hm1' : (1 : ℝ) ≤ (padLevel D : ℝ) := by exact_mod_cast hm1
  -- the key numeric inequality
  have key : (D : ℝ) ≤ (padLevel D : ℝ) * (25 : ℝ) ^ levelCount c D /
      ((2 : ℝ) ^ levelCount c D * (4 : ℝ) ^ (levelCount c D - padLevel D)) := by
    rw [le_div_iff₀ (by positivity)]
    have step1 : (D : ℝ) * ((2 : ℝ) ^ levelCount c D *
        (4 : ℝ) ^ (levelCount c D - padLevel D))
        ≤ (4 : ℝ) ^ padLevel D * ((2 : ℝ) ^ levelCount c D *
          (4 : ℝ) ^ (levelCount c D - padLevel D)) := by
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ levelCount c D *
          (4 : ℝ) ^ (levelCount c D - padLevel D) := by positivity
      nlinarith
    have step2 : (4 : ℝ) ^ padLevel D * ((2 : ℝ) ^ levelCount c D *
        (4 : ℝ) ^ (levelCount c D - padLevel D))
        = (8 : ℝ) ^ levelCount c D := by
      rw [show (4 : ℝ) ^ padLevel D * ((2 : ℝ) ^ levelCount c D *
          (4 : ℝ) ^ (levelCount c D - padLevel D))
          = (2 : ℝ) ^ levelCount c D * ((4 : ℝ) ^ padLevel D *
            (4 : ℝ) ^ (levelCount c D - padLevel D)) by ring,
        hpowadd, h8]
    have step3 : (8 : ℝ) ^ levelCount c D ≤ (padLevel D : ℝ) * (25 : ℝ) ^ levelCount c D := by
      have h25pos : (0 : ℝ) < (25 : ℝ) ^ levelCount c D := by positivity
      nlinarith
    linarith
  unfold encodingOps
  rw [blockSize]
  push_cast
  have hden : (0 : ℝ) < (goodSetCount c D : ℝ) * (4 : ℝ) ^ (levelCount c D - padLevel D) := by
    positivity
  have hden2 : (0 : ℝ) < (2 : ℝ) ^ levelCount c D *
      (4 : ℝ) ^ (levelCount c D - padLevel D) := by positivity
  have hfrac : (padLevel D : ℝ) * (25 : ℝ) ^ levelCount c D * (N : ℝ) /
      ((2 : ℝ) ^ levelCount c D * (4 : ℝ) ^ (levelCount c D - padLevel D))
      ≤ (padLevel D : ℝ) * (25 : ℝ) ^ levelCount c D * (N : ℝ) /
        ((goodSetCount c D : ℝ) * (4 : ℝ) ^ (levelCount c D - padLevel D)) := by
    apply div_le_div_of_nonneg_left
    · positivity
    · positivity
    · nlinarith [hKg, pow_pos (by norm_num : (0 : ℝ) < 4)
        (levelCount c D - padLevel D)]
  calc (N : ℝ) * (D : ℝ)
      ≤ (N : ℝ) * ((padLevel D : ℝ) * (25 : ℝ) ^ levelCount c D /
          ((2 : ℝ) ^ levelCount c D * (4 : ℝ) ^ (levelCount c D - padLevel D))) := by
        nlinarith [hNpos]
    _ = (padLevel D : ℝ) * (25 : ℝ) ^ levelCount c D * (N : ℝ) /
          ((2 : ℝ) ^ levelCount c D * (4 : ℝ) ^ (levelCount c D - padLevel D)) := by ring
    _ ≤ _ := hfrac

lemma setupOps_pair_le {c y : ℝ} {N D pairs : ℕ} (hc : 1 < c) (hD : 2 ≤ D) :
    4 * (pairs : ℝ) ≤ setupOps c N D pairs := by
  unfold setupOps
  have hL2 : 2 ≤ levelCount c D := levelCount_two_le hc hD
  have hL2' : (4 : ℝ) ≤ (levelCount c D : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (levelCount c D : ℝ) := by exact_mod_cast hL2
    nlinarith
  have hp : (0 : ℝ) ≤ (pairs : ℝ) := by positivity
  have h1 : (0 : ℝ) ≤ (N : ℝ) * (levelCount c D : ℝ) ^ 4 := by positivity
  have h2 : (0 : ℝ) ≤ (levelCount c D : ℝ) * (N : ℝ) ^ 2 / (blockSize c D : ℝ) ^ 2 := by
    positivity
  nlinarith

lemma setupOps_four_le {c y : ℝ} {N D pairs : ℕ} (hc : 1 < c) (hN : 1 ≤ N) (hD : 2 ≤ D) :
    (4 : ℝ) ≤ setupOps c N D pairs := by
  unfold setupOps
  have hL2 : 2 ≤ levelCount c D := levelCount_two_le hc hD
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL4 : (16 : ℝ) ≤ (levelCount c D : ℝ) ^ 4 := by
    have h2 : (2 : ℝ) ≤ (levelCount c D : ℝ) := by exact_mod_cast hL2
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2 4
    norm_num at this
    linarith
  have hNL : (16 : ℝ) ≤ (N : ℝ) * (levelCount c D : ℝ) ^ 4 := by nlinarith
  have h1 : (0 : ℝ) ≤ (levelCount c D : ℝ) * (N : ℝ) ^ 2 / (blockSize c D : ℝ) ^ 2 := by
    positivity
  have h2 : (0 : ℝ) ≤ (levelCount c D : ℝ) ^ 2 * (pairs : ℝ) := by positivity
  linarith

end

end OpenProblems.QEDM032

open OpenProblems.QEDM032

theorem solution (c y : ℝ) (hc : 1 < c) (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0)
    (hb : b c y < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N D pairs : ℕ), 1 ≤ N → 2 ≤ D →
      recursionWork c y N D pairs ≤ C * offlineCost c y N D pairs := by
  refine ⟨6, by norm_num, ?_⟩
  intro N D pairs hN hD
  have hleaf : 0 ≤ leafOps c y N D := by unfold leafOps; positivity
  have henc : 0 ≤ encodingOps c N D := by unfold encodingOps; positivity
  have hset : 0 ≤ setupOps c N D pairs := by unfold setupOps; positivity
  have hEnc := natCast_le_encodingOps (c := c) hc hN hD
  have hSetW := setupOps_pair_le (c := c) (y := y) (N := N) (D := D) (pairs := pairs) hc hD
  have hSet1 := setupOps_four_le (c := c) (y := y) (N := N) (D := D) (pairs := pairs) hc hN hD
  have hscan : scanOps N D pairs = 4 * ((N : ℝ) * (D : ℝ)) + 4 * (pairs : ℝ) + 8 := by
    unfold scanOps
    ring
  unfold recursionWork offlineCost
  rw [hscan]
  nlinarith
