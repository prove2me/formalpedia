-- Prove2me | solution 1 for DeletionCodeRates.Levenshtein.eq_33
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-08T11:28:16.401505+00:00
-- url     : https://prove2.me/submissions/3fb37906-545d-4405-9454-9f7a909f2a61

import Mathlib
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_aa.hex_b8.Def_DeletionCodeRates_Levenshtein_RateFunctions

set_option autoImplicit false

open DeletionCodeRates DeletionCodeRates.Levenshtein

namespace P2MHole01_c5cc2b9a
theorem solution (δ : ℝ) (h0 : (0 : ℝ) < δ) (h1 : δ < (1 / 2 : ℝ)) :
  rdelObjective δ δ (1 : ℝ) =
    (1 : ℝ) + δ - (2 : ℝ) * WildeQIT.binaryEntropy δ -
      ((1 : ℝ) - δ) * Real.logb (2 : ℝ) ((1 : ℝ) - δ ^ (2 : ℕ)) := by
  have h1d : 0 < 1 - δ := by linarith
  have h2d : 0 < 2 * (1 + δ) := by linarith
  have hlam : lambdaDel δ 1 = 2 * (1 + δ) / (1 - δ) := by
    simp only [lambdaDel, one_pow, one_mul]
    field_simp [h1d]
    ring
  have hlog2 : Real.logb 2 2 = 1 := by
    simp only [Real.logb]
    rw [div_self (Real.log_pos (by norm_num)).ne']
  have hprod : (1 - δ) * Real.logb 2 (1 - δ ^ 2) =
      (1 - δ) * (Real.logb 2 (1 - δ) + Real.logb 2 (1 + δ)) := by
    have heq : 1 - δ ^ 2 = (1 - δ) * (1 + δ) := by ring
    rw [heq, Real.logb_mul h1d.ne' (by linarith)]
  rw [rdelObjective, WildeQIT.binaryEntropy, hlam]
  norm_num
  rw [Real.logb_div (h2d.ne') (h1d.ne')]
  rw [Real.logb_mul (by norm_num) (by linarith)]
  rw [hlog2, hprod]
  ring
end P2MHole01_c5cc2b9a

/-- The main algebra of (33): the objective of (2) at the point `(x, y) = (δ, 1)`
equals `1 + δ - 2 h₂(δ) - (1 - δ) log₂(1 - δ²)`
(using `log₂(1 - δ²) = log₂(1 + δ) + log₂(1 - δ)` and `h₂(δ) = -δ log₂ δ - (1-δ) log₂(1-δ)`). -/
-- riskiest
lemma eq33_objective_at_point (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    rdelObjective δ δ 1 =
      1 + δ - 2 * WildeQIT.binaryEntropy δ - (1 - δ) * Real.logb 2 (1 - δ ^ 2) := by
  (first | exact P2MHole01_c5cc2b9a.solution δ h0 h1 | (apply P2MHole01_c5cc2b9a.solution <;> assumption))

namespace P2MHole02_1b741e18
theorem solution (δ : ℝ) (h0 : (0 : ℝ) < δ) (h1 : δ < (1 / 2 : ℝ)) :
  ((1 : ℝ) - δ) * Real.logb (2 : ℝ) ((1 : ℝ) - δ ^ (2 : ℕ)) < (0 : ℝ) := by
  have hδ2pos : 0 < δ ^ 2 := pow_pos h0 2
  have hδ2lt1 : δ ^ 2 < 1 := by nlinarith
  have hpos_arg : 0 < 1 - δ ^ 2 := by linarith
  have hlt_arg : 1 - δ ^ 2 < 1 := by linarith
  have hlogb_neg : Real.logb 2 (1 - δ ^ 2) < 0 := by
    change Real.log (1 - δ ^ 2) / Real.log 2 < 0
    exact (div_neg_iff).2 (Or.inr ⟨Real.log_neg hpos_arg hlt_arg, Real.log_pos (show (1 : ℝ) < 2 from by norm_num)⟩)
  have h1p : 0 < 1 - δ := by linarith
  nlinarith
end P2MHole02_1b741e18

/-- For `0 < δ < 1/2`, `0 < 1 - δ² < 1`, hence `(1 - δ) log₂(1 - δ²) < 0`. -/
lemma eq33_log_term_neg (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    (1 - δ) * Real.logb 2 (1 - δ ^ 2) < 0 := by
  (first | exact P2MHole02_1b741e18.solution δ h0 h1 | (apply P2MHole02_1b741e18.solution <;> assumption))

namespace P2MHole03_a7615b8a
/- Strategy: the image is a set of objective values, so bound the value directly.
   For (x, y) in Ddel, put L = log2 (1+y), X = log2 x, Y = log2 y,
   A = log2 (lambdaDel x y), c = log2 ((1+3x)/(1-x)). Facts used:
   (i)  x (1+y) < 1  =>  x y < 1 - x  =>  X + Y < log2 (1 - x) <= 0.
   (ii) lambdaDel x y = 1 + y^2 (1+3x)/(1-x) >= 1          =>  A >= 0.
   (iii) lambdaDel x y >= y^2 (1+3x)/(1-x)                 =>  A >= 2 Y + c.
   (iv) x < 1, 0 < 1-x, 1-x < 1, c >= 0.
   Case 1 <= y: O <= 2 (L - Y) + 2 d (X + Y) - (1-d) c <= 2 (L - Y) <= 2.
   Case y <= 1: O <= 2 L + 2 d X <= 2 (L <= log2 2, X < 0). -/

theorem solution (δ : ℝ) (h0 : (0 : ℝ) < δ) (h1 : δ < (1 / 2 : ℝ)) :
  BddAbove ((fun (p : ℝ × ℝ) => rdelObjective δ p.1 p.2) '' Ddel) := by
  rw [bddAbove_def]
  exact ⟨2, fun p hp => by
    have hp' : ∃ q ∈ Ddel, rdelObjective δ q.1 q.2 = p :=
      (Set.mem_image (fun (q : ℝ × ℝ) => rdelObjective δ q.1 q.2) Ddel p).mpr hp
    obtain ⟨⟨x, y⟩, hmem, rfl⟩ := hp'
    rcases hmem with ⟨hx, hy, hxy⟩
    have h1dpos : 0 < 1 - δ := sub_pos.mpr (lt_trans h1 (by norm_num))
    have hxlt1' : x < 1 := by
      have : x ≤ x * (1 + y) := by nlinarith [hx, hy]
      linarith [hxy]
    have h1mx0 : 0 < 1 - x := sub_pos.mpr hxlt1'
    have h1mxlt1 : 1 - x < 1 := sub_lt_self 1 hx
    have hxy1mx : x * y < 1 - x := by nlinarith [hxy]
    have hXYlt : Real.logb 2 x + Real.logb 2 y < Real.logb 2 (1 - x) := by
      have hmul : Real.logb 2 (x * y) = Real.logb 2 x + Real.logb 2 y :=
        Real.logb_mul (ne_of_gt hx) (ne_of_gt hy)
      calc
        Real.logb 2 x + Real.logb 2 y = Real.logb 2 (x * y) := hmul.symm
        _ < Real.logb 2 (1 - x) := Real.logb_lt_logb (by norm_num) (mul_pos hx hy) hxy1mx
    have hXYlt0 : Real.logb 2 x + Real.logb 2 y < 0 := by
      calc
        Real.logb 2 x + Real.logb 2 y < Real.logb 2 (1 - x) := hXYlt
        _ < Real.logb 2 1 := Real.logb_lt_logb (by norm_num) h1mx0 h1mxlt1
        _ = 0 := Real.logb_one
    have hlambda : lambdaDel x y = 1 + y ^ 2 * (1 + 3 * x) / (1 - x) := rfl
    have hlambda1 : 1 ≤ lambdaDel x y := by
      rw [hlambda]
      have h : 0 ≤ y ^ 2 * (1 + 3 * x) / (1 - x) := div_nonneg (by nlinarith [hx, hy]) h1mx0.le
      linarith [h]
    have hlambda2 : y ^ 2 * (1 + 3 * x) / (1 - x) ≤ lambdaDel x y := by
      rw [hlambda]
      linarith
    have h13xpos : 0 < 1 + 3 * x := by linarith [hx]
    have hu : 0 < (1 + 3 * x) / (1 - x) := div_pos h13xpos h1mx0
    have hcpos : 0 ≤ Real.logb 2 ((1 + 3 * x) / (1 - x)) := by
      have h1le : 1 ≤ (1 + 3 * x) / (1 - x) := (one_le_div h1mx0).2 (by linarith [hx])
      rw [← Real.logb_one]
      exact (Real.logb_le_logb (by norm_num) (by norm_num) hu).2 h1le
    have hA0 : 0 ≤ Real.logb 2 (lambdaDel x y) := by
      rw [← Real.logb_one]
      exact (Real.logb_le_logb (by norm_num) (by norm_num) (lt_of_lt_of_le (by norm_num) hlambda1)).2 hlambda1
    have hpos_y2 : 0 < y ^ 2 * (1 + 3 * x) / (1 - x) := by
      have hrew : (y ^ 2 * (1 + 3 * x) / (1 - x) : ℝ) = y ^ 2 * ((1 + 3 * x) / (1 - x)) := by ring
      rw [hrew]
      exact mul_pos (pow_pos hy 2) hu
    have hlog : Real.logb 2 (y ^ 2 * (1 + 3 * x) / (1 - x)) = 2 * Real.logb 2 y + Real.logb 2 ((1 + 3 * x) / (1 - x)) := by
      have hrew : (y ^ 2 * (1 + 3 * x) / (1 - x) : ℝ) = y ^ 2 * ((1 + 3 * x) / (1 - x)) := by ring
      rw [hrew, Real.logb_mul (ne_of_gt (pow_pos hy 2)) (ne_of_gt hu), Real.logb_pow 2 y 2]
      ring
    have hle : Real.logb 2 (y ^ 2 * (1 + 3 * x) / (1 - x)) ≤ Real.logb 2 (lambdaDel x y) :=
      (Real.logb_le_logb (by norm_num) hpos_y2 (lt_of_lt_of_le (by norm_num) hlambda1)).2 hlambda2
    have hA2 : 2 * Real.logb 2 y + Real.logb 2 ((1 + 3 * x) / (1 - x)) ≤ Real.logb 2 (lambdaDel x y) := by
      calc
        2 * Real.logb 2 y + Real.logb 2 ((1 + 3 * x) / (1 - x)) = Real.logb 2 (y ^ 2 * (1 + 3 * x) / (1 - x)) := hlog.symm
        _ ≤ Real.logb 2 (lambdaDel x y) := hle
    have hO : rdelObjective δ x y = 2 * Real.logb 2 (1 + y) - (1 - δ) * Real.logb 2 (lambdaDel x y) + 2 * δ * Real.logb 2 x := rfl
    have h1dposle : 0 ≤ 1 - δ := le_of_lt h1dpos
    have hXlt0 : Real.logb 2 x < 0 := by
      calc
        Real.logb 2 x < Real.logb 2 1 := Real.logb_lt_logb (by norm_num) hx hxlt1'
        _ = 0 := Real.logb_one
    rcases le_total 1 y with hy1 | hly
    · -- case 1 ≤ y
      have hLYle : Real.logb 2 (1 + y) - Real.logb 2 y ≤ 1 := by
        have hdiv : Real.logb 2 (1 + y) - Real.logb 2 y = Real.logb 2 ((1 + y) / y) := by
          rw [← Real.logb_div (ne_of_gt (by linarith [hy])) (ne_of_gt hy)]
        rw [hdiv]
        have hdiv2 : (1 + y) / y ≤ 2 := (div_le_iff₀ hy).2 (by linarith [hy1])
        have hpos : 0 < (1 + y) / y := div_pos (by linarith [hy]) hy
        have hle2 : Real.logb 2 ((1 + y) / y) ≤ Real.logb 2 2 :=
          (Real.logb_le_logb (by norm_num : 1 < (2 : ℝ)) hpos (by norm_num : 0 < (2 : ℝ))).2 hdiv2
        have h2 : Real.logb 2 2 = 1 := by norm_num
        rw [h2] at hle2
        exact hle2
      calc
        rdelObjective δ x y = 2 * Real.logb 2 (1 + y) - (1 - δ) * Real.logb 2 (lambdaDel x y) + 2 * δ * Real.logb 2 x := by
          rw [hO]
        _ ≤ 2 * Real.logb 2 (1 + y) - (1 - δ) * (2 * Real.logb 2 y + Real.logb 2 ((1 + 3 * x) / (1 - x))) + 2 * δ * Real.logb 2 x := by
          nlinarith [hA2, h1dposle]
        _ = 2 * (Real.logb 2 (1 + y) - Real.logb 2 y) + 2 * δ * (Real.logb 2 x + Real.logb 2 y) - (1 - δ) * Real.logb 2 ((1 + 3 * x) / (1 - x)) := by
          ring
        _ ≤ 2 * (Real.logb 2 (1 + y) - Real.logb 2 y) := by
          have h : 2 * δ * (Real.logb 2 x + Real.logb 2 y) - (1 - δ) * Real.logb 2 ((1 + 3 * x) / (1 - x)) ≤ 0 := by
            nlinarith [hXYlt0, hcpos, h1dposle, h0]
          linarith [h]
        _ ≤ 2 := by
          linarith [hLYle]
    · -- case y ≤ 1
      have hLle1 : Real.logb 2 (1 + y) ≤ 1 := by
        have h1py : 1 + y ≤ 2 := by linarith [hly]
        have hpos : 0 < 1 + y := by linarith [hy]
        have hle2 : Real.logb 2 (1 + y) ≤ Real.logb 2 2 :=
          (Real.logb_le_logb (by norm_num : 1 < (2 : ℝ)) hpos (by norm_num : 0 < (2 : ℝ))).2 h1py
        have h2 : Real.logb 2 2 = 1 := by norm_num
        rw [h2] at hle2
        exact hle2
      calc
        rdelObjective δ x y = 2 * Real.logb 2 (1 + y) - (1 - δ) * Real.logb 2 (lambdaDel x y) + 2 * δ * Real.logb 2 x := by
          rw [hO]
        _ ≤ 2 * Real.logb 2 (1 + y) + 2 * δ * Real.logb 2 x := by
          have hpos : 0 ≤ (1 - δ) * Real.logb 2 (lambdaDel x y) := mul_nonneg h1dposle hA0
          linarith [hpos]
        _ ≤ 2 := by
          have h2L : 2 * Real.logb 2 (1 + y) ≤ 2 := by linarith [hLle1]
          have h2dX : 2 * δ * Real.logb 2 x ≤ 0 := by
            nlinarith [show 0 < 2 * δ from by linarith [h0], hXlt0]
          linarith [h2L, h2dX]
  ⟩
end P2MHole03_a7615b8a

/-- The image of the objective of (2) over `Ddel` is bounded above, so
`RDel δ = sSup ...` is a genuine real supremum. -/
lemma eq33_objective_bdd (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    BddAbove ((fun p : ℝ × ℝ => rdelObjective δ p.1 p.2) '' Ddel) := by
  (first | exact P2MHole03_a7615b8a.solution δ h0 h1 | (apply P2MHole03_a7615b8a.solution <;> assumption))

/-- **(33)** (p. 15). For `0 < δ < 1/2`, the point `(x, y) = (δ, 1)` is feasible,
`λ^{(1)}_del(δ, 1) = 2(1 + δ)/(1 - δ) = 2(1 - δ²)/(1 - δ)²`, and
`R^{(1)}_del(δ) ≥ 1 + δ - 2h₂(δ) - (1 - δ) log₂(1 - δ²) > R_Lev(δ)`. -/
theorem solution (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    (δ, (1 : ℝ)) ∈ Ddel ∧
    lambdaDel δ 1 = 2 * (1 + δ) / (1 - δ) ∧
    2 * (1 + δ) / (1 - δ) = 2 * (1 - δ ^ 2) / (1 - δ) ^ 2 ∧
    1 + δ - 2 * WildeQIT.binaryEntropy δ - (1 - δ) * Real.logb 2 (1 - δ ^ 2) ≤ RDel δ ∧
    RLev δ < 1 + δ - 2 * WildeQIT.binaryEntropy δ - (1 - δ) * Real.logb 2 (1 - δ ^ 2) := by
  have hfeas : (δ, (1 : ℝ)) ∈ Ddel := by
    simp [Ddel]
    refine ⟨h0, ?_⟩
    linarith
  have hlam : lambdaDel δ 1 = 2 * (1 + δ) / (1 - δ) := by
    unfold lambdaDel
    field_simp [show 1 - δ ≠ 0 by linarith]
    ring
  have hlam2 : 2 * (1 + δ) / (1 - δ) = 2 * (1 - δ ^ 2) / (1 - δ) ^ 2 := by
    field_simp [show 1 - δ ≠ 0 by linarith]
    ring
  have hobj := eq33_objective_at_point δ h0 h1
  have hlt := eq33_log_term_neg δ h0 h1
  refine ⟨hfeas, hlam, hlam2, ?_, ?_⟩
  · rw [← hobj]
    change _ ≤ sSup ((fun p : ℝ × ℝ => rdelObjective δ p.1 p.2) '' Ddel)
    apply le_csSup
    · exact eq33_objective_bdd δ h0 h1
    · exact Set.mem_image_of_mem (fun p : ℝ × ℝ => rdelObjective δ p.1 p.2) hfeas
  · unfold RLev
    linarith
