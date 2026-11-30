-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45RectangularDoobV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:05:48.616037+00:00
-- url     : https://prove2.me/submissions/16316ae2-7834-4b23-8bee-f1039ca1413b

import Mathlib
import Theorems.hex_da.hex_95.Thm_Kyprianou_Ch04_exercise45RectangularMaxSubmartingaleV1
import Theorems.hex_3d.hex_6a.Thm_MeasureTheory_maximal_ineq_Lp_readable
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Use Doob in time on the submartingale formed by the maximum across cutoff indices, then use Doob in cutoff index at the terminal time. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F G : Filtration ℕ (inferInstance : MeasurableSpace Ω))
    (S : ℕ → ℕ → Ω → ℝ)
    (hF : ∀ j : ℕ, Martingale (fun i w => S i j w) F P)
    (hG : ∀ i : ℕ, Martingale (fun j w => S i j w) G P)
    (n m : ℕ) :
    eLpNorm (fun w => (Finset.range (n+1)).sup' Finset.nonempty_range_add_one
      (fun i => (Finset.range (m+1)).sup' Finset.nonempty_range_add_one
        (fun j => |S i j w|))) 2 P ≤
      4 * eLpNorm (S n m) 2 P := by
  let A : ℕ → Ω → ℝ := fun i w =>
    (Finset.range (m+1)).sup' Finset.nonempty_range_add_one (fun j => |S i j w|)
  have hA : Submartingale A F P :=
    Kyprianou.Ch04.exercise45RectangularMaxSubmartingaleV1 P F S hF m
  have hAnn (i : ℕ) (w : Ω) : 0 ≤ A i w := by
    apply le_trans (abs_nonneg (S i 0 w))
    exact Finset.le_sup' (fun j => |S i j w|) (Finset.mem_range.mpr (Nat.zero_lt_succ m))
  have hB : Submartingale (fun j w => |S n j w|) G P := by
    have eq : (fun j w => |S n j w|) =
        (fun j w => S n j w) ⊔ -(fun j w => S n j w) := by
      funext j w
      change |S n j w| = max (S n j w) (-S n j w)
      exact abs_eq_max_neg
    rw [eq]
    exact (hG n).submartingale.sup (hG n).neg.submartingale
  have h1 := MeasureTheory.maximal_ineq_Lp_readable (p := (2:ℝ)) hA hAnn
    (by norm_num) n
  have h2 := MeasureTheory.maximal_ineq_Lp_readable (p := (2:ℝ)) hB
    (fun j w => abs_nonneg _) (by norm_num) m
  have h1' : eLpNorm (fun w =>
      (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun i => A i w)) 2 P ≤
      2*eLpNorm (A n) 2 P := by
    norm_num at h1 ⊢
    exact h1
  have h2' : eLpNorm (A n) 2 P ≤ 2*eLpNorm (S n m) 2 P := by
    have he : eLpNorm (fun w => |S n m w|) 2 P = eLpNorm (S n m) 2 P := by
      simpa only [Real.norm_eq_abs] using (eLpNorm_norm (f := S n m) (p := 2) (μ := P))
    norm_num at h2 ⊢
    rw [he] at h2
    exact h2
  change eLpNorm (fun w =>
    (Finset.range (n+1)).sup' Finset.nonempty_range_add_one (fun i => A i w)) 2 P ≤ _
  calc
    _ ≤ 2*eLpNorm (A n) 2 P := h1'
    _ ≤ 2*(2*eLpNorm (S n m) 2 P) := by gcongr
    _ = 4*eLpNorm (S n m) 2 P := by rw [← mul_assoc]; norm_num
