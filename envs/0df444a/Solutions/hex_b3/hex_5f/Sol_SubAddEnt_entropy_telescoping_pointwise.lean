-- Prove2me | solution 1 for SubAddEnt.entropy_telescoping_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:52:10.758793+00:00
-- url     : https://prove2.me/submissions/4f7a9cae-67db-49da-87db-a2784b3663ac

import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition
import Theorems.hex_96.hex_d4.Thm_SubAddEnt_condExpFirstK_last

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
namespace SubAddEnt
theorem _root_.solution (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω) :
    f x * (log (f x) - log (∫ z, f z ∂μˢ)) =
    ∑ i : Fin n, f x * (log (condExpFirstK (μs := μs) i.succ f x) -
                        log (condExpFirstK (μs := μs) i.castSucc f x)) := by
  -- Factor out f x from the sum
  rw [← Finset.mul_sum]
  congr 1
  -- Define g : ℕ → ℝ for the telescoping (extended with 0 outside [0, n])
  let g : ℕ → ℝ := fun k =>
    if h : k ≤ n then log (condExpFirstK (μs := μs) ⟨k, Nat.lt_succ_of_le h⟩ f x) else 0
  -- The sum ∑_{i=0}^{n-1} (g(i+1) - g(i)) = g(n) - g(0) by Finset.sum_range_sub
  have hg_tele : ∑ i ∈ Finset.range n, (g (i + 1) - g i) = g n - g 0 :=
    Finset.sum_range_sub g n
  -- Convert Fin sum to range sum
  have hsum_convert : ∑ i : Fin n, (log (condExpFirstK (μs := μs) i.succ f x) -
                                     log (condExpFirstK (μs := μs) i.castSucc f x)) =
      ∑ i ∈ Finset.range n, (g (i + 1) - g i) := by
    -- First show each term equals g (↑i + 1) - g ↑i
    have hterm : ∀ i : Fin n, log (condExpFirstK (μs := μs) i.succ f x) -
                               log (condExpFirstK (μs := μs) i.castSucc f x) =
                              g (↑i + 1) - g ↑i := by
      intro i
      simp only [g]
      have hi1 : ↑i + 1 ≤ n := i.isLt
      have hi0 : (i : ℕ) ≤ n := Nat.le_of_lt i.isLt
      simp only [hi1, hi0, dite_true]
      congr
    -- Rewrite using hterm, then apply Fin.sum_univ_eq_sum_range
    simp only [hterm]
    exact Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) n
  rw [hsum_convert, hg_tele]
  -- Simplify g(n) and g(0) using boundary lemmas
  simp only [g, le_refl, dite_true, Nat.zero_le]
  have hgn : log (condExpFirstK (μs := μs) ⟨n, Nat.lt_succ_self n⟩ f x) = log (f x) := by
    congr 1
    have : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [this, condExpFirstK_last]
  have hg0 : log (condExpFirstK (μs := μs) ⟨0, Nat.zero_lt_succ n⟩ f x) = log (∫ z, f z ∂μˢ) := by
    congr 1
  rw [hgn, hg0]
end SubAddEnt
