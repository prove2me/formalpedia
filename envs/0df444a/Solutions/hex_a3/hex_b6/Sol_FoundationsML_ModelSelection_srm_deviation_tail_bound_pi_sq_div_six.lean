-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_deviation_tail_bound_pi_sq_div_six
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:29:39.471119+00:00
-- url     : https://prove2.me/submissions/b5f16897-e3dc-448e-8834-362c91bf0520

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Definitions.hex_c7.hex_e5.Def_FoundationsML_ModelSelection_RademacherComplexity_v2
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex
import Theorems.hex_99.hex_3b.Thm_FoundationsML_ModelSelection_srm_deviation_event_least_index_eq
import Theorems.hex_a2.hex_c9.Thm_FoundationsML_ModelSelection_srm_per_class_event_pointwise_separable

open MeasureTheory FoundationsML.ModelSelection

namespace FoundationsML.ModelSelection.E45PIAux

/-- Union bound with the exact value `ζ(2) = π²/6`. -/
lemma union_bound_zeta_two {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Set Ω)
    (a : ℝ) (ha : 0 ≤ a)
    (hA : ∀ k : ℕ, 1 ≤ k → μ (A k)ᶜ ≤ ENNReal.ofReal (a / (k : ℝ) ^ 2)) :
    μ (⋂ k : ℕ, A (k + 1))ᶜ ≤ ENNReal.ofReal (Real.pi ^ 2 / 6 * a) := by
  have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
  have hsum' : Summable (fun n : ℕ => a * (1 / ((n : ℝ) + 1) ^ 2)) := h.summable.mul_left a
  rw [Set.compl_iInter]
  refine (measure_iUnion_le _).trans ?_
  calc ∑' k : ℕ, μ (A (k + 1))ᶜ ≤ ∑' k : ℕ, ENNReal.ofReal (a * (1 / ((k : ℝ) + 1) ^ 2)) := by
        apply ENNReal.tsum_le_tsum; intro k
        refine (hA (k + 1) (by omega)).trans (le_of_eq ?_)
        congr 1; push_cast; ring
    _ = ENNReal.ofReal (∑' k : ℕ, a * (1 / ((k : ℝ) + 1) ^ 2)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum').symm
    _ = ENNReal.ofReal (Real.pi ^ 2 / 6 * a) := by
        rw [tsum_mul_left, h.tsum_eq, mul_comm]

end FoundationsML.ModelSelection.E45PIAux

open FoundationsML.ModelSelection.E45PIAux in
theorem solution {X : Type*} [MeasurableSpace X] (D : Measure X)
    [IsProbabilityMeasure D] (c : X → ℝ) (hc : ∀ x, c x = 1 ∨ c x = -1) (hc_meas : Measurable c)
    (Hk : ℕ → Set (X → ℝ))
    (hHk : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, ∀ x, h x = 1 ∨ h x = -1)
    (hHk_meas : ∀ k, 1 ≤ k → ∀ h ∈ Hk k, Measurable h)
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1))
    (hsep : ∀ k, 1 ≤ k → ∃ H0 : Set (X → ℝ), H0.Countable ∧ H0 ⊆ Hk k ∧
      ∀ h ∈ Hk k, ∃ q : ℕ → (X → ℝ), (∀ n, q n ∈ H0) ∧
        ∀ x, Filter.Tendsto (fun n => q n x) Filter.atTop (nhds (h x)))
    (m : ℕ) (hm : 0 < m)
    (hHk_sup : ∀ k, 1 ≤ k →
      Measurable (fun S : Fin m → X => EmpiricalRademacherComplexity (Hk k) S))
    (ε : ℝ) (hε : 0 < ε) :
    Measure.pi (fun _ : Fin m => D) {S : Fin m → X | ∃ h, (∃ k, 1 ≤ k ∧ h ∈ Hk k) ∧
        ε < GeneralizationError D c h - (EmpiricalError S c h +
          RademacherComplexity D (Hk (LeastIndex Hk h)) m +
          Real.sqrt (Real.log (LeastIndex Hk h) / m))} ≤
      ENNReal.ofReal (Real.pi ^ 2 / 6 * Real.exp (-2 * m * ε ^ 2)) := by
  rw [srm_deviation_event_least_index_eq D c Hk hHk hNested m hHk_sup ε]
  set μ := Measure.pi (fun _ : Fin m => D) with hμ
  set ε' := 2 * ε with hε'
  have hε'0 : 0 < ε' := by positivity
  set A : ℕ → Set (Fin m → X) := fun k => {S | ∀ h ∈ Hk k, GeneralizationError D c h ≤
      EmpiricalError S c h + RademacherComplexity D (Hk k) m +
        (ε' / 2 + Real.sqrt (Real.log k / m))} with hA
  have hAk : ∀ k, 1 ≤ k →
      μ (A k)ᶜ ≤ ENNReal.ofReal (Real.exp (-((m : ℝ) * ε' ^ 2 / 2)) / (k : ℝ) ^ 2) := by
    intro k hk
    obtain ⟨H0, hH0c, hH0s, hH0d⟩ := hsep k hk
    by_cases hne : (Hk k).Nonempty
    · exact (srm_per_class_event_pointwise_separable D c hc hc_meas
        (Hk k) hne (hHk k hk) (hHk_meas k hk) H0 hH0c hH0s hH0d m hm k hk ε' hε'0).2
    · have : A k = Set.univ := by
        ext S; simp only [hA, Set.mem_setOf_eq, Set.mem_univ, iff_true]
        intro h hh; exact absurd ⟨h, hh⟩ hne
      rw [this]; simp
  have hU := union_bound_zeta_two μ A _ (Real.exp_pos _).le hAk
  have hx : -((m : ℝ) * ε' ^ 2 / 2) = -2 * m * ε ^ 2 := by rw [hε']; ring
  rw [hx] at hU
  refine le_trans (measure_mono ?_) hU
  intro S hS
  simp only [Set.mem_setOf_eq] at hS
  obtain ⟨k, hk, h, hh, hlt⟩ := hS
  simp only [Set.mem_compl_iff, Set.mem_iInter, not_forall]
  refine ⟨k - 1, ?_⟩
  rw [Nat.sub_add_cancel hk]
  simp only [hA, Set.mem_setOf_eq, not_forall, not_le]
  refine ⟨h, hh, ?_⟩
  rw [hε']; linarith
