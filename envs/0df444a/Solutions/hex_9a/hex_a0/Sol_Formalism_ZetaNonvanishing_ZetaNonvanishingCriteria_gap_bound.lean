-- Prove2me | solution 1 for Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.gap_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:47:26.958857+00:00
-- url     : https://prove2.me/submissions/45db97ce-77b3-4dfb-aebb-55ed5b58e31f

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_bd.hex_af.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_PadicValNatFactorialLeReal
import Theorems.hex_87.hex_c1.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_sum_comp_le_factorial
import Theorems.hex_37.hex_53.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_sum_comp_le_window

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
open Polynomial
namespace Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
theorem _root_.solution (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (a S η b : ℕ) (R₁ R₂ : Finset ℤ)
    (hab : 2 * a + η ≤ b)
    (h1 : R₁ ⊆ Finset.Icc ((b : ℤ) - a + 1) b)
    (h2 : R₂ ⊆ Finset.Icc ((b : ℤ) + 1) ((b : ℤ) + S + a) ∪ Finset.Icc (1 - (η : ℤ)) ((η : ℤ) + a))
    (j₀ : ℤ) (hj₀ : j₀ ∈ R₁) :
    (((∑ j ∈ R₂, padicValInt ℓ (j₀ - j)) + ∑ j ∈ R₁.erase j₀, padicValInt ℓ (j₀ - j) : ℕ) : ℝ) ≤
      ((3 * a + S + 2 * η : ℕ) : ℝ) / ((ℓ : ℝ) - 1) + Real.logb ℓ ((b + η : ℕ) : ℝ) := by
  have hj := Finset.mem_Icc.mp (h1 hj₀)
  have h2' : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.out.two_le
  have hpos : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have hdisj : Disjoint R₂ (R₁.erase j₀) := by
    rw [Finset.disjoint_left]
    intro j hj2 hj1
    have := Finset.mem_Icc.mp (h1 (Finset.mem_of_mem_erase hj1))
    rcases Finset.mem_union.mp (h2 hj2) with h | h <;> have := Finset.mem_Icc.mp h <;> omega
  rw [← Finset.sum_union hdisj]
  have hmem : ∀ j ∈ R₂ ∪ R₁.erase j₀, j ≠ j₀ ∧
      ((1 - (η : ℤ) ≤ j ∧ j ≤ η + a) ∨ ((b : ℤ) - a + 1 ≤ j ∧ j ≤ b + S + a)) := by
    intro j hjA
    rcases Finset.mem_union.mp hjA with h | h
    · rcases Finset.mem_union.mp (h2 h) with h' | h' <;> have := Finset.mem_Icc.mp h' <;> omega
    · have hne := Finset.ne_of_mem_erase h
      have := Finset.mem_Icc.mp (h1 (Finset.mem_of_mem_erase h))
      omega
  set A := R₂ ∪ R₁.erase j₀ with hAdef
  rw [← Finset.sum_filter_add_sum_filter_not A (fun j => j ≤ (η : ℤ) + a),
    ← Finset.sum_filter_add_sum_filter_not (A.filter fun j => ¬ j ≤ (η : ℤ) + a)
      (fun j => j < j₀), Nat.cast_add, Nat.cast_add]
  have hfar := sum_comp_le_window ℓ (A.filter fun j => j ≤ (η : ℤ) + a) (fun j => j₀ - j)
    (by intro x _ y _ h; simp only at h; omega) (j₀ - η - a) (a + 2 * η) (b + η) (by
      intro j hjf
      obtain ⟨hjA, hjle⟩ := Finset.mem_filter.mp hjf
      have := hmem j hjA
      refine ⟨by omega, by push_cast; omega, by omega, ?_⟩
      rw [abs_le]; push_cast; constructor <;> omega)
  have hlo := sum_comp_le_factorial ℓ
    ((A.filter fun j => ¬ j ≤ (η : ℤ) + a).filter fun j => j < j₀) (fun j => j₀ - j)
    (by intro x _ y _ h; simp only at h; omega) (j₀ - ((b : ℤ) - a + 1)).toNat (by
      intro j hjf
      simp only [Finset.mem_filter] at hjf
      obtain ⟨⟨hjA, hjle⟩, hjlt⟩ := hjf
      have := hmem j hjA
      omega)
  have hsymm : ∑ j ∈ (A.filter fun j => ¬ j ≤ (η : ℤ) + a).filter (fun j => ¬ j < j₀),
      padicValInt ℓ (j₀ - j) =
      ∑ j ∈ (A.filter fun j => ¬ j ≤ (η : ℤ) + a).filter (fun j => ¬ j < j₀),
      padicValInt ℓ (j - j₀) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold padicValInt
    rw [← Int.natAbs_neg, neg_sub]
  have hhi := sum_comp_le_factorial ℓ
    ((A.filter fun j => ¬ j ≤ (η : ℤ) + a).filter fun j => ¬ j < j₀) (fun j => j - j₀)
    (by intro x _ y _ h; simp only at h; omega) ((b : ℤ) + S + a - j₀).toNat (by
      intro j hjf
      simp only [Finset.mem_filter] at hjf
      obtain ⟨⟨hjA, hjle⟩, hjlt⟩ := hjf
      have := hmem j hjA
      omega)
  rw [hsymm]
  have hnat : (a + 2 * η) + (j₀ - ((b : ℤ) - a + 1)).toNat + ((b : ℤ) + S + a - j₀).toNat ≤
      3 * a + S + 2 * η := by omega
  have key : ((a + 2 * η : ℕ) : ℝ) / ((ℓ : ℝ) - 1) +
      (((j₀ - ((b : ℤ) - a + 1)).toNat : ℕ) : ℝ) / ((ℓ : ℝ) - 1) +
      ((((b : ℤ) + S + a - j₀).toNat : ℕ) : ℝ) / ((ℓ : ℝ) - 1) ≤
      ((3 * a + S + 2 * η : ℕ) : ℝ) / ((ℓ : ℝ) - 1) := by
    rw [← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    exact_mod_cast hnat
  linarith
end Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
