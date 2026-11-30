-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Disc.eq_zero_of_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:24:50.464397+00:00
-- url     : https://prove2.me/submissions/8fa72a7d-eda4-44f6-9a44-5faf1465df61

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_ea.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_DiscreteSpecialLinearGroupRingOfIntegers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Disc
namespace PositivityTheory.KB.MomentRationality.Disc
theorem _root_.solution {L : Type} [Field L] [NumberField L] (a : 𝓞 L)
    (h : ∀ w : InfinitePlace L, w (a : L) < 1) : a = 0 := by
  classical
  by_contra ha
  have hn : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ a : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |Algebra.norm ℤ a| := Int.one_le_abs hn
    exact_mod_cast this
  have h2 := prod_eq_abs_norm (a : L)
  rw [← Algebra.coe_norm_int] at h2
  have h3 : ∏ w : InfinitePlace L, w (a : L) ^ w.mult < 1 := by
    obtain ⟨w0⟩ := (inferInstance : Nonempty (InfinitePlace L))
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w0)]
    have hp : ∏ w ∈ Finset.univ.erase w0, w (a : L) ^ w.mult ≤ 1 :=
      Finset.prod_le_one (fun w _ => pow_nonneg (apply_nonneg _ _) _)
        (fun w _ => pow_le_one₀ (apply_nonneg _ _) (h w).le)
    have hw0 : w0 (a : L) ^ w0.mult < 1 :=
      pow_lt_one₀ (apply_nonneg _ _) (h w0) InfinitePlace.mult_pos.ne'
    calc _ ≤ w0 (a : L) ^ w0.mult * 1 :=
          mul_le_mul_of_nonneg_left hp (pow_nonneg (apply_nonneg _ _) _)
      _ < 1 := by rw [mul_one]; exact hw0
  rw [h2] at h3
  push_cast at h3
  linarith
end PositivityTheory.KB.MomentRationality.Disc
