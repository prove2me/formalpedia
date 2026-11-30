-- Prove2me | solution 1 for Auto.lower_endpointWeight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:06:57.701531+00:00
-- url     : https://prove2.me/submissions/9b2db9fc-9ff0-48af-9a0b-d1f04d18c27b

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_f7.hex_77.Thm_Auto_card_tailOf
public import Theorems.hex_f0.hex_61.Thm_Auto_sum_tail_endpointWeight
public import Theorems.hex_ac.hex_03.Thm_Auto_sum_endpointWeight_of_zero_mem
public import Theorems.hex_1e.hex_e4.Thm_Auto_card_tailOf_of_zero_mem
public import Theorems.hex_76.hex_3c.Thm_Auto_aux_packLpCMLM_apply
attribute [local simp] Auto.aux_packLpCMLM_apply



set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution : ∀ m : ℕ, 1 ≤ m →
    ∀ I : Finset (Fin m), I.Nonempty →
      2 ^ I.card ≤ ∑ i ∈ I, endpointWeight m i
  | 0, hm => by omega
  | 1, _ => by
    intro I hI
    have hIeq : I = Finset.univ := by
      apply Finset.eq_univ_of_card I
      apply Nat.le_antisymm (Finset.card_le_univ I)
      change 1 ≤ I.card
      have hpos := Finset.card_pos.mpr hI
      omega
    subst I
    norm_num [endpointWeight]
  | m + 2, _ => by
    intro I hI
    by_cases h0 : 0 ∈ I
    · let J : Finset (Fin (m + 1)) := tailOf (m + 1) I
      have hsumI :
          ∑ i ∈ I, endpointWeight (m + 2) i =
            2 ^ (m + 1) + ∑ i ∈ J, endpointWeight (m + 1) i := by
        exact sum_endpointWeight_of_zero_mem m I h0
      have hcardI : I.card = J.card + 1 := by
        exact card_tailOf_of_zero_mem m I h0
      by_cases hJ : J.Nonempty
      · have htail := solution (m + 1) (by omega) J hJ
        have hJcard : J.card ≤ m + 1 := by
          simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ J
        have hpow : 2 ^ J.card ≤ 2 ^ (m + 1) :=
          Nat.pow_le_pow_right (by omega) hJcard
        rw [hsumI, hcardI, pow_succ]
        calc
          2 ^ J.card * 2 = 2 ^ J.card + 2 ^ J.card := by omega
          _ ≤ 2 ^ (m + 1) + ∑ i ∈ J, endpointWeight (m + 1) i :=
            Nat.add_le_add hpow htail
      · have hJempty : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
        have htwo : 2 ≤ 2 ^ (m + 1) := by
          calc
            2 = 1 * 2 := by omega
            _ ≤ 2 ^ m * 2 := Nat.mul_le_mul_right 2 Nat.one_le_two_pow
            _ = 2 ^ (m + 1) := (pow_succ _ _).symm
        rw [hsumI, hcardI]
        simpa [hJempty] using htwo
    · let J : Finset (Fin (m + 1)) := tailOf (m + 1) I
      have herase : I.erase 0 = I := by
        ext i
        simp [h0]
      have hsumI :
          ∑ i ∈ I, endpointWeight (m + 2) i =
            ∑ i ∈ J, endpointWeight (m + 1) i := by
        rw [← herase, ← sum_tail_endpointWeight]
      have hcardI : I.card = J.card := by
        rw [← herase, ← card_tailOf]
      have hJ : J.Nonempty := by
        apply Finset.card_pos.mp
        rw [card_tailOf, herase]
        exact Finset.card_pos.mpr hI
      rw [hsumI, hcardI]
      exact solution (m + 1) (by omega) J hJ
end Auto
