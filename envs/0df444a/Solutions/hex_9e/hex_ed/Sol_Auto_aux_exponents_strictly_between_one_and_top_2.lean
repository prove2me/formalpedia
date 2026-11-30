-- Prove2me | solution 2 for Auto.aux_exponents_strictly_between_one_and_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:20:47.19954+00:00
-- url     : https://prove2.me/submissions/f116beb6-71b8-4322-af69-d06fb70aabd2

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
theorem _root_.solution {n : ℕ}
    (p : Fin n → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hsum : (∑ i, ((p i)⁻¹).toReal) = 1 / 2)
    (hlower : ∀ I : Finset (Fin n), I.Nonempty →
      (2 : ℝ) ^ I.card / (2 : ℝ) ^ (n + 1) ≤ ∑ i ∈ I, ((p i)⁻¹).toReal) :
    ∀ i, 1 < p i ∧ p i < ∞ := by
  intro i
  have hsingle := hlower ({i} : Finset (Fin n)) (by simp)
  simp only [Finset.card_singleton, Finset.sum_singleton] at hsingle
  have hrecip_pos : 0 < ((p i)⁻¹).toReal := by
    apply lt_of_lt_of_le (show 0 < (2 : ℝ) ^ 1 / (2 : ℝ) ^ (n + 1) by positivity)
    exact hsingle
  have htop : p i ≠ ∞ := by
    intro htop
    simp [htop] at hrecip_pos
  constructor
  · apply lt_of_le_of_ne (hp i)
    intro hone
    have hterm_le : ((p i)⁻¹).toReal ≤ ∑ j, ((p j)⁻¹).toReal := by
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun j ↦ ((p j)⁻¹).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ i)
    rw [hsum] at hterm_le
    rw [← hone] at hterm_le
    norm_num at hterm_le
  · exact (lt_top_iff_ne_top.mpr htop)
end Auto
