-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_product_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:28:01.229604+00:00
-- url     : https://prove2.me/submissions/c181232b-baca-44af-b321-8eb147808681

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (p q : ℝ → ℂ) (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (A B : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hpbound : ∀ i : ℕ, i ≤ 2 → ∀ x : ℝ, ‖iteratedDeriv i p x‖ ≤ A)
    (hqbound : ∀ i : ℕ, i ≤ 2 → ∀ x : ℝ, ‖iteratedDeriv i q x‖ ≤ B) :
    ∀ m : ℕ, m ≤ 2 → ∀ x : ℝ,
      ‖iteratedDeriv m (p * q) x‖ ≤ (2 : ℝ) ^ m * A * B := by
  intro m hm x
  have hpAt : ContDiffAt ℝ (m : ℕ∞) p x := by
    apply (hp.of_le (m := (m : WithTop ℕ∞)) ?_).contDiffAt
    apply WithTop.coe_le_coe.mpr
    exact_mod_cast hm
  have hqAt : ContDiffAt ℝ (m : ℕ∞) q x := by
    apply (hq.of_le (m := (m : WithTop ℕ∞)) ?_).contDiffAt
    apply WithTop.coe_le_coe.mpr
    exact_mod_cast hm
  rw [iteratedDeriv_mul hpAt hqAt]
  calc
    ‖∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv i p x * iteratedDeriv (m - i) q x‖ ≤
        ∑ i ∈ Finset.range (m + 1),
          ‖(m.choose i : ℂ) * iteratedDeriv i p x * iteratedDeriv (m - i) q x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (A * B) := by
      apply Finset.sum_le_sum
      intro i hi
      have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hmi : m - i ≤ m := Nat.sub_le _ _
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc
        ↑(m.choose i) * ‖iteratedDeriv i p x‖ * ‖iteratedDeriv (m - i) q x‖ ≤
            ↑(m.choose i) * A * B := by
          gcongr
          · exact hpbound i (le_trans him hm) x
          · exact hqbound (m - i) (le_trans hmi hm) x
        _ = (m.choose i : ℝ) * (A * B) := by ring
    _ ≤ (2 : ℝ) ^ m * A * B := by
      interval_cases m <;> norm_num [Finset.sum_range_succ, Nat.choose] <;>
        ring_nf <;> exact le_rfl
end Auto
