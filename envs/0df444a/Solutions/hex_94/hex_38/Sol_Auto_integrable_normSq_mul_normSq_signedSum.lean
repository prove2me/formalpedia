-- Prove2me | solution 1 for Auto.integrable_normSq_mul_normSq_signedSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:43:26.099146+00:00
-- url     : https://prove2.me/submissions/1bd590d6-08cf-419e-99d8-64882ce735ab

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_6a.hex_22.Thm_P2M_Auto_integrable_norm_mul__e11ffd23dd46
public import Theorems.hex_61.hex_a7.Thm_Auto_norm_signedSum_le_sum
public import Theorems.hex_8d.hex_96.Thm_Auto_aestronglyMeasurable_signedSum

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) (m : Fin N) :
    Integrable (fun x ↦ ‖f m x‖ ^ 2 * ‖signedSum f m x‖ ^ 2) μ := by
  have hbound : Integrable (fun x ↦ ∑ n, ∑ n',
      ‖f m x‖ * ‖f m x‖ * (‖f n x‖ * ‖f n' x‖)) μ :=
    integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun n' _ ↦
      integrable_norm_mul₄ hf m m n n'
  have hmeas : AEStronglyMeasurable
      (fun x ↦ ‖f m x‖ ^ 2 * ‖signedSum f m x‖ ^ 2) μ :=
    (((hf m).aestronglyMeasurable.norm).pow 2).mul
      (((aestronglyMeasurable_signedSum hf m).norm).pow 2)
  refine Integrable.mono' hbound hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hW := norm_signedSum_le_sum f m x
  have hexp : (∑ n, ∑ n', ‖f m x‖ * ‖f m x‖ * (‖f n x‖ * ‖f n' x‖))
      = ‖f m x‖ * ‖f m x‖ * (∑ n, ‖f n x‖) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hexp]
  have hsq := pow_le_pow_left₀ (norm_nonneg (signedSum f m x)) hW 2
  calc ‖f m x‖ ^ 2 * ‖signedSum f m x‖ ^ 2
      ≤ ‖f m x‖ ^ 2 * (∑ n, ‖f n x‖) ^ 2 := by gcongr
    _ = ‖f m x‖ * ‖f m x‖ * (∑ n, ‖f n x‖) ^ 2 := by ring
end Auto
