-- Prove2me | solution 1 for Auto.normSq_phaseSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:32:57.998633+00:00
-- url     : https://prove2.me/submissions/6da91fdc-e03a-4ecf-ab99-167889eff443

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_0f.hex_87.Thm_Auto_eZ_add
public import Theorems.hex_b5.hex_64.Thm_Auto_conj_eZ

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
omit [MeasurableSpace α]
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (θ : ℝ) (x : α) :
    ‖phaseSum f θ x‖ ^ 2
      = ∑ n : Fin N, ∑ n' : Fin N,
          (eZ ((n : ℤ) - (n' : ℤ)) θ * (f n x * conj (f n' x))).re := by
  have hconj : ∀ n' : Fin N, conj (eZ ((n' : ℤ)) θ) = eZ (-(n' : ℤ)) θ :=
    fun n' ↦ conj_eZ _ _
  have hz : (‖phaseSum f θ x‖ ^ 2 : ℝ) = (phaseSum f θ x * conj (phaseSum f θ x)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hz, phaseSum, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n' _ ↦ ?_
  congr 1
  rw [map_mul, hconj n', show ((n : ℤ) - (n' : ℤ)) = (n : ℤ) + (-(n' : ℤ)) by ring, eZ_add]
  ring
end Auto
