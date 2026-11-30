-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.StepA.rankOne_mem_maximalCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:25:20.417866+00:00
-- url     : https://prove2.me/submissions/80cbe793-6023-486b-8f62-c3284b6bf17e

import Definitions.hex_0c.hex_f4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_Phi2
import Definitions.hex_a6.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_LastBasisZero
import Theorems.hex_ea.hex_35.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_ea_k_iff
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_rankOne_mem_unitary
import Theorems.hex_24.hex_84.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_rankOne_conjTranspose
import Theorems.hex_ed.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_last
import Theorems.hex_54.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_mp
import Theorems.hex_eb.hex_9e.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_lift_zero_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_last
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_mp
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.Xi.StepA.lift_zero_pos


section
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexConjugate ComplexOrder
namespace ReciprocityTheory.ChartRestriction.DS.Xi.StepA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
private theorem w0_mul_apply_zero (k r' : ℕ) (c : ℂ) (M : Mat k (1 + r')) (p q : Fin (2 * (1 + r') + k + 1))
    (hp : p.val = 0) : (w0 k r' c * M) p q = (star c)⁻¹ * M ⟨2 * (1 + r') + k, by omega⟩ q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨2 * (1 + r') + k, by omega⟩ : Fin (2 * (1 + r') + k + 1))]
  · congr 1
    simp only [w0, Fin.ext_iff, and_true, true_and, eq_self_iff_true]
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro l _ hl
    have hl' : l.val ≠ 2 * (1 + r') + k := fun h => hl (Fin.ext h)
    have : w0 k r' c p l = 0 := by
      simp only [w0, Fin.ext_iff, and_true, true_and, eq_self_iff_true]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
private theorem w0_mul_apply_last (k r' : ℕ) (c : ℂ) (M : Mat k (1 + r')) (p q : Fin (2 * (1 + r') + k + 1))
    (hp : p.val = 2 * (1 + r') + k) : (w0 k r' c * M) p q = c * M ⟨0, by omega⟩ q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * (1 + r') + k + 1))]
  · congr 1
    simp only [w0, Fin.ext_iff, and_true, true_and, eq_self_iff_true]
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro l _ hl
    have hl' : l.val ≠ 0 := fun h => hl (Fin.ext h)
    have : w0 k r' c p l = 0 := by
      simp only [w0, Fin.ext_iff, and_true, true_and, eq_self_iff_true]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
private theorem w0_mul_apply_of_middle (k r' : ℕ) (c : ℂ) (M : Mat k (1 + r')) (p q : Fin (2 * (1 + r') + k + 1))
    (hp0 : 0 < p.val) (hpN : p.val < 2 * (1 + r') + k) : (w0 k r' c * M) p q = M p q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single p]
  · have : w0 k r' c p p = 1 := by
      simp only [w0, Fin.ext_iff, and_true, true_and, eq_self_iff_true]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [this, one_mul]
  · intro l _ hl
    have hl' : l.val ≠ p.val := fun h => hl (Fin.ext h)
    have : w0 k r' c p l = 0 := by
      simp only [w0, Fin.ext_iff, and_true, true_and, eq_self_iff_true]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
private theorem weylMatrix_mul_weylMatrix_eq_one (k r' : ℕ) (d c : ℂ) (h1 : (star d)⁻¹ * c = 1) (h2 : d * (star c)⁻¹ = 1) :
    w0 k r' d * w0 k r' c = 1 := by
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  rw [Matrix.one_apply]
  by_cases hi0 : i.val = 0
  · rw [w0_mul_apply_zero k r' d _ i j hi0]
    simp only [w0, Fin.ext_iff, and_true, true_and, eq_self_iff_true]
    split_ifs <;> first | (exfalso; omega) | exact h1 | (simp; done)
  · by_cases hiN : i.val = 2 * (1 + r') + k
    · rw [w0_mul_apply_last k r' d _ i j hiN]
      simp only [w0, Fin.ext_iff, and_true, true_and, eq_self_iff_true]
      split_ifs <;> first | (exfalso; omega) | exact h2 | (simp; done)
    · rw [w0_mul_apply_of_middle k r' d _ i j (by omega) (by omega)]
      simp only [w0, Fin.ext_iff, and_true, true_and, eq_self_iff_true]
      split_ifs <;> first | (exfalso; omega) | rfl
end ReciprocityTheory.ChartRestriction.DS.Xi.StepA
end
end

set_option autoImplicit false
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexConjugate ComplexOrder
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi ReciprocityTheory.ChartRestriction.DS.Xi.StepA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace ReciprocityTheory.ChartRestriction.DS.Xi.StepA
theorem _root_.solution {k r' : ℕ} (hOSM : OneStepMem) {u : ℂ} (hu : ‖u‖ = 1) : w0 k r' u ∈ Kset k (1 + r') := by
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    exact zero_ne_one hu
  have hsu : star u * u = 1 := by
    first
      | (rw [Complex.star_def, Complex.conj_mul', hu]; norm_num)
      | (rw [Complex.star_def, RCLike.conj_mul, hu]; norm_num)
      | (rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]; norm_num)
  have hsi : star u⁻¹ = (star u)⁻¹ := by
    first
      | exact star_inv' u
      | exact star_inv₀ u
      | simp
  refine ea_k_iff.2 ⟨rankOne_mem_unitary hOSM hu0, ?_⟩
  rw [rankOne_conjTranspose]
  apply weylMatrix_mul_weylMatrix_eq_one
  · rw [hsi, inv_inv, hsu]
  · rw [← mul_inv, mul_comm, hsu, inv_one]
end ReciprocityTheory.ChartRestriction.DS.Xi.StepA
