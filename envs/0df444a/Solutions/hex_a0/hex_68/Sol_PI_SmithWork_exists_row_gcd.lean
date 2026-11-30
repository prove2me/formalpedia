-- Prove2me | solution 1 for PI.SmithWork.exists_row_gcd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:32:42.3165+00:00
-- url     : https://prove2.me/submissions/aeeb32d4-0275-41d6-b9a5-9bdb56e9bf0b

import Mathlib
import Definitions.hex_54.hex_82.Def_Formalism_PeriodIntegrals_SmithMat
import Definitions.hex_0a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_IsUnitOneAddVecMulVec
import Definitions.hex_d9.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmithNormalForm_ExistsMoveRow
import Theorems.hex_81.hex_a8.Thm_PI_SmithWork_blk_succ_succ
import Theorems.hex_2d.hex_c0.Thm_PI_SmithWork_blk_succ_zero
import Theorems.hex_6c.hex_6a.Thm_PI_SmithWork_blk_zero_succ
import Theorems.hex_8d.hex_8c.Thm_PI_SmithWork_blk_zero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.SmithWork.blk_succ_succ
attribute [local simp] PI.SmithWork.blk_succ_zero
attribute [local simp] PI.SmithWork.blk_zero_succ
attribute [local simp] PI.SmithWork.blk_zero_zero


section
namespace PI.SmithWork
open Matrix
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
section General
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private theorem sum_pairSingle_mul_eq_ite (i j : ι) (hij : i ≠ j) (x y z w : R) (p : ι) (v : ι → R) :
    ∑ r, (if p = i then Pi.single i x + Pi.single j y
      else if p = j then Pi.single i z + Pi.single j w else Pi.single p 1 : ι → R) r * v r =
      if p = i then x * v i + y * v j else if p = j then z * v i + w * v j else v p := by
  by_cases hpi : p = i
  · simp [hpi, Pi.single_apply, add_mul, Finset.sum_add_distrib, ite_mul]
  · by_cases hpj : p = j
    · simp [hpi, hpj, Ne.symm hij, Pi.single_apply, add_mul, Finset.sum_add_distrib, ite_mul]
    · simp [hpi, hpj, Pi.single_apply, ite_mul]
private theorem unit_lemma' (i j : ι) (hij : i ≠ j) (x y a' b' : R) (key : x * a' + y * b' = 1) :
    IsUnit (Matrix.of fun p => if p = i then Pi.single i x + Pi.single j y
      else if p = j then Pi.single i (-b') + Pi.single j a' else Pi.single p 1 : Matrix ι ι R) := by
  have h : (Matrix.of fun p => if p = i then Pi.single i x + Pi.single j y
      else if p = j then Pi.single i (-b') + Pi.single j a' else Pi.single p 1 : Matrix ι ι R) * (Matrix.of fun p => if p = i then Pi.single i a' + Pi.single j (-y)
      else if p = j then Pi.single i b' + Pi.single j x else Pi.single p 1 : Matrix ι ι R) = 1 := by
    ext p q
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [sum_pairSingle_mul_eq_ite i j hij x y (-b') a' p, Matrix.one_apply]
    by_cases hpi : p = i <;> by_cases hpj : p = j <;> by_cases hqi : q = i <;> by_cases hqj : q = j <;>
      simp_all [Pi.single_apply, Ne.symm hij] <;>
      first | ring1 | linear_combination key | (intro h; exact hqi h.symm) | (intro h; exact hqj h.symm) | (simp only [@eq_comm _ q p])
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse h)
end General
end PI.SmithWork
end

set_option autoImplicit false
open PI PI.SmithWork
open Matrix
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace PI.SmithWork
theorem _root_.solution (B : Matrix ι ι R) (i j c : ι) (hij : i ≠ j) (h0 : B i c ≠ 0) :
    ∃ U : Matrix ι ι R, IsUnit U ∧ (U * B) i c ∣ B i c ∧ (U * B) i c ∣ B j c := by
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (Ideal.span {B i c, B j c})).principal
  have ha : B i c ∈ (Submodule.span R {d} : Ideal R) := by
    rw [← hd]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hb : B j c ∈ (Submodule.span R {d} : Ideal R) := by
    rw [← hd]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hdm : d ∈ Ideal.span {B i c, B j c} := by
    rw [hd]; exact Submodule.mem_span_singleton_self d
  obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton'.mp hb
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp hdm
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ha'
    exact h0 ha'.symm
  have key : x * a' + y * b' = 1 := by
    apply mul_right_cancel₀ hd0
    rw [one_mul, add_mul, mul_assoc, mul_assoc, ha', hb', hxy]
  have hUB : ((Matrix.of fun p => if p = i then Pi.single i x + Pi.single j y
      else if p = j then Pi.single i (-b') + Pi.single j a' else Pi.single p 1 : Matrix ι ι R) * B) i c = d := by
    simp [Matrix.mul_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib, ite_mul, hxy]
  refine ⟨_, unit_lemma' i j hij x y a' b' key, ?_, ?_⟩
  · rw [hUB]; exact ⟨a', by rw [← ha', mul_comm]⟩
  · rw [hUB]; exact ⟨b', by rw [← hb', mul_comm]⟩
end PI.SmithWork
