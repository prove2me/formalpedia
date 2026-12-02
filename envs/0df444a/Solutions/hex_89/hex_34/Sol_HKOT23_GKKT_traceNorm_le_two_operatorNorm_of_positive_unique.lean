-- Prove2me | solution 1 for HKOT23.GKKT.traceNorm_le_two_operatorNorm_of_positive_unique
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:38:05.052203+00:00
-- url     : https://prove2.me/submissions/e4f33541-3344-42bf-8230-f9e17c33a42e

import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_98.hex_4f.Thm_HKOT23_TraceMoments_operator_norm_eigenvalues
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.TraceMoments

theorem trace_power_eigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (q : ℕ) :
    (Matrix.trace (A^q)).re=∑ i, (hA.eigenvalues i)^q := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_pow]
  simp only [Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  simp [Matrix.diagonal_pow, Matrix.trace, Function.comp_def, ← Complex.ofReal_pow]









end HKOT23.TraceMoments

end
section
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT









theorem traceNorm_hermitian {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    WildeQIT.traceNorm A=∑ i, |hA.eigenvalues i| := by
  have heq : CFC.sqrt (A.conjTranspose*A)=cfc (fun x : ℝ => |x|) A := by
    change CFC.abs A=cfc (fun x : ℝ => |x|) A
    rw [CFC.abs_eq_cfcₙ_norm A hA.isSelfAdjoint,cfcₙ_eq_cfc (hf0 := by simp)]
    simp only [Real.norm_eq_abs]
  unfold WildeQIT.traceNorm
  rw [heq,hA.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  simp only [Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul]
  simp [Matrix.trace,Function.comp_def,Complex.re_sum]







end HKOT23.GKKT

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {d : ℕ}
    (D : Matrix (Fin d) (Fin d) ℂ) (hD : D.IsHermitian) (htrace : D.trace=0)
    (huniq : ∀ i j : Fin d, 0 < hD.eigenvalues i → 0 < hD.eigenvalues j → i=j) :
    WildeQIT.traceNorm D ≤ 2*‖D‖ := by
  classical
  have hsum : (∑ i, hD.eigenvalues i)=0 := by
    have h := HKOT23.TraceMoments.trace_power_eigenvalues D hD 1
    simpa only [pow_one,htrace,Complex.zero_re] using h.symm
  have hEig (i : Fin d) : hD.eigenvalues i ≤ ‖D‖ := by
    rw [HKOT23.TraceMoments.operator_norm_eigenvalues D hD]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm hD.eigenvalues i)
  have hmaxsum : (∑ i, max 0 (hD.eigenvalues i)) ≤ ‖D‖ := by
    by_cases hex : ∃ i, 0 < hD.eigenvalues i
    · obtain ⟨i,hi⟩ := hex
      have heq : (∑ j, max 0 (hD.eigenvalues j))=hD.eigenvalues i := by
        calc
          _ = max 0 (hD.eigenvalues i) := by
            apply Finset.sum_eq_single i
            · intro j _ hji
              apply max_eq_left
              by_contra! hj
              exact hji (huniq j i hj hi)
            · intro h
              exact (h (Finset.mem_univ i)).elim
          _ = _ := max_eq_right hi.le
      rw [heq]
      exact hEig i
    · push_neg at hex
      have hz : (∑ i, max 0 (hD.eigenvalues i))=0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact max_eq_left (hex i)
      rw [hz]
      exact norm_nonneg _
  rw [HKOT23.GKKT.traceNorm_hermitian D hD]
  have he (i : Fin d) : |hD.eigenvalues i|=2*max 0 (hD.eigenvalues i)-hD.eigenvalues i := by
    rcases le_or_gt 0 (hD.eigenvalues i) with hi | hi
    · rw [abs_of_nonneg hi,max_eq_right hi]; ring
    · rw [abs_of_neg hi,max_eq_left hi.le]; ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hsum,sub_zero]
  linarith
