-- Prove2me | solution 1 for HKOT23.GKKT.density_leading_eigenvalue_exists
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:34:12.561063+00:00
-- url     : https://prove2.me/submissions/85595350-7970-4715-920a-f758335004c5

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
set_option autoImplicit false
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
theorem solution {d : ℕ} (hd : 0 < d)
    (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosSemidef) (htrace : σ.trace=1) :
    ∃ i : Fin d, (∀ j, hσ.isHermitian.eigenvalues j ≤ hσ.isHermitian.eigenvalues i) ∧
      0 < hσ.isHermitian.eigenvalues i ∧ hσ.isHermitian.eigenvalues i ≤ 1 ∧
      ‖σ‖=hσ.isHermitian.eigenvalues i := by
  classical
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ hσ.isHermitian.eigenvalues Finset.univ_nonempty
  have hnorm : ‖σ‖=hσ.isHermitian.eigenvalues i := by
    rw [HKOT23.TraceMoments.operator_norm_eigenvalues σ hσ.isHermitian]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (hσ.eigenvalues_nonneg i)).mpr
      intro j
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hσ.eigenvalues_nonneg j)] using hmax j (Finset.mem_univ j)
    · simpa only [Real.norm_eq_abs,abs_of_nonneg (hσ.eigenvalues_nonneg i)] using
        norm_le_pi_norm hσ.isHermitian.eigenvalues i
  have hne : σ ≠ 0 := by
    intro h
    rw [h,Matrix.trace_zero] at htrace
    norm_num at htrace
  have hsum : (∑ j, hσ.isHermitian.eigenvalues j)=1 := by
    simpa only [pow_one,htrace,Complex.one_re] using
      (HKOT23.TraceMoments.trace_power_eigenvalues σ hσ.isHermitian 1).symm
  have hi1 : hσ.isHermitian.eigenvalues i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hσ.eigenvalues_nonneg j) (Finset.mem_univ i)
  refine ⟨i,fun j => hmax j (Finset.mem_univ j),?_,hi1,hnorm⟩
  rw [← hnorm]
  exact norm_pos_iff.mpr hne
