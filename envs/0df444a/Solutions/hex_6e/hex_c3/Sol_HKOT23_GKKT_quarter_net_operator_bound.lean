-- Prove2me | solution 1 for HKOT23.GKKT.quarter_net_operator_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:04:12.911596+00:00
-- url     : https://prove2.me/submissions/453afc15-9458-4d7a-bc5b-cb904c634ce5

import Mathlib
import Theorems.hex_d5.hex_25.Thm_HKOT23_GKKT_unit_quadratic_perturbation
import Theorems.hex_98.hex_4f.Thm_HKOT23_TraceMoments_operator_norm_eigenvalues
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.GKKT



theorem exists_unit_quadratic_norm {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) :
    ∃ y : EuclideanSpace ℂ (Fin d), ‖y‖=1 ∧
      |(inner ℂ y ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) A) y)).re|=‖A‖ := by
  classical
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => |hA.eigenvalues i|) Finset.univ_nonempty
  have hmaxnorm : ‖hA.eigenvalues‖=|hA.eigenvalues i| := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      intro j
      exact hmax j (Finset.mem_univ _)
    · simpa only [Real.norm_eq_abs] using norm_le_pi_norm hA.eigenvalues i
  refine ⟨hA.eigenvectorBasis i,hA.eigenvectorBasis.norm_eq_one i,?_⟩
  have he : (inner ℂ (hA.eigenvectorBasis i) ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) A) (hA.eigenvectorBasis i))).re=
      hA.eigenvalues i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,Matrix.ofLp_toEuclideanCLM,dotProduct_comm]
    exact (hA.eigenvalues_eq i).symm
  rw [he,HKOT23.TraceMoments.operator_norm_eigenvalues A hA,hmaxnorm]



end HKOT23.GKKT

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian)
    (N : Set (EuclideanSpace ℂ (Fin d)))
    (hunit : ∀ z ∈ N, ‖z‖=1)
    (hcover : ∀ y : EuclideanSpace ℂ (Fin d), ‖y‖=1 → ∃ z ∈ N, ‖y-z‖ ≤ 1/4)
    (M : ℝ) (hM : ∀ z ∈ N, |(inner ℂ z ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) A) z)).re| ≤ M) :
    ‖A‖ ≤ 2*M := by
  obtain ⟨y,hy,heq⟩ := HKOT23.GKKT.exists_unit_quadratic_norm hd A hA
  obtain ⟨z,hz,hclose⟩ := hcover y hy
  have hpert := HKOT23.GKKT.unit_quadratic_perturbation (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) A) y z hy (hunit z hz)
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hpert
  have hb : |(inner ℂ y ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) A) y)).re| ≤
      |(inner ℂ z ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) A) z)).re|+
      |(inner ℂ y ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) A) y)).re-(inner ℂ z ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) A) z)).re| := by
    linarith [abs_sub_abs_le_abs_sub ((inner ℂ y ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) A) y)).re)
      ((inner ℂ z ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin d) A) z)).re)]
  have hsmall : 2*‖A‖*‖y-z‖ ≤ ‖A‖/2 := by nlinarith [norm_nonneg A]
  have hbound := hM z hz
  rw [heq] at hb
  linarith
