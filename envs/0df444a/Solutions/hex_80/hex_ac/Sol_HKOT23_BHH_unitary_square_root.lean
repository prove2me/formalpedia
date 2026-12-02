-- Prove2me | solution 1 for HKOT23.BHH.unitary_square_root
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:40:56.124675+00:00
-- url     : https://prove2.me/submissions/33969e06-04af-4b70-aba1-8c24389c8f3e

import Mathlib
section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.BHH

theorem complex_sqrt_square (z : ℂ) : Complex.sqrt z*Complex.sqrt z=z := by
  simpa only [Complex.sqrt,pow_two] using Complex.cpow_ofNat_inv_pow z 2



end HKOT23.BHH

end
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix.unitaryGroup I ℂ) :
    ∃ V : Matrix.unitaryGroup I ℂ,V*V=U := by
  classical
  letI : IsStarNormal U.val := isStarNormal_of_mem_unitary U.property
  have hc : ContinuousOn Complex.sqrt (spectrum ℂ U.val) :=
    U.val.finite_spectrum.continuousOn _
  let V := cfc Complex.sqrt U.val
  have hVV : V*V=U.val := by
    dsimp only [V]
    rw [← cfc_mul Complex.sqrt Complex.sqrt U.val hc hc]
    have he : (fun z : ℂ => Complex.sqrt z*Complex.sqrt z)=id := funext HKOT23.BHH.complex_sqrt_square
    rw [he,cfc_id ℂ U.val]
  have hV : V ∈ Matrix.unitaryGroup I ℂ := by
    apply (cfc_unitary_iff (p := IsStarNormal) Complex.sqrt U.val
      (show IsStarNormal U.val from inferInstance) hc).mpr
    intro z hz
    have hz1 : ‖z‖=1 := spectrum.norm_eq_one_of_unitary U.property hz
    have hw : ‖Complex.sqrt z‖=1 := by
      have hh := congrArg norm (HKOT23.BHH.complex_sqrt_square z)
      rw [norm_mul,hz1] at hh
      nlinarith [norm_nonneg (Complex.sqrt z)]
    have he : Complex.sqrt z*(starRingEnd ℂ) (Complex.sqrt z)=1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]
      norm_num
    change star (Complex.sqrt z)*Complex.sqrt z=1
    simpa only [starRingEnd_apply,mul_comm] using he
  refine ⟨⟨V,hV⟩,?_⟩
  exact Subtype.ext hVV
