-- Prove2me | solution 1 for HKOT23.tpeMomentMatrix_unitary
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-29T23:23:33.203132+00:00
-- url     : https://prove2.me/submissions/871fc4ee-db9e-4c1c-b758-6ef996f9364b

import Definitions.hex_0a.hex_1f.Def_HKOT23Verified_HKOT23MomentRepresentationNorm
import Definitions.hex_f7.hex_82.Def_HKOT23Verified_HKOT23TensorAlgebra
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (tensorPower)

theorem tensorPower_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (r : ℕ) :
    (tensorPower A r).conjTranspose=tensorPower A.conjTranspose r := by
  ext i j
  simp [tensorPower,Matrix.conjTranspose_apply,map_prod]



theorem tensorPower_unitary {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin d) ℂ) (r : ℕ) :
    tensorPower A r ∈ Matrix.unitaryGroup (Fin r → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose,tensorPower_conjTranspose,← tensorPower_mul]
  rw [← Matrix.star_eq_conjTranspose,hA.1,tensorPower_one]

end HKOT23.GKKT

namespace HKOT23





end HKOT23

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator
namespace HKOT23
end HKOT23
open HKOT23

theorem solution {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    tpeMomentMatrix (k := k) A ∈ Matrix.unitaryGroup (MomentIndex d k) ℂ := by
  have hbar : A.map star ∈ Matrix.unitaryGroup (Fin d) ℂ := Matrix.map_star_mem_unitaryGroup_iff.mpr hA
  have ht := Matrix.kronecker_mem_unitary (Matrix.kronecker_mem_unitary hA hbar)
    (Matrix.kronecker_mem_unitary (HKOT23.GKKT.tensorPower_unitary A hA k)
      (HKOT23.GKKT.tensorPower_unitary (A.map star) hbar k))
  have he : tpeMomentMatrix (k := k) A=
      (A.kronecker (A.map star)).kronecker
        ((IncoherentPurity.Adaptive.tensorPower A k).kronecker
          (IncoherentPurity.Adaptive.tensorPower (A.map star) k)) := by
    ext x y
    simp only [tpeMomentMatrix,Matrix.of_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.map_apply,
      IncoherentPurity.Adaptive.tensorPower,Finset.prod_mul_distrib]
  rw [he]
  exact ht
