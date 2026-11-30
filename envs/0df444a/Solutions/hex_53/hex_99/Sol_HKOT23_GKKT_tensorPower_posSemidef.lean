-- Prove2me | solution 1 for HKOT23.GKKT.tensorPower_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-29T23:22:50.160274+00:00
-- url     : https://prove2.me/submissions/578c40ad-35e8-4bb9-afb4-36c98e234a08

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
set_option autoImplicit false
open scoped ComplexOrder
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (tensorPower)
theorem solution {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.PosSemidef) (r : ℕ) : (tensorPower A r).PosSemidef := by
  classical
  induction r with
  | zero =>
    have he : tensorPower A 0=1 := by ext i j; simp [tensorPower,Matrix.one_apply,Subsingleton.elim i j]
    rw [he]
    exact Matrix.PosSemidef.one
  | succ r ih =>
    let e := Fin.consEquiv (fun _ : Fin (r+1) => Fin d)
    have he : tensorPower A (r+1) = (Matrix.kronecker A (tensorPower A r)).submatrix e.symm e.symm := by
      ext i j
      simp [tensorPower,Matrix.kronecker_apply,Fin.prod_univ_succ,e,Fin.consEquiv,Fin.tail]
    rw [he]
    exact (hA.kronecker ih).submatrix _
