-- Prove2me | solution 1 for FourCubes.formula_of_zero_D
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:49:15.007516+00:00
-- url     : https://prove2.me/submissions/942bbb06-d4b3-470a-979a-5d469a9dbf0f

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward

set_option autoImplicit false


section

/-!
# The eleven-parameter four-cube formula

The forward formula is the one in the English v1.2 preprint. The definitions
follow its six linear forms and its four signed products. All evaluation uses
ring operations. The nonzero polynomial used for cancellation is distinct from
its value at a particular input, which is allowed to vanish.
-/

namespace FourCubes



namespace Eisenstein

variable {R : Type*} [CommRing R]





































end Eisenstein

open Eisenstein (conj generator lambda norm omega scalar)







namespace Quadruple

variable {R S : Type*}















end Quadruple



section Formula

variable {R : Type*} [CommRing R]




























































/-- Each zero norm makes the entire polynomial formula vanish. -/
theorem _root_.solution (p : Parameters ℤ) (hD : p.D = 0) :
    formula p = ⟨0,0,0,0⟩ := by
  have norm_zero (r s : ℤ) (h : norm r s = 0) : r = 0 ∧ s = 0 := by
    simp only [norm] at h
    have hr : r^2 = 0 := by nlinarith [sq_nonneg r,sq_nonneg s,sq_nonneg (r+s)]
    have hs : s^2 = 0 := by nlinarith [sq_nonneg r,sq_nonneg s,sq_nonneg (r+s)]
    exact ⟨mul_self_eq_zero.mp (by simpa [pow_two] using hr),mul_self_eq_zero.mp (by simpa [pow_two] using hs)⟩
  have h : p.d1 = 0 ∨ p.d2 = 0 ∨ p.d3 = 0 := by
    simpa only [Parameters.D,mul_eq_zero,or_assoc] using hD
  rcases h with h | h | h
  · obtain ⟨hr,hs⟩ := norm_zero _ _ h
    have h5 : (factors p).h5 = scalar 0 := by
      ext <;> simp [factors,lift,h,v1,hr,hs,line5,Eisenstein.scalar,Eisenstein.omega]
    have h6 : (factors p).h6 = scalar 0 := by
      ext <;> simp [factors,lift,h,v1,hr,hs,line6,Eisenstein.scalar,Eisenstein.omega,Eisenstein.conj]
    ext <;> simp [formula,products,Quadruple.scale,h5,h6,Eisenstein.scalar,Eisenstein.lambda,Eisenstein.conj]
  · obtain ⟨hr,hs⟩ := norm_zero _ _ h
    have h3 : (factors p).h3 = scalar 0 := by
      ext <;> simp [factors,lift,h,v2,hr,hs,line3,line1,Eisenstein.scalar,Eisenstein.omega,Eisenstein.conj]
    have h4 : (factors p).h4 = scalar 0 := by
      ext <;> simp [factors,lift,h,v2,hr,hs,line4,line1,Eisenstein.scalar,Eisenstein.omega,Eisenstein.conj]
    ext <;> simp [formula,products,Quadruple.scale,h3,h4,Eisenstein.scalar,Eisenstein.lambda,Eisenstein.conj]
  · obtain ⟨hr,hs⟩ := norm_zero _ _ h
    have h1 : (factors p).h1 = scalar 0 := by
      ext <;> simp [factors,lift,h,v3,hr,hs,line1,Eisenstein.scalar,Eisenstein.omega]
    have h2 : (factors p).h2 = scalar 0 := by
      ext <;> simp [factors,lift,h,v3,hr,hs,line2,line1,Eisenstein.scalar,Eisenstein.omega]
    ext <;> simp [formula,products,Quadruple.scale,h1,h2,Eisenstein.scalar,Eisenstein.lambda,Eisenstein.conj]

end Formula








































end FourCubes

end
