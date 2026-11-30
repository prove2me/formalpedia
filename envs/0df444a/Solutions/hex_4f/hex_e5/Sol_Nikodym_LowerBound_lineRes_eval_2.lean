-- Prove2me | solution 2 for Nikodym.LowerBound.lineRes_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:05:45.856459+00:00
-- url     : https://prove2.me/submissions/8e1cd812-58b9-49ef-8161-7d4f2c46c0e9

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem solution (f : MvPolynomial (Fin d) K) (a : K) :
    (lineRes b v f).eval a = eval (b + a • v) f := by
  have h : ((Polynomial.aeval a).comp (lineRes b v) : MvPolynomial (Fin d) K →ₐ[K] K) =
      MvPolynomial.aeval (b + a • v) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, lineRes_X, MvPolynomial.aeval_X]
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have := congrArg (fun φ : MvPolynomial (Fin d) K →ₐ[K] K => φ f) h
  simpa [Polynomial.coe_aeval_eq_eval, MvPolynomial.coe_aeval_eq_eval] using this

