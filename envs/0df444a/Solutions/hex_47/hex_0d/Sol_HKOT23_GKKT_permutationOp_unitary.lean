-- Prove2me | solution 1 for HKOT23.GKKT.permutationOp_unitary
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:13.206829+00:00
-- url     : https://prove2.me/submissions/b7fb5ced-b9f1-45e4-87a2-5ab3b2325e5a

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Mathlib
set_option autoImplicit false
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
theorem solution (d r : ℕ) (π : Equiv.Perm (Fin r)) :
    IncoherentPurity.Adaptive.permutationOp d r π ∈
      Matrix.unitaryGroup (Fin r → Fin d) ℂ := by
  classical
  have heq (a z : Fin r → Fin d) : a=z ∘ π.symm ↔ z=a ∘ π := by
    constructor
    · intro h
      funext q
      simpa [Function.comp_def] using (congrFun h (π q)).symm
    · intro h
      funext q
      simpa [Function.comp_def] using (congrFun h (π.symm q)).symm
  have hinj : Function.Injective (fun a : Fin r → Fin d => a ∘ π) := by
    intro a b h
    funext q
    simpa [Function.comp_def] using congrFun h (π.symm q)
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext a b
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,
    IncoherentPurity.Adaptive.permutationOp,heq,hinj.eq_iff,Matrix.one_apply,eq_comm]
