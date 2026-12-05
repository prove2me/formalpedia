-- Prove2me | solution 1 for GlobalTheory.SteepMult.TLie.factorOp_commutator
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:09:57.719348+00:00
-- url     : https://prove2.me/submissions/1ecd01ab-ac09-4d70-841d-013b73bd9436

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieAction
import Theorems.hex_35.hex_cf.Thm_GlobalTheory_SteepMult_TLie_adCoeff_commutator
import Theorems.hex_b9.hex_0c.Thm_GlobalTheory_SteepMult_TLie_factorOp_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.TLie
variable {R S : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
theorem solution (k : ℕ) (i : Fin k) {Y Z : Mat R S} (hY : IsKC Y) (hZ : IsKC Z) :
    (factorOp k i (Y * Z - Z * Y) : Module.End ℂ ((Fin k → NC R S) → W)) =
      factorOp k i Y * factorOp k i Z - factorOp k i Z * factorOp k i Y := by
  refine LinearMap.ext fun Ψ => funext fun g => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, factorOp_apply,
    Function.update_self, Function.update_idem, adCoeff_commutator hY hZ, sub_smul, Finset.sum_sub_distrib,
    Finset.sum_smul, Finset.smul_sum, mul_smul]
  congr 1 <;> exact Finset.sum_comm
