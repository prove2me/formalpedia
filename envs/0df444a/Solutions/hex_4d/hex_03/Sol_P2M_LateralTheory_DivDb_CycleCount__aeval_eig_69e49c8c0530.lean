-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_CycleCount__aeval_eig_69e49c8c0530
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:54:19.106799+00:00
-- url     : https://prove2.me/submissions/12d30e22-e00b-42f8-8640-17a56b090102

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_8c.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PowEig
import Definitions.hex_ed.hex_b1.Def_Development_EtaleCohomology_DivisorCycles_CycleCount2
import Theorems.hex_00.hex_fc.Thm_P2M_LateralTheory_DivDb_CycleCount__pow_eig_1ef2485255d8
import Theorems.hex_84.hex_de.Thm_UpperTheory_Reformulated_B_Qp8_pow_eig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.CycleCount₂
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}
namespace LateralTheory.DivDb.CycleCount₂
theorem _root_.solution (y : Mat C N) (l : C) (w : Fin N → C) (h : y *ᵥ w = l • w) (q : C[X]) :
    (aeval y q) *ᵥ w = q.eval l • w := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, eval_add, add_smul]
  | monomial n a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec,
      pow_eig y l w h, smul_smul, eval_monomial]
end LateralTheory.DivDb.CycleCount₂
