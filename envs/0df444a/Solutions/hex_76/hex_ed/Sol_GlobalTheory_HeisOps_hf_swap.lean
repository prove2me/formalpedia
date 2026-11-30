-- Prove2me | solution 1 for GlobalTheory.HeisOps.hf_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:47:17.561785+00:00
-- url     : https://prove2.me/submissions/8e949a68-8cc5-4c12-bac9-360e00796737

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
open GlobalTheory GlobalTheory.HeisOps
variable {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.HeisOps
theorem _root_.solution (h : Hm.IsHermitian) (x y : Fin g → ℂ) : hf Hm y x = conj (hf Hm x y) := by
  simp only [hf, map_sum, map_mul, Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : conj (Hm i j) = Hm j i := h.apply j i
  rw [e]; ring
end GlobalTheory.HeisOps
