-- Prove2me | solution 1 for GlobalTheory.MomDual.hf_self_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:58:28.255316+00:00
-- url     : https://prove2.me/submissions/474a1edf-a134-4c47-a30a-03680e5f90a1

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_41.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDualBasisOfUnimodularLatticeAtPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Ker.JMB
open scoped ComplexConjugate ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.MomDual
variable {g : ℕ}
namespace GlobalTheory.MomDual
theorem _root_.solution {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.PosDef) {z : Fin g → ℂ} (hz : z ≠ 0) : hf Hm z z ≠ 0 := by
  have hx : star z ≠ 0 := by simpa using hz
  have h := hH.dotProduct_mulVec_pos hx
  have e : dotProduct (star (star z)) (Hm.mulVec (star z)) = hf Hm z z := by
    simp [hf, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [e] at h
  exact h.ne'
end GlobalTheory.MomDual
