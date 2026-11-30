-- Prove2me | solution 1 for PI.AmpRootHaarW.fvec_high
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:57:12.188295+00:00
-- url     : https://prove2.me/submissions/e2a63716-6361-4605-aceb-952968cbdcbd

import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_b7.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupHaar_MatEqZeroOfSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootHaarW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon PI.AmpRootJacW
variable {k r : ℕ}
namespace PI.AmpRootHaarW
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (a : Fin (r + 1)) (i : Fin (2 * r + k + 1))
    (hi : r + k < i.val) : fvec k r z a i = 0 := by
  unfold fvec
  split_ifs with h
  · unfold bvec
    rw [Pi.single_eq_of_ne]
    intro he
    have h' := congrArg Fin.val he
    have hv : (eI k r ⟨a.val, h⟩).val = a.val := rfl
    omega
  · exact hz i (Or.inr hi)
end PI.AmpRootHaarW
