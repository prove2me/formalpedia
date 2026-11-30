-- Prove2me | solution 1 for QEC.Coding.PeriodicCubical4.half_le_pathHeight_of_hasPrimalMembraneEndpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T05:14:46.269844+00:00
-- url     : https://prove2.me/submissions/abb064c5-1c2b-427d-ad91-832aeca4f6eb

import Definitions.hex_21.hex_7d.Def_QEC_Coding_FourDimensionalToricCode_MembraneSyndrome
import Definitions.hex_25.hex_08.Def_QEC_Coding_Stabilizer_PathEnergy
import Definitions.hex_68.hex_83.Def_QEC_Coding_FourDimensionalToricCode_EnergyBarrierLowerBound
import Theorems.hex_ce.hex_84.Thm_QEC_Coding_PeriodicCubical4_two_mul_primalLoopLength_le_btExcessEnergy
import Theorems.hex_28.hex_c3.Thm_QEC_Coding_PeriodicCubical4_exists_primal_large_defect_loop
import Theorems.hex_62.hex_92.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_btExcessEnergy_stateAt_le_pathHeight
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.PeriodicCubical4
open scoped Classical BigOperators
open PauliSymplectic
variable {L : Nat} [NeZero L] [Fact (1 < L)]
namespace QEC.Coding.PeriodicCubical4
theorem _root_.solution
    (γ : PauliErrorPath (ι := Plaquette L))
    (hendpoint : HasPrimalMembraneEndpoint γ) :
    L / 2 ≤ (toricHamiltonian (L := L)).pathHeight γ := by
  obtain ⟨n, hn, hloop⟩ := exists_primal_large_defect_loop γ hendpoint
  exact hloop.trans ((two_mul_primalLoopLength_le_btExcessEnergy
    (γ.stateAt n)).trans
      ((toricHamiltonian (L := L)).btExcessEnergy_stateAt_le_pathHeight
        γ n hn))
end QEC.Coding.PeriodicCubical4
