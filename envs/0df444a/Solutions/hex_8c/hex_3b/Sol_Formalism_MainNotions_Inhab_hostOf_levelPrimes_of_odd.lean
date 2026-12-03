-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.hostOf_levelPrimes_of_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:02:33.802355+00:00
-- url     : https://prove2.me/submissions/3f32a36c-3a43-4f7f-abde-784911d5956e

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Theorems.hex_fd.hex_47.Thm_Formalism_MainNotions_Inhab_hostOf_levelPrimes
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
open scoped Pointwise
attribute [instance] Arith.instField Arith.instNF
variable {s B : ℕ} (A : Arith B (4 * (2 * s + 15) * 9 + 1))
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (u0 : (Rt s).A) {T : ℕ} (Lw : ℕ) (hT : Odd T) :
    (hostOf A u0 T Lw).levelPrimes = {31, 61, A.g0, A.g1, T} := by
  have hc : Nat.Coprime T 16 := Nat.Coprime.pow_right 4 (Nat.coprime_two_right.2 hT)
  rw [hostOf_levelPrimes, Finset.filter_singleton, if_pos hc]
  ext p
  simp [or_assoc]
end Formalism.MainNotions.Inhab
