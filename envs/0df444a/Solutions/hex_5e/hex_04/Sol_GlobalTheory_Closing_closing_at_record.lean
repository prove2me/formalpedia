-- Prove2me | solution 1 for GlobalTheory.Closing.closing_at_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:33:34.483544+00:00
-- url     : https://prove2.me/submissions/214bc75c-f3e7-47ab-a400-12a03b9b1657

import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_de.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultVTwistedDual
import Definitions.hex_0c.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotDRLOfTied
import Definitions.hex_27.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateTwistMultiplicationIntertwines
import Definitions.hex_1c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationLtOneIffNorm
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalFieldDegreeEqRamificationMulInertia
import Definitions.hex_28.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosingAtRecord
import Theorems.hex_5b.hex_be.Thm_GlobalTheory_BridgeInertia_inertEq
import Theorems.hex_e6.hex_ae.Thm_GlobalTheory_DualJump_dualJumpL
import Theorems.hex_12.hex_b2.Thm_GlobalTheory_Pass_potDRL_of_tied
import Theorems.hex_1c.hex_58.Thm_GlobalTheory_PcrisTwist_pcrisTensorL_of_tied
import Theorems.hex_e1.hex_c7.Thm_GlobalTheory_bridge_degW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf
open GlobalTheory GlobalTheory.Closing
namespace GlobalTheory.Closing
theorem _root_.solution : ∀ D : D7, DualJumpL D.loc ∧ PotDRL D.loc ∧ PcrisTensorL D.loc ∧
    PairedCharacterCondition.tieBr (D := D) ∧ InertEq D := by
  intro D
  have hT : ∀ (l : ℕ) [Fact (Nat.Prime l)], Nonempty (LocTied l (D.loc l) (D.locA l)) :=
    fun l _ => ⟨D.locT l⟩
  refine ⟨GlobalTheory.DualJump.dualJumpL D.loc D.locA hT, GlobalTheory.Pass.potDRL_of_tied D.loc D.locA hT,
    GlobalTheory.PcrisTwist.pcrisTensorL_of_tied D.loc D.locA hT, ?_, GlobalTheory.BridgeInertia.inertEq D⟩
  intro i w hw
  exact GlobalTheory.bridge_degW D.nbr i w hw
end GlobalTheory.Closing
