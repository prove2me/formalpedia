-- Prove2me | solution 1 for Formalism.IndefR.Fock.IoExist.zero_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:59:11.286679+00:00
-- url     : https://prove2.me/submissions/0df447bd-181b-419f-b300-a7ba8a89cb8b

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
import Theorems.hex_90.hex_70.Thm_Formalism_IndefR_Fock_IoExist_le_card_of_antitone
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}
namespace Formalism.IndefR.Fock.IoExist
theorem _root_.solution {f : ℕ → ℕ} (hf : Antitone f) {L n : ℕ}
    (hc : ((Finset.range L).filter (fun i => f i ≠ 0)).card ≤ n) (h0 : ∀ i, L ≤ i → f i = 0) :
    ∀ i, n ≤ i → f i = 0 := by
  intro i hi
  by_contra h
  by_cases hiL : i < L
  · have := le_card_of_antitone hf hiL h
    omega
  · exact h (h0 i (by omega))
end Formalism.IndefR.Fock.IoExist
