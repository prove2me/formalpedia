-- Prove2me | solution 1 for GlobalTheory.LamTie.TeichTriv.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:17:54.144842+00:00
-- url     : https://prove2.me/submissions/9495f80b-0fee-495b-b96d-482aba6f7cc4

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotTeichTrivOfIsDelta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.LamTie
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
variable {H} {χ χ' : Formalism.L2.Host.HChar H.E}
open GlobalTheory.LamTie.TeichTriv
namespace GlobalTheory.LamTie.TeichTriv
theorem _root_.solution (h : TeichTriv H χ) : TeichTriv H χ⁻¹ := fun w hw x hx => by rw [HChar.loc_inv, h w hw x hx, inv_one]
end GlobalTheory.LamTie.TeichTriv
