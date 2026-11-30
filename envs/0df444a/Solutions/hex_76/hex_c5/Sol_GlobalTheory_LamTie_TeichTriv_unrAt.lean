-- Prove2me | solution 1 for GlobalTheory.LamTie.TeichTriv.unrAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:26:20.715244+00:00
-- url     : https://prove2.me/submissions/a73b4ec8-1501-405e-878a-6c6d9aba8651

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotTeichTrivOfIsDelta
import Theorems.hex_cd.hex_8a.Thm_GlobalTheory_LamTie_unrAt_of_tameAt_of_teich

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
theorem _root_.solution (h : TeichTriv H χ) {w : HeightOneSpectrum (𝓞 H.E)} (hw : OverP H H.pde w ∨ OverP H H.pde' w) (ht : χ.TameAt w) :
    χ.UnrAt w := unrAt_of_tameAt_of_teich ht (h w hw)
end GlobalTheory.LamTie.TeichTriv
