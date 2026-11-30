-- Prove2me | solution 1 for GlobalTheory.LamTie.not_teichTriv_of_isDelta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:47:37.673622+00:00
-- url     : https://prove2.me/submissions/be88ba4b-283c-4894-94cd-3ad8079f29ae

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotTeichTrivOfIsDelta
import Theorems.hex_76.hex_c5.Thm_GlobalTheory_LamTie_TeichTriv_unrAt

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
namespace GlobalTheory.LamTie
theorem _root_.solution {p : ℕ} (hd : IsDelta (H := H) p χ) {w : HeightOneSpectrum (𝓞 H.E)} (hp : OverP H p w)
    (hw : OverP H H.pde w ∨ OverP H H.pde' w) : ¬ TeichTriv H χ := fun h => by
  have := (hd.ine w hp 1).1 fun x hx => by rw [pow_one, h.unrAt hw (hd.tame w) x hx]
  omega
end GlobalTheory.LamTie
