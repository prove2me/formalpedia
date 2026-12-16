-- Prove2me | solution 1 for GlobalTheory.PolFan.OrbMark.pullAdd_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:41:21.64327+00:00
-- url     : https://prove2.me/submissions/58e83d03-cebe-4c73-af53-d4b611e105f4

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_2a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullAddInjective
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.OrbMark
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
namespace GlobalTheory.PolFan.OrbMark
theorem _root_.solution {f : X →+ Y} (hf : Function.Surjective f) : Function.Injective (pullAdd f) :=
  fun u u' h => LinearMap.ext₂ fun a b => by
    obtain ⟨a, rfl⟩ := hf a
    obtain ⟨b, rfl⟩ := hf b
    exact LinearMap.congr_fun₂ h a b
end GlobalTheory.PolFan.OrbMark
