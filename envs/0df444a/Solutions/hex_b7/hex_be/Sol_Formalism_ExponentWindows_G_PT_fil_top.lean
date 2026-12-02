-- Prove2me | solution 1 for Formalism.ExponentWindows.G.PT.fil_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:36:50.203502+00:00
-- url     : https://prove2.me/submissions/eb6ca0e8-aceb-4404-8fa1-73ff66b2ebac

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_16.hex_eb.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_fil_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.PT
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.PT
theorem _root_.solution (Fil : ℤ → Submodule LL D) (hF : IsFilt Fil) (a : ℤ)
    (h : ∀ u, u < a → Fil u = Fil (u + 1)) (u : ℤ) (hu : u ≤ a) : Fil u = ⊤ := by
  obtain ⟨lo, hlo⟩ := hF.2.1
  by_cases hul : u ≤ lo
  · exact top_le_iff.1 (hlo ▸ hF.1 hul)
  · have h1 := fil_const Fil (u - lo).toNat lo (fun v _ h2 => h v (by omega))
    have h2 : lo + ((u - lo).toNat : ℤ) = u := by omega
    rw [h2, hlo] at h1
    exact h1.symm
end Formalism.ExponentWindows.G.PT
