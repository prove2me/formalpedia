-- Prove2me | solution 1 for Formalism.HC.TiedAll.tiedWin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:38:11.17294+00:00
-- url     : https://prove2.me/submissions/9038e6cf-6a2b-47ae-b4b7-e400ca966498

import Definitions.hex_e9.hex_63.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopDefs
import Definitions.hex_d3.hex_f1.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_Window
import Definitions.hex_af.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopWin
import Theorems.hex_4b.hex_53.Thm_Formalism_HC_WinAll_windows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.HC
variable {Fam : ℝ → Type 1} (core : ∀ {eps : ℝ}, Fam eps → FamCore eps)
  (Tied : ∀ {eps : ℝ}, Fam eps → (eD eL K cHH eK CL x : ℝ) → Prop)
variable {TransportedAlt : Type} (P : ∀ {eps : ℝ}, Fam eps → TransportedAlt → Prop) (HypV : ∀ {eps : ℝ}, FamCore eps → Prop)
variable {core Tied P HypV}
namespace Formalism.HC
namespace TiedAll
theorem _root_.solution {Λ : Level} (h : TiedAll @core @Tied Λ) (la : ℝ) : ChebyshevInequalityAtWindowScale @core @Tied la Λ := by
  obtain ⟨eD, eL, ε₁, h1, h⟩ := h
  refine ⟨eD, eL, ε₁, h1, fun eps a b => ?_⟩
  obtain ⟨Fm, c, d, e⟩ := h eps a b
  exact ⟨Fm, c, d.windows la, e⟩
end TiedAll
end Formalism.HC
