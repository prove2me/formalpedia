-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nuPart_of_Ent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:08:21.709318+00:00
-- url     : https://prove2.me/submissions/821bb103-b8b5-4a3a-8b92-c04425777764

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution {D : D7} (E : Ent D) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (z : OrbitPlaces.Pl D) :
    ∃ f : ℕ → ℕ, Antitone f ∧
      ∀ r, ((f r : ℕ) : ℝ) = if r < D.R.N i then DV.nuRow D u (i + 1) (tauPl D z) r else 0 :=
  ⟨(E.nu u i z).rowLen, fun a b hab => (E.nu u i z).rowLen_anti a b hab, E.nu_row u i hi z⟩
end Formalism.MainNotions.DIV.Inh
