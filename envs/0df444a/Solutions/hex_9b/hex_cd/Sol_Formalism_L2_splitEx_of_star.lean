-- Prove2me | solution 1 for Formalism.L2.splitEx_of_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:46:42.02542+00:00
-- url     : https://prove2.me/submissions/7ffb4427-863d-47e1-8aa9-ec163c366c15

import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_5d.hex_04.Def_ReciprocityTheory_Automorphisms_InstMainA
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_fa.hex_eb.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverSplit
import Theorems.hex_a1.hex_52.Thm_Formalism_L2_eq_or_eq_conjPlE
import Theorems.hex_65.hex_ec.Thm_Formalism_L2_splitEx_of
import Theorems.hex_d1.hex_f9.Thm_Formalism_L2_exists_splitPlace
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP
open Formalism Formalism.L2
variable {D : D7}
local notation "cO" => IsCMField.ringOfIntegersComplexConj D.host.E
local notation "Fp" => maximalRealSubfield D.host.E
namespace Formalism.L2
theorem _root_.solution (hstar : ∀ x : D.host.E, D.host.conj x = IsCMField.complexConj D.host.E x) : SplitEx D := by
  refine splitEx_of hstar fun v₀ ⟨w, w', hne, hw, hw'⟩ => ?_

  have key : ∃ x0 ∈ w.asIdeal, cO x0 ∉ w.asIdeal := by
    rcases eq_or_eq_conjPlE w w' (hw'.trans hw.symm) with h | h
    · exact absurd h.symm hne
    · by_contra hall
      push Not at hall
      apply hne
      rw [h]
      ext1
      refine le_antisymm (fun x hx => hall x hx) ?_
      exact w.isMaximal.eq_of_le (conjPlE w).isPrime.ne_top (fun x hx => hall x hx) ▸ le_refl _
  obtain ⟨x0, hx0, hc0⟩ := key
  obtain ⟨s, hs⟩ := exists_splitPlace w x0 hx0 hc0
  refine ⟨s, hs.trans ?_⟩
  exact HeightOneSpectrum.ext hw
end Formalism.L2
