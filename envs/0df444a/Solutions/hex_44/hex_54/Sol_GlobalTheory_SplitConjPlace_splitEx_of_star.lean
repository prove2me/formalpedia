-- Prove2me | solution 1 for GlobalTheory.SplitConjPlace.splitEx_of_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:49:49.041101+00:00
-- url     : https://prove2.me/submissions/ce485b77-cb9a-479c-b8bb-cc898b71b1e9

import Mathlib
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_0a.hex_fb.Def_ReciprocityTheory_Automorphisms_PlaceA
import Definitions.hex_5d.hex_04.Def_ReciprocityTheory_Automorphisms_InstMainA
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatum
import Theorems.hex_52.hex_7c.Thm_GlobalTheory_SplitConjPlace_eq_or_eq_conjPlE
import Theorems.hex_90.hex_c0.Thm_GlobalTheory_SplitConjPlace_splitEx_of
import Theorems.hex_06.hex_91.Thm_GlobalTheory_SplitConjPlace_exists_splitPlace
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
open Formalism.BasicNotions Formalism.L2 NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP
open GlobalTheory GlobalTheory.SplitConjPlace
variable {D : D7}
local notation "cO" => IsCMField.ringOfIntegersComplexConj D.host.E
local notation "Fp" => maximalRealSubfield D.host.E
namespace GlobalTheory.SplitConjPlace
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
end GlobalTheory.SplitConjPlace
