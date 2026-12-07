-- Prove2me | solution 1 for UpperTheory.V.Ws.Chn.ent_ps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:52:24.956582+00:00
-- url     : https://prove2.me/submissions/7b8502af-fc30-4419-84e8-1d52859d745c

import Definitions.hex_b6.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_WMConjDiagonal
import Definitions.hex_16.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_ChainMap
import Definitions.hex_09.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ChainBetweenPairs
import Theorems.hex_27.hex_46.Thm_UpperTheory_V_Ws_Chn_ps_zero
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Chn
variable {O Γ k : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] [Field k] {Φ : Fr O Γ} {a : O →+* k}
namespace UpperTheory.V.Ws.Chn
theorem _root_.solution {P : PD Φ.ι Γ k} (h : Φ.IsRes a P) (hs : Supp nP P.r) : Ent P.r (-wPs) ↔ ∃ g, P.r g 2 0 ≠ 0 := by
  refine ⟨?_, fun ⟨g, hg⟩ => ⟨g, 2, 0, by decide, hg⟩⟩
  rintro ⟨g, i, j, hw, hg⟩
  have : i = 2 ∧ j = 0 ∨ i = 3 ∧ j = 1 := by clear hg; revert hw; revert i j; decide
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨g, hg⟩
  · exact ⟨g, fun h0 => hg (ps_zero h hs h0)⟩
end UpperTheory.V.Ws.Chn
