-- Prove2me | solution 1 for GlobalTheory.Cris.SmallDescent.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:44:45.400421+00:00
-- url     : https://prove2.me/submissions/81ca4c4d-8d78-4a43-9c05-4103445669e7

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Theorems.hex_03.hex_3c.Thm_GlobalTheory_Cris_SmallDescent_Gen_map
import Theorems.hex_c9.hex_46.Thm_GlobalTheory_Cris_SmallDescent_Gen_sep
import Theorems.hex_f1.hex_48.Thm_GlobalTheory_Cris_SmallDescent_Gen_glue
import Theorems.hex_10.hex_de.Thm_GlobalTheory_Cris_SmallDescent_isSmall_of_hom
import Theorems.hex_af.hex_e9.Thm_GlobalTheory_Cris_SmallDescent_exists_gen
import Theorems.hex_e6.hex_26.Thm_GlobalTheory_Cris_SmallDescent_sep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}
variable {K : Type} {U : K → X.Opens}
namespace GlobalTheory.Cris.SmallDescent
theorem _root_.solution (hU : ⨆ i, U i = ⊤) {T : Thick κ s}
    (g : ∀ (S : Thick κ s) (_ : T ⟶ S), IsSmall κ s U S → S.B)
    (hg : ∀ (S S' : Thick κ s) (a : T ⟶ S) (u : S ⟶ S') h h', u.φ (g S a h) = g S' (a ≫ u) h') :
    ∃ t : T.B, ∀ S a h, a.φ t = g S a h := by
  obtain ⟨ι, _, b, hb, hs⟩ := exists_gen hU T
  obtain ⟨t, ht⟩ := hb.glue (fun S a h ↦ g S a (hs S a h)) fun S S' a u _ _ ↦ hg S S' a u _ _
  refine ⟨t, fun S a h ↦ (hb.map a).sep fun S' u hu ↦ ?_⟩
  rw [hg S S' a u h (isSmall_of_hom u h), ← ht S' (a ≫ u) hu, Thick.comp_φ]
end GlobalTheory.Cris.SmallDescent
