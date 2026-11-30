-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.pb_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:03:27.070815+00:00
-- url     : https://prove2.me/submissions/f745b10a-4a80-4b5e-a63c-62d788e20c2b

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
variable (h : Y ⟶ Z) [IsOpenImmersion h]
namespace GlobalTheory.AmpleLocal
theorem _root_.solution (F' : Fn Y) : ∃ F, pb h F = F' := by
  have : ∀ z : Z, ∃ x : Z.presheaf.stalk z, ∀ y (e : z = h y), (h.stalkMap y).hom (e ▸ x) = F' y := fun z => by
    by_cases hz : ∃ y, h y = z
    · obtain ⟨y, rfl⟩ := hz
      obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso (h.stalkMap y)).2 (F' y)
      refine ⟨x, fun y' e => ?_⟩
      obtain rfl := h.isOpenEmbedding.injective e
      exact hx
    · exact ⟨0, fun y e => (hz ⟨y, e.symm⟩).elim⟩
  choose F hF using this
  exact ⟨F, funext fun y => hF (h y) y rfl⟩
end GlobalTheory.AmpleLocal
