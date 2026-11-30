-- Prove2me | solution 1 for LateralTheory.E.LeafSHSysPf.isLocalRing_of_cof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:33:51.196136+00:00
-- url     : https://prove2.me/submissions/70dd5dd9-4a6f-4913-8824-57c08600ee66

import Definitions.hex_5b.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBStalkPf
import Definitions.hex_31.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHSysPf
import Theorems.hex_20.hex_13.Thm_LateralTheory_E_LeafSHSysPf_unit_of_cof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafSHSysPf
open LateralTheory.E.E4 LateralTheory.E.LeafVanBStalkPf
namespace LateralTheory.E.LeafSHSysPf
theorem _root_.solution {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ CommRingCat.{0}) (c : Cocone D)
    (hc : IsColimit c) (hC : Cof D c) : IsLocalRing c.pt := by
  obtain ⟨Ω, _, _, ω, H⟩ := hC
  have key : ∀ a : c.pt, a ∈ nonunits c.pt → ω a = 0 := fun a ha => by
    by_contra h; exact ha (unit_of_cof D c hc ω H a h)
  have : Nontrivial c.pt := ω.domain_nontrivial
  refine IsLocalRing.of_nonunits_add (fun a b ha hb hab => ?_)
  have := hab.map ω
  rw [map_add, key a ha, key b hb, add_zero] at this
  exact not_isUnit_zero this
end LateralTheory.E.LeafSHSysPf
