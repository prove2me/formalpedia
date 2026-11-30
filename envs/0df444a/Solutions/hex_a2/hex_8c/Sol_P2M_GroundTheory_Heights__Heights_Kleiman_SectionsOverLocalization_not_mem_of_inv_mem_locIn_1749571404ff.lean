-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_of_inv_mem_locIn_1749571404ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:59:50.432302+00:00
-- url     : https://prove2.me/submissions/a9622452-870d-49f9-b9bd-15ac0c3e292b

import Mathlib
import Definitions.hex_f7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraRest
import Definitions.hex_76.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMulMemAdjoinOfIsLocalization
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
import Definitions.hex_72.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelWithBaseLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts)
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (A : Subalgebra S Ω) (p : Ideal A) (hp : p.IsPrime) (b : A)
    (hb0 : (b : Ω) ≠ 0) (hb : (b : Ω)⁻¹ ∈ locIn A p) : b ∉ p := by
  have := hp
  obtain ⟨a, s, hs, e⟩ := (mem_locIn_iff A p _).mp hb
  intro hbp
  have hs0 : (s : Ω) ≠ 0 := fun h => hs (by rw [show s = 0 from Subtype.ext h]; exact p.zero_mem)
  have : s = a * b := Subtype.ext (by
    push_cast
    field_simp at e
    linear_combination e)
  exact hs (this ▸ p.mul_mem_left a hbp)
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
