-- Prove2me | solution 1 for PositivityTheory.Sph.orb_sub_cosT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:57:52.195531+00:00
-- url     : https://prove2.me/submissions/59646df1-061f-41d1-94c3-9d46a3d6ca60

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
import Theorems.hex_b1.hex_a4.Thm_PositivityTheory_Sph_out_cosT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
variable {G : Type} [Group G]
namespace PositivityTheory.Sph
theorem _root_.solution {P K : Subgroup G} {x : G} {d : G ⧸ (P ⊓ K)} (hd : d ∈ cosT P K x) :
    orb (P ⊓ K) (Quotient.out d)⁻¹ ⊆ cosT P K x⁻¹ := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨h1, b, hb, c, hc, e⟩ := out_cosT hd
  refine ⟨_, P.mul_mem ha.1 (P.inv_mem h1), ⟨a * c⁻¹, K.mul_mem ha.2 (K.inv_mem hc), b⁻¹, K.inv_mem hb, ?_⟩, rfl⟩
  rw [e]
  group
end PositivityTheory.Sph
