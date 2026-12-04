-- Prove2me | solution 1 for PositivityTheory.Sph.out_cosT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:47:34.099798+00:00
-- url     : https://prove2.me/submissions/9a95db33-ec7d-4941-9f4f-8fdd458be746

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
    Quotient.out d ∈ P ∧ Quotient.out d ∈ dblK K x := by
  obtain ⟨p, hp, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := hd
  obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (P ⊓ K) (a * x * b)
  rw [hm]
  exact ⟨P.mul_mem hp m.2.1, a, ha, b * m, K.mul_mem hb m.2.2, by group⟩
end PositivityTheory.Sph
