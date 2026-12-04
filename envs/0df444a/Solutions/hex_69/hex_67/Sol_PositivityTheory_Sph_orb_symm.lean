-- Prove2me | solution 1 for PositivityTheory.Sph.orb_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:08:14.98432+00:00
-- url     : https://prove2.me/submissions/964a039b-71bf-4272-81ce-78f60e8d1e41

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
import Theorems.hex_db.hex_e1.Thm_PositivityTheory_Sph_mk_mul_mem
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
theorem _root_.solution (H : Subgroup G) {d e : G ⧸ H} (h : e ∈ orb H (Quotient.out d)⁻¹) : d ∈ orb H (Quotient.out e)⁻¹ := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul H (a * (Quotient.out d)⁻¹)
  refine ⟨m, m.2, ?_⟩
  rw [hm, show (m : G) * (a * (Quotient.out d)⁻¹ * m)⁻¹ = Quotient.out d * a⁻¹ by group, mk_mul_mem _ (H.inv_mem ha),
    QuotientGroup.out_eq']
end PositivityTheory.Sph
