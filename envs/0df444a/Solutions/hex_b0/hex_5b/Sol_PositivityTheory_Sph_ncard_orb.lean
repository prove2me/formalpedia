-- Prove2me | solution 1 for PositivityTheory.Sph.ncard_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:08:11.091584+00:00
-- url     : https://prove2.me/submissions/b292c0eb-e2d8-4ae7-b2b9-063e6a30e097

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
import Theorems.hex_2c.hex_bd.Thm_PositivityTheory_Sph_mem_map_conj
import Theorems.hex_db.hex_e1.Thm_PositivityTheory_Sph_mk_mul_mem
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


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
theorem _root_.solution (H : Subgroup G) (y : G) : (orb H y).ncard = (H.map (MulAut.conj y).toMonoidHom).relIndex H := by
  classical
  set M := H.map (MulAut.conj y).toMonoidHom with hM
  let Φ : H ⧸ M.subgroupOf H → G ⧸ H := fun q => ((((Quotient.out q : H) : G) * y : G) : G ⧸ H)
  have hinj : Function.Injective Φ := fun q q' e => by
    have e' := QuotientGroup.eq.1 e
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mem_map_conj]
    convert e' using 1
    group
  have hrange : Set.range Φ = orb H y := by
    ext c
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, (Quotient.out q).2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨((⟨a, ha⟩ : H) : H ⧸ M.subgroupOf H), ?_⟩
      obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (M.subgroupOf H) (⟨a, ha⟩ : H)
      have hm' : ((m : H) : G) ∈ M := Subgroup.mem_subgroupOf.1 m.2
      rw [mem_map_conj] at hm'
      change ((((Quotient.out ((⟨a, ha⟩ : H) : H ⧸ M.subgroupOf H) : H) : G) * y : G) : G ⧸ H) = _
      rw [hm, Subgroup.coe_mul, show a * ((m : H) : G) * y = a * y * (y⁻¹ * ((m : H) : G) * y) by group]
      exact mk_mul_mem _ hm'
  rw [← hrange, Set.ncard_range_of_injective hinj, Subgroup.relIndex, Subgroup.index_eq_card]
end PositivityTheory.Sph
