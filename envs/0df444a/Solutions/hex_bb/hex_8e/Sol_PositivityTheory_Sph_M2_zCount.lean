-- Prove2me | solution 1 for PositivityTheory.Sph.M2.zCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:46:11.336431+00:00
-- url     : https://prove2.me/submissions/c1220f4d-f303-4d78-ba97-73aab4266a59

import Definitions.hex_be.hex_da.Def_Development_WeilBound_ThetaLifts_SphericalLattices_IndexComapOfCover
import Definitions.hex_1c.hex_bc.Def_Development_WeilBound_ThetaLifts_SphericalLattices_IntMFromBlocks
import Theorems.hex_2e.hex_f9.Thm_PositivityTheory_Sph_M2_ZC_conj_le
import Theorems.hex_41.hex_1c.Thm_PositivityTheory_Sph_M2_ZC_cover
import Theorems.hex_9d.hex_b2.Thm_PositivityTheory_Sph_M2_ZC_comap_eq
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_4c.hex_7f.Thm_PositivityTheory_Sph_M2_ZC_index_comap_of_cover
import Theorems.hex_cd.hex_f3.Thm_PositivityTheory_Sph_M2_ZC_relIndex_NA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2
namespace PositivityTheory.Sph.M2
theorem _root_.solution : ZCountSt := by
  intro L _ _ ϖ c q h m x hx
  refine ⟨ZC.conj_le h hx, ?_⟩
  show (((KPW L c m).map (MulAut.conj (zW L m x)).toMonoidHom).subgroupOf (KPW L c m)).index = q ^ (2 * m * m)
  rw [← ZC.index_comap_of_cover (ZC.nHom h m) _ (ZC.cover h hx), ZC.comap_eq h hx, AddSubgroup.index_toSubgroup]
  exact ZC.relIndex_NA h m
end PositivityTheory.Sph.M2
