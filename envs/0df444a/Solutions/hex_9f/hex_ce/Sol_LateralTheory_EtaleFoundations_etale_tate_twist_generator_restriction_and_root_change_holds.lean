-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_tate_twist_generator_restriction_and_root_change_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:04:19.917164+00:00
-- url     : https://prove2.me/submissions/19849b2d-114a-4799-b3d2-696a10b0a1b0

import Definitions.hex_5a.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistLocalGenerationAndRootCompatOfPart
import Definitions.hex_8d.hex_b0.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorRestrictionAndRootChangeH
import Theorems.hex_02.hex_6f.Thm_LateralTheory_EtaleFoundations_etale_tate_twist_generator_root_change_of_local_primitive_root_powers
import Theorems.hex_c7.hex_5b.Thm_LateralTheory_EtaleFoundations_GenIsoSurjRootPf_prim_root_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleTateTwistGeneratorRestrictionAndRootChange :=
  LateralTheory.EtaleFoundations.etale_tate_twist_generator_root_change_of_local_primitive_root_powers LateralTheory.EtaleFoundations.GenIsoSurjRootPf.prim_root_loc
end LateralTheory.EtaleFoundations
