-- Prove2me | solution 1 for GlobalTheory.T.depth_zero_inertia_of_langlands
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:11:00.370768+00:00
-- url     : https://prove2.me/submissions/3ae41557-6424-4492-bf51-ab76f1e741be

import Mathlib
import Definitions.hex_e1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroInertiaOfLanglands
import Definitions.hex_cf.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroTypeInertia_4c9c4d72e43f0fb4
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_de.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DepthZeroInertiaOfLanglandsStatement
import Theorems.hex_ff.hex_c0.Thm_GlobalTheory_DepthZeroBridge_depthZeroInertia_of_depthZeroTypeInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.Published.DepthZeroTypeInertia → GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.LocalLanglandsGL → GlobalTheory.Published.DepthZeroInertia := by
  first | exact @GlobalTheory.DepthZeroBridge.depthZeroInertia_of_depthZeroTypeInertia | exact GlobalTheory.DepthZeroBridge.depthZeroInertia_of_depthZeroTypeInertia | (intros; apply GlobalTheory.DepthZeroBridge.depthZeroInertia_of_depthZeroTypeInertia <;> assumption)
