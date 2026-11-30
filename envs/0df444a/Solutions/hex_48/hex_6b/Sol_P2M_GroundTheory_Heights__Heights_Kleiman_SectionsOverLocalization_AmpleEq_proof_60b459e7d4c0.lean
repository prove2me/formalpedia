-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_AmpleEq_proof_60b459e7d4c0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:42:34.627267+00:00
-- url     : https://prove2.me/submissions/caa85d98-b8ff-42e2-937d-75193d076303

import Mathlib
import Definitions.hex_ce.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ObjectsAlt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_ae.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AmpleRingFiniteSt
import Definitions.hex_03.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAmpleByFiniteMapOfFinite
import Theorems.hex_a6.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_preimRing_subset_ampleRing_7ad1c4bf1f1c
import Theorems.hex_f7.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ampleRing_subset_preimRing_64117082578d
import Theorems.hex_b0.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isAmpleByFiniteMap_of_finite_5a687beb05b1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace AmpleEq
theorem _root_.solution (hfin : Kleiman.AmpleRingFinite.Statement) : AmpleEq.Statement := by
  intro S _ N Ω _ _ x Q n m s hgen hD
  obtain ⟨D⟩ := hD
  refine isAmpleByFiniteMap_of_finite Q n s hgen D fun j hj => ?_
  obtain ⟨r, b, hb, hsub⟩ := hfin S N Ω x Q D j hj
  exact ⟨r, b, fun l => ampleRing_subset_preimRing Q n s hgen D hj (hb l),
    (preimRing_subset_ampleRing Q n s hgen D hj).trans hsub⟩
end AmpleEq
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
