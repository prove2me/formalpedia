-- Prove2me | solution 1 for GlobalTheory.EigWhole.ramModel_constLattices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T11:27:02.032115+00:00
-- url     : https://prove2.me/submissions/63326d9c-24fb-4b17-8c7b-12ed050f41b4

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
import Definitions.hex_e0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamModelOfHypotheses
import Definitions.hex_ba.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamModelConstLattices
import Theorems.hex_41.hex_3e.Thm_GlobalTheory_EigWhole_ramModel_of_hypotheses


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Published
open GlobalTheory GlobalTheory.EigWhole
namespace GlobalTheory.EigWhole
theorem _root_.solution : Hypotheses2 → HypothesesH → RegularAlteration → ScholzeWeinsteinB → PrismaticDieudonnePerfd →
    RamModel :=
  ramModel_of_hypotheses
end GlobalTheory.EigWhole
