-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.partners_factors_of_smith_bases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:52:08.612535+00:00
-- url     : https://prove2.me/submissions/3e2dfd5f-6c7f-46d1-b9ff-261f3c909371

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
import Theorems.hex_cb.hex_65.Thm_Formalism_MainNotions_ColumnSystems_Pf_partners_factors_of_kernel_smith
import Theorems.hex_f0.hex_5e.Thm_Formalism_MainNotions_ColumnSystems_Pf_kerSmithAt_of
import Theorems.hex_97.hex_a1.Thm_Formalism_MainNotions_ColumnSystems_Pf_bilinAt_all
import Theorems.hex_1e.hex_45.Thm_Formalism_MainNotions_ColumnSystems_Pf_TransportedAlt_of_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hSm : RestSmith) : PartnersToFactors :=
  partners_factors_of_kernel_smith hSm (TransportedAlt.of_all fun C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc =>
    kerSmithAt_of (bilinAt_all C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc))
end Formalism.MainNotions.ColumnSystems.Pf
