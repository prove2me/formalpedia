-- Prove2me | solution 1 for UpperTheory.GalC.tiesTr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:39:03.107536+00:00
-- url     : https://prove2.me/submissions/5c605bbc-88bd-4336-b853-76bab241fdfe

import Definitions.hex_ef.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_BuDefQEta
import Definitions.hex_b2.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_KapSharpTr
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_NchTieTr
import Definitions.hex_4f.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ExtraTr
import Theorems.hex_60.hex_62.Thm_UpperTheory_GalC_Gen_tiesTr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} (c : CutD D)
namespace UpperTheory.GalC
theorem _root_.solution (h : Ties D) : Ties (raw c).rec' := Gen.tiesTr (raw c) h h.tw_cover
end UpperTheory.GalC
