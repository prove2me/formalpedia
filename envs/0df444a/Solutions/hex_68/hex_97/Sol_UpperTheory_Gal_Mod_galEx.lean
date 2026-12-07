-- Prove2me | solution 1 for UpperTheory.Gal.Mod.galEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:59:46.989525+00:00
-- url     : https://prove2.me/submissions/f5257145-eb86-4234-9767-786b8995a9bf

import Definitions.hex_39.hex_50.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PlaceData
import Definitions.hex_c7.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_AllHolds
import Definitions.hex_be.hex_81.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PGalClosD
import Definitions.hex_65.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PSplitsPts
import Definitions.hex_43.hex_35.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PIsoPts
import Definitions.hex_58.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_POrdEx
import Definitions.hex_ef.hex_53.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_POrdStep
import Definitions.hex_ff.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PGalEx
import Theorems.hex_9d.hex_df.Thm_UpperTheory_Gal_G3_pGalClosD
import Theorems.hex_aa.hex_53.Thm_UpperTheory_Gal_G3_pIsoPts
import Theorems.hex_44.hex_f5.Thm_UpperTheory_Gal_G3_pOrdEx
import Theorems.hex_e4.hex_56.Thm_UpperTheory_Gal_G3_pOrdStep
import Theorems.hex_22.hex_85.Thm_UpperTheory_Gal_G3_pSplitsPts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Gal.Mod
theorem _root_.solution : UpperTheory.Gal.Mod.GalEx := UpperTheory.Gal.G3.pGalClosD (UpperTheory.Gal.G3.pSplitsPts UpperTheory.Gal.G3.pIsoPts)
  (UpperTheory.Gal.G3.pOrdEx UpperTheory.Gal.G3.pOrdStep)
end UpperTheory.Gal.Mod
