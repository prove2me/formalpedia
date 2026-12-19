-- Prove2me | solution 1 for UpperTheory.Gal.Int.Geo.Pl.specTop_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T05:02:36.903634+00:00
-- url     : https://prove2.me/submissions/43e7d2c1-b728-443d-9fed-93832d4c72b2

import Definitions.hex_74.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_ExistsUnitaryGroupDatumOfVectorExponentSpectral
import Definitions.hex_72.hex_ce.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CharConjHolds
import Definitions.hex_c4.hex_04.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_SpecTopG
import Definitions.hex_e9.hex_61.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_SpecTopHolds
import Theorems.hex_5b.hex_02.Thm_UpperTheory_Gal_Int_Geo_Pl_wtOf_holds
import Theorems.hex_3e.hex_2e.Thm_UpperTheory_Gal_Spc_specTopG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Geo UpperTheory.Gal.Int.Geo.Pl
namespace UpperTheory.Gal.Int.Geo.Pl
theorem _root_.solution : SpecTop := UpperTheory.Gal.Spc.specTopG wtOf_holds
end UpperTheory.Gal.Int.Geo.Pl
