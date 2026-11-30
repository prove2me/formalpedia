-- Prove2me | solution 1 for GlobalTheory.BaseChangeExistsCompare.atRecord_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:56:22.443502+00:00
-- url     : https://prove2.me/submissions/d01e0943-4988-429f-b1b5-579ef46d1478

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
import Definitions.hex_67.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DefiniteFormInstances
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem
import Theorems.hex_f4.hex_80.Thm_GlobalTheory_BaseChangeExistsCompare_standing_holds
import Theorems.hex_9a.hex_44.Thm_GlobalTheory_BaseChangeExistsCompare_atRecordGuarded_iff
import Theorems.hex_cd.hex_97.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BaseChangeInertUnramified_atRecord_iff_guarded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BaseChangeExistsCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.BaseChangeExistsCompare
theorem _root_.solution (D : D7) : BaseChangeInertUnramified.AtRecord D ↔ DefiniteFormInstances.KappaDegreeStatement D :=
  (BaseChangeInertUnramified.atRecord_iff_guarded D (standing_holds D)).trans (atRecordGuarded_iff D)
end GlobalTheory.BaseChangeExistsCompare
