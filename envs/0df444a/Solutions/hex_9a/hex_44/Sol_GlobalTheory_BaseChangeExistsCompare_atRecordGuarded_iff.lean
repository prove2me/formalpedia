-- Prove2me | solution 1 for GlobalTheory.BaseChangeExistsCompare.atRecordGuarded_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:12:16.882667+00:00
-- url     : https://prove2.me/submissions/49e2f06d-1437-47a2-941f-a2c484407807

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
import Definitions.hex_67.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DefiniteFormInstances
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem
import Theorems.hex_b2.hex_06.Thm_GlobalTheory_BaseChangeExistsCompare_standing_iff_hyp
import Theorems.hex_5b.hex_d5.Thm_GlobalTheory_BaseChangeExistsCompare_spherical_iff
import Theorems.hex_14.hex_26.Thm_GlobalTheory_BaseChangeExistsCompare_isBaseChange_iff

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
theorem _root_.solution (D : D7) : BaseChangeInertUnramified.AtRecordGuarded D ↔ DefiniteFormInstances.KappaDegreeStatement D :=
  forall_congr' fun j => forall_congr' fun _ => forall_congr' fun _ =>
    imp_congr (standing_iff_hyp D j) <| forall_congr' fun π =>
      imp_congr (spherical_iff D.nbc j π) (exists_congr fun P => isBaseChange_iff D.nbc j π P)
end GlobalTheory.BaseChangeExistsCompare
