-- Prove2me | solution 1 for GlobalTheory.BaseChangeExistsCompare.forFamily_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:05:42.31513+00:00
-- url     : https://prove2.me/submissions/5584669b-4252-4f6f-88e9-fa98d0d1376e

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeInertUnramified
import Definitions.hex_67.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DefiniteFormInstances
import Definitions.hex_aa.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfTwoMem
import Theorems.hex_9d.hex_e2.Thm_GlobalTheory_BaseChangeExistsCompare_atRecord_iff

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : BaseChangeInertUnramified.ForFamily Fm ↔ DefiniteFormInstances.KudlaFamilyStatement Fm :=
  forall_congr' fun x => forall_congr' fun _ => forall_congr' fun i => atRecord_iff (Fm.D x i)
end GlobalTheory.BaseChangeExistsCompare
