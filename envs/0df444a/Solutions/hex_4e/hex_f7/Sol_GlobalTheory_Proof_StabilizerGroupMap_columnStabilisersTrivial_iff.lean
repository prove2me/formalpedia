-- Prove2me | solution 1 for GlobalTheory.Proof.StabilizerGroupMap.columnStabilisersTrivial_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:53:59.505903+00:00
-- url     : https://prove2.me/submissions/e5c34c13-63df-4cd6-ae7a-0e6900dd2557

import Mathlib
import Definitions.hex_5f.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ColumnStabiliser
import Definitions.hex_ce.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TrivialColumnStabiliser
import Definitions.hex_84.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabilizerGroupMap
import Theorems.hex_d4.hex_3d.Thm_GlobalTheory_Proof_StabilizerGroupMap_at_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.StabilizerGroupMap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice
open scoped TensorProduct
namespace GlobalTheory.Proof.StabilizerGroupMap
theorem _root_.solution :
    GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser.ColumnStabilisersTrivial ↔ GlobalTheory.IndefiniteRowSideFullHecke.ColumnStabiliser.ColStabTrivial :=
  forall_congr' fun D => forall_congr' fun Lv => forall_congr' fun u => at_iff D Lv u
end GlobalTheory.Proof.StabilizerGroupMap
