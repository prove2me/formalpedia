-- Prove2me | solution 1 for GlobalTheory.Proof.CosetGroupEquiv.massAsCosetSum_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:56.474311+00:00
-- url     : https://prove2.me/submissions/ec7dd074-806f-40f2-a89b-5c09e0b3f0e0

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CosetGroupMembership
import Definitions.hex_ef.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ClassesDoubleCosets
import Definitions.hex_d8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CosetGroupEquiv
import Theorems.hex_2e.hex_c2.Thm_GlobalTheory_Proof_CosetGroupEquiv_general_iff
import Theorems.hex_3b.hex_4b.Thm_GlobalTheory_Proof_CosetGroupEquiv_column_iff
import Theorems.hex_fc.hex_e4.Thm_GlobalTheory_Proof_CosetGroupEquiv_column_of_general

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.CosetGroupEquiv
open NumberField IsDedekindDomain Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.Proof.CosetGroupEquiv
theorem _root_.solution : CosetGroupMembership.MassAsCosetSum ↔ ClassesDoubleCosets.ClassesAsDoubleCosets :=
  ⟨fun h => ⟨general_iff.1 h.1, fun D Lv u => (column_iff D Lv u).1 (h.2 D)⟩,
    fun h => ⟨general_iff.2 h.1, column_of_general (general_iff.2 h.1)⟩⟩
end GlobalTheory.Proof.CosetGroupEquiv
