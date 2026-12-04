-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.iotaM_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:14:32.141481+00:00
-- url     : https://prove2.me/submissions/ba34bb3c-732a-4250-b781-3e1b01010b89

import Mathlib
import Definitions.hex_cc.hex_01.Def_GroundTheory_PAdicHodge_ACrisBdRInj
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Theorems.hex_0f.hex_fa.Thm_GroundTheory_PAdicHodge_AdicCompletion_extendRingHom_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector IsLocalRing
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
namespace GroundTheory.PAdicHodge.ACris
private theorem _root_.p2mImportedProof (m : ℕ) (y : ACrisZero K p) :
    embedding₂ K p m (_root_.AdicCompletion.of _ _ y) = iotaZero K p m y :=
  AdicCompletion.extendRingHom_of _ _ _ _ y
end GroundTheory.PAdicHodge.ACris

private abbrev p2mImportedClaim.{p2mUniv0} : Prop := type_of% @p2mImportedProof.{p2mUniv0}
theorem _root_.solution.{p2mUniv0} : p2mImportedClaim.{p2mUniv0} := @p2mImportedProof.{p2mUniv0}
