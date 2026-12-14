-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.of_eq_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:46:11.058852+00:00
-- url     : https://prove2.me/submissions/bbe3afff-6d36-475f-a509-bce60991f83e

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_0a.hex_04.Def_GroundTheory_PAdicHodge_UnramifiedClosure
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
variable [CharZero K]
omit [CharZero K]

namespace GroundTheory.PAdicHodge.ACris
private theorem _root_.p2mImportedProof (t : ACrisZero K p) :
    _root_.AdicCompletion.of (Ideal.span {(p : ACrisZero K p)}) (ACrisZero K p) t =
      algebraMap (ACrisZero K p) (ACris K p) t := by
  first
    | rw [_root_.AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    | rfl
end GroundTheory.PAdicHodge.ACris

private abbrev p2mImportedClaim.{p2mUniv0} : Prop := type_of% @p2mImportedProof.{p2mUniv0}
theorem _root_.solution.{p2mUniv0} : p2mImportedClaim.{p2mUniv0} := @p2mImportedProof.{p2mUniv0}
