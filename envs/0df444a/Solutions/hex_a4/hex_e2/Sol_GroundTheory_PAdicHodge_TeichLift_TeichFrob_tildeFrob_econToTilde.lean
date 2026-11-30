-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.tildeFrob_econToTilde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:43:42.80003+00:00
-- url     : https://prove2.me/submissions/d0f4f499-fb70-4118-9e9a-6aac8619cf26

import Mathlib
import Definitions.hex_98.hex_fc.Def_GroundTheory_PAdicHodge_SlopeDescentBounded
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
import Definitions.hex_cc.hex_73.Def_GroundTheory_PAdicHodge_ExtRobbaFixedUnif
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed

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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (σ : Set.Ioo (0 : ℝ) 1) {b : T.B} (hb : b ∈ T.Econ σ) :
    F.tildeFrob (T.econToTilde σ ⟨b, hb⟩) =
      T.econToTilde (F.powRadius σ) ⟨F.toB b, F.toB_mem_Econ_iff.2 hb⟩ := by
  show F.tildeFrob (T.ofRad σ ((⟨b, hb⟩ : T.Econ σ) : T.RobbaExt σ)) =
    T.ofRad (F.powRadius σ) ((⟨F.toB b, F.toB_mem_Econ_iff.2 hb⟩ : T.Econ (F.powRadius σ)) :
      T.RobbaExt (F.powRadius σ))
  rw [F.tildeFrob_ofRad, F.extFrob_coe]
  rfl
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
