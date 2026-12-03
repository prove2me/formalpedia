-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_invOpen_le_of_dvd_8a0d23a020ca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:15:20.91682+00:00
-- url     : https://prove2.me/submissions/9ec799bc-03f7-4a87-9daa-a4ecc9bf4d83

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_cc.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHom
import Definitions.hex_75.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadNbhd
import Definitions.hex_11.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHomNbhd
import Definitions.hex_fd.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsInvOpenInsideRat
import Definitions.hex_7c.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
namespace GroundTheory.Heights₂.Heights.Model
theorem _root_.solution {X : Scheme.{0}} (f : X ⟶ SpecZ) {m k : ℤ} (h : m ∣ k) :
    invOpen f k ≤ invOpen f m := by
  obtain ⟨c, rfl⟩ := h
  exact invOpen_mul_le_left f m c
end GroundTheory.Heights₂.Heights.Model
