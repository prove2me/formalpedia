-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_SpreadHom_proof_b051f00b45a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T01:30:02.183445+00:00
-- url     : https://prove2.me/submissions/8f6766c2-6ba1-46b8-9aef-d5d8f05fedef

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_cc.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHom
import Definitions.hex_75.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadNbhd
import Definitions.hex_11.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHomNbhd
import Definitions.hex_fd.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsInvOpenInsideRat
import Definitions.hex_7c.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadHom
import Theorems.hex_1a.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_Model_pullbackHomAlong_trans_7022e5d4a998
import Theorems.hex_95.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Model_invOpen_le_of_dvd_8a0d23a020ca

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
namespace SpreadHom
theorem _root_.solution (h₁ : SpreadHomNbhd.Statement) (h₂ : InvOpenInsideRat.Statement) :
    SpreadHom.Statement := by
  intro X f _ _ a ha F G hF hG φ
  obtain ⟨W, hWa, hW, ψ, hψ⟩ := h₁ X f a ha F G hF hG φ
  obtain ⟨m, hm, hmW⟩ := h₂ X f W hW
  refine ⟨m, hm, fun n hn hmn => ?_⟩
  have hle : invOpen f ((a : ℤ) * (n : ℤ)) ≤ W :=
    (invOpen_le_of_dvd f (Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr hmn) _)).trans hmW
  refine ⟨pullbackHomAlong (X.homOfLE_homOfLE hle hWa) ψ, ?_⟩
  rw [pullbackHomAlong_trans _ _ ?_ (toOpen_homOfLE f ℚ W hW
    (isUnit_intCast_rat a (by exact_mod_cast ha.ne')) hWa)]
  · exact hψ
  · rw [← cancel_mono W.ι]
    simp only [Category.assoc, Scheme.homOfLE_ι, toOpen, toInvOpen, IsOpenImmersion.lift_fac]
end SpreadHom
end GroundTheory.Heights₂.Heights.Model
