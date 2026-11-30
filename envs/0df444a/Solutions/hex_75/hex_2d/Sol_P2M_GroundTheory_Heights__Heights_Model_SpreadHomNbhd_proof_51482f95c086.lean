-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Model_SpreadHomNbhd_proof_51482f95c086
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:45:14.478929+00:00
-- url     : https://prove2.me/submissions/9a63cf71-d5aa-4500-80c4-70b802b92205

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_cc.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHom
import Definitions.hex_75.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadNbhd
import Definitions.hex_11.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHomNbhd
import Definitions.hex_be.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsDescendHom
import Definitions.hex_f4.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsGenericPullInj
import Definitions.hex_a8.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadHomSections
import Definitions.hex_85.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadHomNbhd
import Theorems.hex_cc.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_Model_opensRange_homOfLE_invOpen_31c8e50ee60d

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
open CategoryTheory AlgebraicGeometry
namespace GroundTheory.Heights₂.Heights.Model
namespace SpreadHomNbhd
theorem _root_.solution (h₁ : DescendHom.Statement) (h₂ : GenericPullInj.Statement)
    (h₃ : SpreadHomSections.Statement) : SpreadHomNbhd.Statement := by
  intro X f _ _ a ha F G hF hG φ
  obtain ⟨m₁, hm₁, H₁⟩ := h₂ X f a ha G hG
  obtain ⟨m₂, hm₂, H₂⟩ := h₃ X f a ha F G hF hG φ
  have hn : 0 < m₁ * m₂ := Nat.mul_pos hm₁ hm₂
  have hWa : invOpen f ((a : ℤ) * ((m₁ * m₂ : ℕ) : ℤ)) ≤ invOpen f a := invOpen_mul_le_left f a _
  have hW := range_baseChangeMap_subset f ℚ ((a : ℤ) * ((m₁ * m₂ : ℕ) : ℤ))
    (isUnit_intCast_rat _ (by positivity))
  have hR := opensRange_homOfLE_invOpen f hWa
  refine ⟨_, hWa, hW, h₁ _ _ _ (X.homOfLE hWa) (toOpen f ℚ _ hW) _
    (toOpen_homOfLE f ℚ _ hW (isUnit_intCast_rat a (by exact_mod_cast ha.ne')) hWa) F G φ
    (fun V hV => H₁ _ hn (dvd_mul_right _ _) V (hR ▸ hV))
    (fun V hV => H₂ _ hn (dvd_mul_left _ _) V (hR ▸ hV))⟩
end SpreadHomNbhd
end GroundTheory.Heights₂.Heights.Model
