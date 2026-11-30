-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_TotOfPower_proof_24674bf34b22
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:38:48.548952+00:00
-- url     : https://prove2.me/submissions/83a509d3-9aa2-47a1-b4f3-8e7056cc61de

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_38.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotOfPower
import Theorems.hex_54.hex_46.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_sum_pderiv_lineClass_pow_615d140924dd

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace TotOfPower
theorem _root_.solution : TotOfPower.Statement := by
  intro d τ u
  rw [totalFl, sum_pderiv_lineClass_pow, ← smul_eq_C_mul, map_smul, smul_eq_mul, degAt]
  ring
end TotOfPower
end GroundTheory.Heights₂.Heights.TheoremB
