-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_TheoremB_gap_sample_weight_eq_4365b6b9e3a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:46:33.839117+00:00
-- url     : https://prove2.me/submissions/96a460b4-23bf-46e1-be52-f7cfc8780142

import Mathlib
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_79.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SecondVolumeConstantNonneg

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
open MvPolynomial GroundTheory.Heights₂.Heights
set_option linter.dupNamespace false
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
theorem _root_.solution (τ : Fin 3) : gap2 lamK τ = if τ = 0 then 0 else 1 / 4 := by
  fin_cases τ <;> simp [gap2, lamK]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.TheoremB
