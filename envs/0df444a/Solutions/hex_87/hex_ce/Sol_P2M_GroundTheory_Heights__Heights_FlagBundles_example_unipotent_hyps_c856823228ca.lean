-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_example_unipotent_hyps_c856823228ca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:26:08.496256+00:00
-- url     : https://prove2.me/submissions/ffb7d2d5-83c0-4c94-8e2e-2c1be5efd61a

import Mathlib
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution :
    (1 : ℕ) ≤ 2 ∧ (0 : Fin 2) < 1 ∧ ({1} : Finset (Fin 2)).card = 1 :=
  ⟨by norm_num, by decide, rfl⟩
end GroundTheory.Heights₂.Heights.FlagBundles
