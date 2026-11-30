-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Model.euclid_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:48:18.878048+00:00
-- url     : https://prove2.me/submissions/76c5076e-0f5e-498b-aa24-05d0228242fe

import Mathlib
import Definitions.hex_fa.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolS
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.Model
namespace Formalism.L2.SG.Pf.BH.Model
theorem _root_.solution (a b : ℕ) (h : a = b) (F : ℝ → ℝ≥0∞) :
    ∫⁻ z : EuclideanSpace ℝ (Fin a), F (‖z‖ ^ 2) = ∫⁻ z : EuclideanSpace ℝ (Fin b), F (‖z‖ ^ 2) := by
  subst h; rfl
end Formalism.L2.SG.Pf.BH.Model
