-- Prove2me | solution 1 for PI.BICNZ.two_le_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:54:23.657439+00:00
-- url     : https://prove2.me/submissions/0962990c-400d-434a-85a5-a676db14539f

import Definitions.hex_97.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Development
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_0c.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Smooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section
open PI PI.BICNZ
open Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.BetaCut
namespace PI.BICNZ
theorem _root_.solution : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
end PI.BICNZ
