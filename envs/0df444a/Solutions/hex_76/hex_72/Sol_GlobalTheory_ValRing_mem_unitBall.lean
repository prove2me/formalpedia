-- Prove2me | solution 1 for GlobalTheory.ValRing.mem_unitBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:33:45.072728+00:00
-- url     : https://prove2.me/submissions/fd22d769-d8aa-4dd1-8235-dc691a6e309e

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_1b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueField
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_d2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationRingModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ValRing
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.ValRing
theorem _root_.solution (x : K) : x ∈ (unitBall : ValuationSubring K) ↔ ‖x‖ ≤ 1 := Iff.rfl
end GlobalTheory.ValRing
