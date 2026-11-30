-- Prove2me | solution 1 for GlobalTheory.UnipCoord.measurable_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:07:14.28946+00:00
-- url     : https://prove2.me/submissions/94f636b9-76a2-4d64-bed7-85f7b2d370a6

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_0a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMapEntriesHaarUnitriangularEqSmulPi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnipCoord
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [MeasurableSpace R] [BorelSpace R]
  [SecondCountableTopology R] {n : ℕ} [MeasurableSpace (GL (Fin n) R)] [BorelSpace (GL (Fin n) R)]
namespace GlobalTheory.UnipCoord
theorem _root_.solution : Measurable (coords : GlobalTheory.SmGL.unipB R (Fin n) → Pos n → R) :=
  continuous_coords.measurable
end GlobalTheory.UnipCoord
