-- Prove2me | solution 1 for GlobalTheory.WeilVacMove.contDiff_additive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:46:38.237987+00:00
-- url     : https://prove2.me/submissions/184d7467-ba25-4e86-b6ab-946bc0a551e5

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanish
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.WeilVacMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare
variable {G R : Type} [AddCommGroup G] [NormedAddCommGroup R] [NormedSpace ℝ R]
namespace GlobalTheory.WeilVacMove
theorem _root_.solution [FiniteDimensional ℝ R] (φ : R →+ ℂ) (h : Continuous φ) : ContDiff ℝ ∞ φ :=
  (φ.toRealLinearMap h).contDiff
end GlobalTheory.WeilVacMove
