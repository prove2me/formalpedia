-- Prove2me | solution 2 for Formalism.L2.SG.RealObj.RankOneTensors.continuous_rankOneOperator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:35:13.210789+00:00
-- url     : https://prove2.me/submissions/8822d4ed-0467-4df3-a3c6-6364b2dc523e

import Mathlib
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.RankOneTensors
open Formalism.L2.SG.RealObj
variable {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']
theorem solution {T : Type*} [TopologicalSpace T] {f : T → V} {g : T → V'} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => TermOp.rk1 (f x) (g x) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold TermOp.rk1; first | fun_prop | continuity | measurability | simp_all | aesop)
