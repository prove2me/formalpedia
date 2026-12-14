-- Prove2me | solution 2 for P2M_RH_Formalism_IndefR_Eqv_continuous_actO_0fe9f1218c69b002
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:55.60306+00:00
-- url     : https://prove2.me/submissions/115a697d-bf57-49f1-9a36-2abb159134f2

import Mathlib
import Definitions.hex_fa.hex_2e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FuncSt
import Definitions.hex_27.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumLemmas
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_08.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IsThetaFunOPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution (S T : HSp D) (g : GA D S) (h : GA D T) : Continuous (actO S T g h) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold actO; first | fun_prop | continuity | measurability | simp_all | aesop)
