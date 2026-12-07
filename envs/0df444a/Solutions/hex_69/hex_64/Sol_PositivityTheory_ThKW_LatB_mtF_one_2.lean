-- Prove2me | solution 2 for PositivityTheory.ThKW.LatB.mtF_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:14:56.783389+00:00
-- url     : https://prove2.me/submissions/df9dc735-8c90-491e-b8dc-545689326384

import Definitions.hex_3e.hex_3a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepBS
import Definitions.hex_82.hex_09.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_LatRepBI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.IndefR.DatumF GlobalTheory.FinLatF GlobalTheory.FinWeil
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.LatB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {nS nT : ℕ} {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)}
theorem solution {n : ℕ} {J : Matrix (Fin n) (Fin n) E} : mtF σ J 1 = 1 := by 
  first | rfl | exact map_one _
