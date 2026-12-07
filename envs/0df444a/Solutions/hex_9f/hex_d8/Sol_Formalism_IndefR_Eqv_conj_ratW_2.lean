-- Prove2me | solution 2 for Formalism.IndefR.Eqv.conj_ratW
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:45:22.521666+00:00
-- url     : https://prove2.me/submissions/25cb84ec-48e7-4796-8147-f3cb0f31305a

import Definitions.hex_0f.hex_b1.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedTheta
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_a0.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedLem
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
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution (S T : HSp D) (x : Matrix (Fin T.rank) (Fin S.rank) D.host.E) :
    (ratW T S x).map (cA D) = (x.map star).map (incA D) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
