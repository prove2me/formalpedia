-- Prove2me | solution 1 for OAI.BalancedTransport.Geometry.ForwardEq.mixedD
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T05:23:49.913885+00:00
-- url     : https://prove2.me/submissions/6e24b258-e004-41c9-ba86-9e23f2d424b6

import Mathlib
import Definitions.hex_24.hex_5e.Def_BalancedThreeStack
import Definitions.hex_2b.hex_cf.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FlatBounds
import Definitions.hex_72.hex_9d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveArithmetic
import Definitions.hex_c2.hex_e0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RationalAlgorithms
import Definitions.hex_d6.hex_3a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveExp
import Definitions.hex_66.hex_4e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RecorderRules
import Definitions.hex_fe.hex_9e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_PrefixCoding
import Definitions.hex_f0.hex_d4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_BoxCoding
import Definitions.hex_b2.hex_18.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Work
import Definitions.hex_23.hex_43.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_TimeRegularity
import Definitions.hex_2a.hex_63.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FieldBounds
import Definitions.hex_1d.hex_b4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_CompactFamilies
import Definitions.hex_93.hex_f1.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ResidualRegularity

open OAI OAI.BalancedTransport OAI.BalancedTransport.Geometry
open scoped Topology
open Filter Set
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


theorem solution {v w : BalancedTransport.Field F} (h : ForwardEq v w) (a : MultiIndex) :
    ForwardEq (BalancedTransport.mixedD a v) (BalancedTransport.mixedD a w) := by
  induction a with
  | nil => exact h
  | cons o a ih =>
    intro t ht
    funext x
    cases o with
    | none =>
      show derivWithin (fun s => BalancedTransport.mixedD a v s x) (Set.Ici 0) t =
        derivWithin (fun s => BalancedTransport.mixedD a w s x) (Set.Ici 0) t
      apply derivWithin_congr
      · intro s hs; exact congrFun (ih s hs) x
      · exact congrFun (ih t ht) x
    | some i =>
      show fderiv ℝ (BalancedTransport.mixedD a v t) x (Pi.single i 1) =
        fderiv ℝ (BalancedTransport.mixedD a w t) x (Pi.single i 1)
      rw [ih t ht]

