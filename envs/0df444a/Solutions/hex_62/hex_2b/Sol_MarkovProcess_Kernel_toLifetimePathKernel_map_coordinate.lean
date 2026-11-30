-- Prove2me | solution 1 for MarkovProcess.Kernel.toLifetimePathKernel_map_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-30T09:53:01.691988+00:00
-- url     : https://prove2.me/submissions/c96af36a-248b-4832-9dc1-9daecbf17b13

import Definitions.hex_c9.hex_ee.Def_MarkovProcess_V3H_Lifetime_Basic_6f1c513f
import Definitions.hex_9e.hex_61.Def_MarkovProcess_V3H_Lifetime_Law_b2011c24
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Constructions.SumProd

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Continuous laws as nonexplosive lifetime-path laws

This file transports kernels on ordinary continuous paths through the infinite-lifetime
embedding. It records the resulting nonexplosion and coordinate identities without asserting
that any particular dense-time or PDE law has continuous paths.
-/

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MarkovProcess

noncomputable section

namespace Kernel

variable {beta alpha : Type*} [MeasurableSpace beta] [TopologicalSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha]













end Kernel
end
end MarkovProcess


open MarkovProcess
open MarkovProcess.Kernel
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Continuous laws as nonexplosive lifetime-path laws

This file transports kernels on ordinary continuous paths through the infinite-lifetime
embedding. It records the resulting nonexplosion and coordinate identities without asserting
that any particular dense-time or PDE law has continuous paths.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal




variable {beta alpha : Type*} [MeasurableSpace beta] [TopologicalSpace alpha]
  [MeasurableSpace alpha] [BorelSpace alpha]











namespace MarkovProcess.Kernel

end MarkovProcess.Kernel
open MarkovProcess.Kernel
theorem solution
    (kappa : Kernel beta (ContinuousPath alpha)) (t : NNReal) :
    (toLifetimePathKernel kappa).map (LifetimePath.coordinate t) =
      kappa.map (fun omega => Cemetery.alive (omega t)) := by
  rw [toLifetimePathKernel_eq_map, ← Kernel.map_comp_right]
  · apply congrArg (Kernel.map kappa)
    funext omega
    exact LifetimePath.coordinate_ofContinuousPath omega t
  · exact LifetimePath.measurable_ofContinuousPath
  · exact LifetimePath.measurable_coordinate t
