-- Prove2me | solution 1 for MarkovProcess.SubMarkovKernelSemigroup.map_compProd_prodMkLeft_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-30T10:44:28.513287+00:00
-- url     : https://prove2.me/submissions/c6fa2fe7-db51-4e42-b928-87e9a3310b8c

import Definitions.hex_29.hex_ee.Def_MarkovProcess_V3H_FiniteTime_KernelEquivariance_10113825
import Definitions.hex_c6.hex_f0.Def_MarkovProcess_V3H_FiniteTime_ProjectiveFamily_1eff0efa
import Definitions.hex_81.hex_22.Def_MarkovProcess_V3H_Kernel_KolmogorovMoments_9b991370
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.Fin.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.KernelLemmas

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Rescaled conjugation of finite-time kernels

A sub-Markov kernel semigroup `P'` on a state space `beta` is the *rescaled conjugate* of `P` on
`alpha` when it is obtained from `P` by conjugating the state with a homeomorphism `e : alpha ≃ₜ beta`
and speeding time up by a positive factor `c`, that is `P' t x = ((P (c * t)) (e.symm x)).map e`.

This file transfers the finite-dimensional laws across such a relation.  The main result is
`SubMarkovKernelSemigroup.IsRescaledConjugate.finiteTimeKernel_eq`, which computes every
finite-time kernel of `P'` from the finite-time kernel of `P` at the rescaled times.  Supporting
API: the time-scaling operation `FiniteOrderedTimes.rescale`, the coordinatewise state map
`FiniteOrderedTimes.mapPath`, and two composition-product lemmas, `comap_compProd_prodMkLeft` and
`map_compProd_prodMkLeft_conjugate`, which have no direct Mathlib counterpart.

Nothing here mentions path space; the path-space equivariance statement is in
`MarkovProcess/Trajectory/Equivariance.lean`.  When the state map is an isometry, the intrinsic
Kolmogorov moment criterion also transfers, with the constant multiplied by `c ^ q`
(`IsRescaledConjugate.hasKolmogorovMoments`).
-/

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace MarkovProcess

namespace FiniteOrderedTimes





















end FiniteOrderedTimes

namespace SubMarkovKernelSemigroup



section CompProd

variable {X X' Y Y' Z Z' : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
  [MeasurableSpace Y'] [MeasurableSpace Z] [MeasurableSpace Z']





end CompProd

section RescaledConjugate

variable {alpha beta : Type*} [TopologicalSpace alpha] [MeasurableSpace alpha] [BorelSpace alpha]
  [TopologicalSpace beta] [MeasurableSpace beta] [BorelSpace beta]



namespace IsRescaledConjugate

variable {P : SubMarkovKernelSemigroup alpha} {P' : SubMarkovKernelSemigroup beta} {e : alpha ≃ₜ beta}
  {c : NNReal}









end IsRescaledConjugate

section Moments

variable {alpha beta : Type*} [PseudoEMetricSpace alpha] [MeasurableSpace alpha] [BorelSpace alpha]
  [PseudoEMetricSpace beta] [MeasurableSpace beta] [BorelSpace beta]
variable {P : SubMarkovKernelSemigroup alpha} {P' : SubMarkovKernelSemigroup beta} {e : alpha ≃ₜ beta}
  {c : NNReal}



end Moments

end RescaledConjugate

end SubMarkovKernelSemigroup

end MarkovProcess


open MarkovProcess
open MarkovProcess.SubMarkovKernelSemigroup
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Rescaled conjugation of finite-time kernels

A sub-Markov kernel semigroup `P'` on a state space `beta` is the *rescaled conjugate* of `P` on
`alpha` when it is obtained from `P` by conjugating the state with a homeomorphism `e : alpha ≃ₜ beta`
and speeding time up by a positive factor `c`, that is `P' t x = ((P (c * t)) (e.symm x)).map e`.

This file transfers the finite-dimensional laws across such a relation.  The main result is
`SubMarkovKernelSemigroup.IsRescaledConjugate.finiteTimeKernel_eq`, which computes every
finite-time kernel of `P'` from the finite-time kernel of `P` at the rescaled times.  Supporting
API: the time-scaling operation `FiniteOrderedTimes.rescale`, the coordinatewise state map
`FiniteOrderedTimes.mapPath`, and two composition-product lemmas, `comap_compProd_prodMkLeft` and
`map_compProd_prodMkLeft_conjugate`, which have no direct Mathlib counterpart.

Nothing here mentions path space; the path-space equivariance statement is in
`MarkovProcess/Trajectory/Equivariance.lean`.  When the state map is an isometry, the intrinsic
Kolmogorov moment criterion also transfers, with the constant multiplied by `c ^ q`
(`IsRescaledConjugate.hasKolmogorovMoments`).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory







variable {X X' Y Y' Z Z' : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
  [MeasurableSpace Y'] [MeasurableSpace Z] [MeasurableSpace Z']



namespace MarkovProcess.SubMarkovKernelSemigroup

end MarkovProcess.SubMarkovKernelSemigroup
open MarkovProcess.SubMarkovKernelSemigroup
theorem solution (kappa : Kernel X Y) [IsSFiniteKernel kappa]
    (eta : Kernel Y Z) [IsSFiniteKernel eta] {f : Y → Y'} {f' : Y' → Y}
    (hf : Measurable f) (hf' : Measurable f') (hleft : Function.LeftInverse f' f)
    (hright : Function.RightInverse f' f) {g : Z → Z'} (hg : Measurable g) :
    (kappa ⊗ₖ Kernel.prodMkLeft X eta).map (fun z ↦ (f z.1, g z.2)) =
      (kappa.map f) ⊗ₖ Kernel.prodMkLeft X ((Kernel.comap eta f' hf').map g) := by
  set F : Y ≃ᵐ Y' :=
    { toEquiv := ⟨f, f', hleft, hright⟩
      measurable_toFun := hf
      measurable_invFun := hf' } with hF
  have hpair : Measurable (fun z : Y × Z ↦ (f z.1, g z.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  ext x s hs
  rw [Kernel.map_apply' _ hpair x hs, Kernel.compProd_apply (hs.preimage hpair),
    Kernel.compProd_apply hs, Kernel.map_apply _ hf,
    show (kappa x).map f = (kappa x).map (F : Y → Y') from rfl,
    MeasureTheory.lintegral_map_equiv _ F]
  refine lintegral_congr fun y ↦ ?_
  have hsection : MeasurableSet (Prod.mk (f y) ⁻¹' s) := measurable_prodMk_left hs
  show eta y (Prod.mk y ⁻¹' ((fun z : Y × Z ↦ (f z.1, g z.2)) ⁻¹' s)) =
      ((Kernel.comap eta f' hf').map g) (f y) (Prod.mk (f y) ⁻¹' s)
  rw [Kernel.map_apply' _ hg _ hsection, Kernel.comap_apply, hleft y]
  rfl
