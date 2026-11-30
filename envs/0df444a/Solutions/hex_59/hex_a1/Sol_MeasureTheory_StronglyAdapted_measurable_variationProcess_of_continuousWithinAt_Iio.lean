-- Prove2me | solution 1 for MeasureTheory.StronglyAdapted.measurable_variationProcess_of_continuousWithinAt_Iio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:55:41.515386+00:00
-- url     : https://prove2.me/submissions/ef347c0e-baf8-41f7-a2bb-24168557feff

import Theorems.hex_58.hex_6b.Thm_MeasureTheory_StronglyAdapted_adapted_variationProcess_of_continuousWithinAt_Ioi
import Theorems.hex_80.hex_70.Thm_countable_ofPred_isolated_subtype
import Theorems.hex_44.hex_aa.Thm_countable_ofPred_isolated_within
import Theorems.hex_c9.hex_98.Thm_eVariationOn_eq_comp_val_of_dense
import Theorems.hex_ce.hex_3f.Thm_eVariationOn_eq_comp_val_of_dense_Iio
import Theorems.hex_9d.hex_2c.Thm_eVariationOn_eq_comp_val_of_dense_Ioi
import Theorems.hex_2f.hex_8a.Thm_eVariationOn_eq_iSup_fin
import Theorems.hex_97.hex_ce.Thm_exists_isOpen_ordConnected_mem_subset
import Theorems.hex_90.hex_8d.Thm_isTopologicalBasis_isOpen_ordConnected
import Theorems.hex_0f.hex_f7.Thm_measurable_eVariationOn_of_continuousWithinAt_Iio
import Theorems.hex_d2.hex_fb.Thm_nhdsGT_subtype_eq_bot_iff
import Theorems.hex_c0.hex_9d.Thm_nhds_basis_isOpen_ordConnected
import Theorems.hex_5c.hex_77.Thm_variationProcess_eq_toReal_eVariationOn_Icc
import Definitions.hex_9c.hex_83.Def_BrownianMotion_StochasticIntegral_VariationProcess_F000

/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/

/-!
# The variation process

## Main definitions

* `variationProcess`: the pathwise variation of `X` from a starting time `a`, as a process.

## Main results

* `measurable_eVariationOn_of_countable`: the variation of a family of functions over a countable
  set of points is measurable in the parameter.
* `measurable_eVariationOn_of_continuousWithinAt`, `..._of_continuousWithinAt_Ioi` and
  `..._of_continuousWithinAt_Iio`: the variation of a family of functions over a set `s` is
  measurable in the parameter, assuming continuous, right-continuous and left-continuous functions
  respectively. The first result assumes separability of the domain, the other two require it to be
  second countable.
* `variationProcess_nonneg`: for `a ≤ t` the variation process is nonnegative.
* `monotone_variationProcess`: the variation process of a path of locally bounded variation is
  monotone in time.
* `MeasureTheory.StronglyAdapted.measurable_variationProcess_of_continuous`,
  `..._of_continuousWithinAt_Ioi` and `..._of_continuousWithinAt_Iio`: for `a ≤ t`, the value at
  time `t` of the variation process of a strongly adapted process is `𝓕 t`-measurable, assuming
  continuous, right-continuous and left-continuous paths respectively.

-/


open MeasureTheory Set TopologicalSpace
open scoped Topology

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω}

variable [LinearOrder ι] [PseudoEMetricSpace E]



variable [TopologicalSpace ι]

section Separable

end Separable


theorem solution
    [OrderTopology ι] [SecondCountableTopology ι] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E}
    (hX : StronglyAdapted 𝓕 X) (hcont : ∀ ω, ∀ i, ContinuousWithinAt (X · ω) (Iio i) i)
    {a t : ι} (hat : a ≤ t) :
    Measurable[𝓕 t] (variationProcess X a t) := by
  rw [funext fun ω ↦ variationProcess_eq_toReal_eVariationOn_Icc X hat ω]
  exact Measurable.ennreal_toReal <| measurable_eVariationOn_of_continuousWithinAt_Iio
    (fun i hi ↦ (hX i).mono (𝓕.mono hi.2)) fun ω i _ ↦ (hcont ω i).mono inter_subset_right
