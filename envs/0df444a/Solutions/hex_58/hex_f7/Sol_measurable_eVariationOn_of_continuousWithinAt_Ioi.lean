-- Prove2me | solution 1 for measurable_eVariationOn_of_continuousWithinAt_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:17:31.808985+00:00
-- url     : https://prove2.me/submissions/c04eb7bc-c82c-4a9a-bee4-467f1f6b190f

import Theorems.hex_00.hex_6b.Thm_MeasureTheory_StronglyAdapted_adapted_variationProcess_of_continuous
import Theorems.hex_80.hex_70.Thm_countable_ofPred_isolated_subtype
import Theorems.hex_44.hex_aa.Thm_countable_ofPred_isolated_within
import Theorems.hex_c9.hex_98.Thm_eVariationOn_eq_comp_val_of_dense
import Theorems.hex_ce.hex_3f.Thm_eVariationOn_eq_comp_val_of_dense_Iio
import Theorems.hex_9d.hex_2c.Thm_eVariationOn_eq_comp_val_of_dense_Ioi
import Theorems.hex_2f.hex_8a.Thm_eVariationOn_eq_iSup_fin
import Theorems.hex_97.hex_ce.Thm_exists_isOpen_ordConnected_mem_subset
import Theorems.hex_90.hex_8d.Thm_isTopologicalBasis_isOpen_ordConnected
import Theorems.hex_71.hex_bc.Thm_measurable_eVariationOn_of_countable
import Theorems.hex_d2.hex_fb.Thm_nhdsGT_subtype_eq_bot_iff
import Theorems.hex_c0.hex_9d.Thm_nhds_basis_isOpen_ordConnected
import Definitions.hex_7c.hex_f5.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Separable_F000
import Definitions.hex_61.hex_b0.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Separable_F001
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.Process.Adapted
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.EMetricSpace.VariationOnFromTo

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


theorem solution [OrderTopology ι]
    [SecondCountableTopology ι] {s : Set ι} {X : ι → Ω → E}
    (hX : ∀ i ∈ s, StronglyMeasurable[mΩ] (X i))
    (hcont : ∀ ω, ∀ i ∈ s, ContinuousWithinAt (X · ω) (s ∩ Ioi i) i) :
    Measurable[mΩ] fun ω ↦ eVariationOn (X · ω) s := by
  obtain ⟨t, ht, htc, hts⟩ : ∃ t : Set s, Dense t ∧ t.Countable ∧ {x : s | 𝓝[>] x = ⊥} ⊆ t := by
    obtain ⟨d, hdc, hdd⟩ := exists_countable_dense s
    refine ⟨d ∪ {x : s | 𝓝[>] x = ⊥}, hdd.mono subset_union_left, hdc.union ?_, subset_union_right⟩
    have hsub : {x : s | 𝓝[>] x = ⊥} ⊆ Subtype.val ⁻¹' {x ∈ s | 𝓝[s ∩ Ioi x] x = ⊥} :=
      fun x hx ↦ ⟨x.2, (nhdsGT_subtype_eq_bot_iff x.2).1 hx⟩
    exact ((countable_setOfPred_isolated_right_within).preimage Subtype.val_injective).mono hsub
  simp only [fun ω ↦ eVariationOn_eq_comp_val_of_dense_Ioi ht hts (hcont ω)]
  exact measurable_eVariationOn_of_countable (htc.image _) fun i hi ↦ hX i
    (Subtype.coe_image_subset s t hi)
