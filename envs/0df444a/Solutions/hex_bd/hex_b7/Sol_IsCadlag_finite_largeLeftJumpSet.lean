-- Prove2me | solution 1 for IsCadlag.finite_largeLeftJumpSet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:35:10.809753+00:00
-- url     : https://prove2.me/submissions/e1d751ae-8b8a-4174-a009-48ce49de8c56

import Theorems.hex_6b.hex_6e.Thm_IsCadlag_not_accPt_largeLeftJumpSet_BM8fd8dc52
import Theorems.hex_c0.hex_d3.Thm_IsCadlag_tendsto_nhdsLT_leftLim
import Theorems.hex_fa.hex_6c.Thm_IsCaglad_tendsto_nhdsGT_rightLim
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # cadlag functions

-/


open Filter TopologicalSpace Bornology
open scoped Topology ENNReal

variable {ι E : Type*} [TopologicalSpace ι]


theorem solution [LinearOrder ι] [OrderTopology ι] [CompactSpace ι]
    [UniformSpace E] {f : ι → E} (hf : IsCadlag f) {v : Set (E × E)} (hv : v ∈ uniformity E) :
    (largeLeftJumpSet f v).Finite := by
  by_contra!
  grind [this.exists_accPt_principal, hf.not_accPt_largeLeftJumpSet_BM8fd8dc52 hv]
