-- Prove2me | solution 1 for predictableSeqTop_eq_zero_of_martingale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:23:54.744312+00:00
-- url     : https://prove2.me/submissions/4e9149cc-4835-4889-950a-0f9f5c58f83a

import Theorems.hex_7a.hex_96.Thm_MeasureTheory_Martingale_indexComap
import Theorems.hex_3f.hex_f4.Thm_integrable_predictableSeqTop
import Theorems.hex_be.hex_74.Thm_predictablePart_eq_zero_of_martingale
import Definitions.hex_bb.hex_d2.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F007

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh


theorem solution {ι Ω E : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} {S : ι → Ω → E} {𝓕 : Filtration ι mΩ} (hS : Martingale S 𝓕 P)
    (n : ℕ) :
    predictableSeqTop S 𝓕 P n =ᵐ[P] 0 := by
  simp only [predictableSeqTop, meshFiltration]
  apply predictablePart_eq_zero_of_martingale _ ⊤
  exact (hS.indexComap (Subtype.mono_coe (· ∈ (mesh ι n))))
