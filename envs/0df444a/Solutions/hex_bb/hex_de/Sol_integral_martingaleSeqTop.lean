-- Prove2me | solution 1 for integral_martingaleSeqTop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:47:02.242139+00:00
-- url     : https://prove2.me/submissions/e5bac75a-acac-48aa-aced-fc5b3a973505

import Theorems.hex_8b.hex_92.Thm_bot_eq_bot
import Theorems.hex_e0.hex_39.Thm_martingale_martingalePart_mesh
import Theorems.hex_0f.hex_f1.Thm_predictablePart_bot
import Definitions.hex_ca.hex_f7.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F008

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


theorem solution {ι Ω E : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
    [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {S : ι → Ω → E}
    (𝓕 : Filtration ι mΩ) [SigmaFiniteFiltration P 𝓕] (hS_adapted : StronglyAdapted 𝓕 S)
    (hS_int : ∀ t, Integrable (S t) P) (n : ℕ) :
    ∫ ω, martingaleSeqTop S 𝓕 P n ω ∂P = ∫ ω, S ⊥ ω ∂P := by
  calc ∫ ω, martingaleSeqTop S 𝓕 P n ω ∂P
      = ∫ ω, (P[martingaleSeqTop S 𝓕 P n|meshFiltration 𝓕 n ⊥]) ω ∂P :=
        (integral_condExp ((meshFiltration 𝓕 n).le ⊥)).symm
    _ = ∫ ω, martingalePart (S ∘ Subtype.val) (meshFiltration 𝓕 n) P ⊥ ω ∂P :=
        integral_congr_ae
          ((martingale_martingalePart_mesh hS_adapted hS_int n).condExp_ae_eq bot_le)
    _ = ∫ ω, S ⊥ ω ∂P := by simp [_root_.martingalePart]
