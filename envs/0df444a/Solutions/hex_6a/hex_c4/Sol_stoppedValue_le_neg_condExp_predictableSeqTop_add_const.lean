-- Prove2me | solution 1 for stoppedValue_le_neg_condExp_predictableSeqTop_add_const
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:12:13.966619+00:00
-- url     : https://prove2.me/submissions/154919a6-25c5-434f-9fda-b8ecd3c10bc3

import Definitions.hex_67.hex_c8.Def_SourceProof_2b2958f1af437fe26178e105
import Definitions.hex_bb.hex_d2.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F007
import Definitions.hex_85.hex_1e.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F009
import Definitions.hex_ba.hex_e5.Def_SourceProof_a96b4a811dd32214c795ee24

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


theorem solution {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι]
    [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : ι → Ω → ℝ}
    (hstop : S ⊤ =ᶠ[ae P] 0)
    (𝓕 : Filtration ι mΩ) (n : ℕ) [SigmaFiniteFiltration P 𝓕] (hS_adapted : StronglyAdapted 𝓕 S)
    (hS_int : ∀ t, Integrable (S t) P) {c : ℝ} (hc : 0 ≤ c) :
    stoppedValue (S ∘ Subtype.val) (tauMesh S 𝓕 P n c) ≤ᵐ[P]
      -P[predictableSeqTop S 𝓕 P n | (_root_.Prove2MeSourceProof.h_a96b4a811dd32214c795ee24 S 𝓕 P n c).measurableSpace] +
      (fun _ => c) := by
  first
  | exact Prove2MeSourceProof.h_2b2958f1af437fe26178e105
  | apply Prove2MeSourceProof.h_2b2958f1af437fe26178e105 <;> assumption
